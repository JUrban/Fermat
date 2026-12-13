(* ========================================================================= *)
(* Measure spaces.                                                           *)
(*                                                                           *)
(* The type :A measure_space of complete measure spaces with real values:    *)
(* measure_sets m (the sigma-algebra), measure_finite m (the sets of finite  *)
(* measure, which carry the values measure_value m), measure_carrier m, null *)
(* sets, a.e. (measure_ae) and sigma-finiteness; the covering outer measure  *)
(* and Caratheodory's theorem (caratheodory_measure, CARATHEODORY_MEASURE);  *)
(* measurable functions (measure_measurable); the pushforward measure        *)
(* (PUSHFORWARD_MEASURE); the counting, restricted, scaled and Lebesgue      *)
(* measure spaces.                                                           *)
(*                                                                           *)
(* This file also holds every definition of the measure API: the integrals   *)
(* measure_real_integral, measure_integral, measure_lp, measure_lnorm and    *)
(* density_measure, prod_measure, radon_measure, left and right invariance,  *)
(* haar_measure, haar_modulus and fundamental_domain. Their theory is in     *)
(* FLT/measureintegral.ml (integrals, the Lebesgue bridge),                  *)
(* FLT/measureproduct.ml (Tonelli and Fubini) and FLT/localfieldhaar.ml      *)
(* (Haar measure on nonarchimedean local fields and on Q_p).                 *)
(* ========================================================================= *)
(* Pruned for this repository: 131 of 134 theorems of this file are kept.    *)

needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Multivariate/realanalysis.ml";;
let measurespace_saved_interface = !the_interface;;
prioritize_real();;
needs "Probability/measure.ml";;
the_interface := measurespace_saved_interface;;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* The measure API: the type and all definitions.                            *)
(*                                                                           *)
(* Conventions:                                                              *)
(*                                                                           *)
(* - :A measure_space is a COMPLETE measure space on the carrier UNIONS of   *)
(* its sigma-algebra; values are real; "finite" sets carry the values, the   *)
(* other measurable sets have measure infinity and value &0. Every           *)
(* constructor below returns a complete space, so a.e.-measurable is         *)
(* measurable.                                                               *)
(*                                                                           *)
(* - Integrals: "f integrable <=> g integrable, and then integral f =        *)
(* integral g"; both integrals are &0 (vec 0) when not integrable.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The type and the set-level layer.                                         *)
(* ------------------------------------------------------------------------- *)

let measure_space_tybij =
  let eth = prove
   (`?(sets:(A->bool)->bool) (fin:(A->bool)->bool) (v:(A->bool)->real).
        sigma_algebra sets /\
        fin SUBSET sets /\
        {} IN fin /\
        (!s. s IN fin ==> &0 <= v s) /\
        (!s. ~(s IN fin) ==> v s = &0) /\
        (!a:num->A->bool.
            (!n. a n IN sets) /\
            (!i j. ~(i = j) ==> DISJOINT (a i) (a j))
            ==> (UNIONS {a n | n IN (:num)} IN fin <=>
                 (!n. a n IN fin) /\ real_summable (from 0) (\n. v(a n))) /\
                (UNIONS {a n | n IN (:num)} IN fin
                 ==> ((\n. v(a n)) real_sums v(UNIONS {a n | n IN (:num)}))
                     (from 0))) /\
        (!s t. t IN fin /\ v t = &0 /\ s SUBSET t ==> s IN sets)`,
    MAP_EVERY EXISTS_TAC
     [`{{}}:(A->bool)->bool`; `{{}}:(A->bool)->bool`;
      `(\s:A->bool. &0):(A->bool)->real`] THEN
    REWRITE_TAC[sigma_algebra; IN_SING; SUBSET_REFL; REAL_LE_REFL;
                UNIONS_1; REAL_SERIES_0; REAL_SUMMABLE_0] THEN
    REPEAT CONJ_TAC THENL
     [SET_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[EMPTY_UNIONS] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_SING]) THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[EMPTY_UNIONS; FORALL_IN_GSPEC];
      SET_TAC[]]) in
  new_type_definition "measure_space"
   ("measure_space","measure_space_operations")
   (GEN_REWRITE_RULE DEPTH_CONV [EXISTS_UNPAIR_THM] eth);;

let measure_sets = new_definition
 `measure_sets (m:A measure_space) = FST(measure_space_operations m)`;;

let measure_finite = new_definition
 `measure_finite (m:A measure_space) = FST(SND(measure_space_operations m))`;;

let measure_value = new_definition
 `measure_value (m:A measure_space) = SND(SND(measure_space_operations m))`;;

let measure_carrier = new_definition
 `measure_carrier (m:A measure_space) = UNIONS(measure_sets m)`;;

let measure_null = new_definition
 `measure_null (m:A measure_space) (s:A->bool) <=>
        s IN measure_finite m /\ measure_value m s = &0`;;

let measure_ae = new_definition
 `measure_ae (m:A measure_space) (P:A->bool) <=>
        ?n. measure_null m n /\
            !x. x IN measure_carrier m /\ ~(x IN n) ==> P x`;;

let sigma_finite_measure = new_definition
 `sigma_finite_measure (m:A measure_space) <=>
        ?c. COUNTABLE c /\ c SUBSET measure_finite m /\
            UNIONS c = measure_carrier m`;;

(* Outer measure from covers by (set,cost) pairs; ({},&0) is always allowed. *)

let covering_sums = new_definition
 `covering_sums (p:(A->bool)#real->bool) (e:A->bool) =
        {r | ?c:num->(A->bool)#real.
                (!n. c n IN p \/ c n = ({},&0)) /\
                e SUBSET UNIONS {FST(c n) | n IN (:num)} /\
                ((\n. SND(c n)) real_sums r) (from 0)}`;;

let caratheodory_measure = new_definition
 `caratheodory_measure (u:A->bool) (p:(A->bool)#real->bool) =
        let cs = {s | s SUBSET u /\
                      !e. e SUBSET u /\ ~(covering_sums p e = {})
                          ==> inf(covering_sums p (e INTER s)) +
                              inf(covering_sums p (e DIFF s)) <=
                              inf(covering_sums p e)} in
        let fs = {s | s IN cs /\ ~(covering_sums p s = {})} in
        measure_space(cs,fs,(\s. if s IN fs then inf(covering_sums p s)
                                 else &0))`;;

let counting_measure = new_definition
 `counting_measure (u:A->bool) =
        measure_space({s | s SUBSET u},{s | s SUBSET u /\ FINITE s},
                      (\s. if s SUBSET u /\ FINITE s then &(CARD s) else &0))`;;

let pushforward_measure = new_definition
 `pushforward_measure (f:A->B) (u:B->bool) (m:A measure_space) =
        measure_space
         ({t | t SUBSET u /\
               {x | x IN measure_carrier m /\ f x IN t} IN measure_sets m},
          {t | t SUBSET u /\
               {x | x IN measure_carrier m /\ f x IN t} IN measure_finite m},
          (\t. if t SUBSET u
               then measure_value m {x | x IN measure_carrier m /\ f x IN t}
               else &0))`;;

let restrict_measure = new_definition
 `restrict_measure (m:A measure_space) (s:A->bool) =
        measure_space({t | t IN measure_sets m /\ t SUBSET s},
                      {t | t IN measure_finite m /\ t SUBSET s},
                      (\t. if t SUBSET s then measure_value m t else &0))`;;

let measure_scale = new_definition
 `measure_scale (c:real) (m:A measure_space) =
        measure_space(measure_sets m,measure_finite m,
                      (\s. c * measure_value m s))`;;

(* ------------------------------------------------------------------------- *)
(* Functions and integrals (theory in FLT/measureintegral.ml).               *)
(* ------------------------------------------------------------------------- *)

let measure_measurable = new_definition
 `measure_measurable (m:A measure_space) (f:A->real^N) <=>
        !u. open u ==> {x | x IN measure_carrier m /\ f x IN u} IN
                       measure_sets m`;;

let measure_real_integrable = new_definition
 `measure_real_integrable (m:A measure_space) (f:A->real) <=>
        measure_measurable m (lift o f) /\
        (!t. &0 < t
             ==> {x | x IN measure_carrier m /\ t < abs(f x)} IN
                 measure_finite m) /\
        (\t. measure_value m {x | x IN measure_carrier m /\ t < abs(f x)})
        real_integrable_on {t | &0 < t}`;;

let measure_real_integral = new_definition
 `measure_real_integral (m:A measure_space) (f:A->real) =
        if measure_real_integrable m f
        then real_integral {t | &0 < t}
              (\t. measure_value m {x | x IN measure_carrier m /\ t < f x}) -
             real_integral {t | &0 < t}
              (\t. measure_value m {x | x IN measure_carrier m /\ t < --f x})
        else &0`;;

let measure_integrable = new_definition
 `measure_integrable (m:A measure_space) (f:A->real^N) <=>
        !i. 1 <= i /\ i <= dimindex(:N)
            ==> measure_real_integrable m (\x. f x$i)`;;

let measure_integral = new_definition
 `measure_integral (m:A measure_space) (f:A->real^N) =
        if measure_integrable m f
        then (lambda i. measure_real_integral m (\x. f x$i)):real^N
        else vec 0`;;

let measure_lp = new_definition
 `measure_lp (m:A measure_space) (p:real) =
        {f:A->real^N | measure_measurable m f /\
                       measure_real_integrable m (\x. norm(f x) rpow p)}`;;

let measure_lnorm = new_definition
 `measure_lnorm (m:A measure_space) (p:real) (f:A->real^N) =
        measure_real_integral m (\x. norm(f x) rpow p) rpow (inv p)`;;

let density_measure = new_definition
 `density_measure (m:A measure_space) (f:A->real) =
        let q = {x | x IN measure_carrier m /\ &0 < f x} in
        let ds = {s | s SUBSET measure_carrier m /\
                      s INTER q IN measure_sets m} in
        let df = {s | s IN ds /\
                      measure_real_integrable
                       (restrict_measure m (s INTER q)) f} in
        measure_space(ds,df,
          (\s. if s IN df
               then measure_real_integral (restrict_measure m (s INTER q)) f
               else &0))`;;

(* ------------------------------------------------------------------------- *)
(* Binary products (theory in FLT/measureproduct.ml).                        *)
(* ------------------------------------------------------------------------- *)

let prod_measure = new_definition
 `prod_measure (m1:A measure_space) (m2:B measure_space) =
        caratheodory_measure (measure_carrier m1 CROSS measure_carrier m2)
         {z | ?s t. s IN measure_finite m1 /\ t IN measure_finite m2 /\
                    z = (s CROSS t,measure_value m1 s * measure_value m2 t)}`;;

(* ------------------------------------------------------------------------- *)
(* The bridge to Multivariate (theory in FLT/measureintegral.ml).            *)
(* ------------------------------------------------------------------------- *)

let lebesgue_measure = new_definition
 `lebesgue_measure:(real^N)measure_space =
        measure_space({s | lebesgue_measurable s},{s | measurable s},
                      (\s. if measurable s then measure s else &0))`;;

(* ------------------------------------------------------------------------- *)
(* Radon and Haar measures (theory in FLT/localfieldhaar.ml).                *)
(* ------------------------------------------------------------------------- *)

let radon_measure = new_definition
 `radon_measure (top:A topology) (m:A measure_space) <=>
        measure_carrier m = topspace top /\
        (!s. borel_in top s ==> s IN measure_sets m) /\
        (!s. s IN measure_sets m
             ==> ?t. borel_in top t /\
                     measure_null m ((s DIFF t) UNION (t DIFF s))) /\
        (!k. compact_in top k ==> k IN measure_finite m) /\
        (!s e. s IN measure_finite m /\ &0 < e
               ==> ?u. open_in top u /\ s SUBSET u /\ u IN measure_finite m /\
                       measure_value m u < measure_value m s + e) /\
        (!u b. open_in top u /\
               (u IN measure_finite m ==> b < measure_value m u)
               ==> ?k. compact_in top k /\ k SUBSET u /\
                       b < measure_value m k)`;;

let left_invariant_measure = new_definition
 `left_invariant_measure (G:A group) (m:A measure_space) <=>
        measure_carrier m = group_carrier G /\
        !a. a IN group_carrier G
            ==> pushforward_measure (group_mul G a) (group_carrier G) m = m`;;

let right_invariant_measure = new_definition
 `right_invariant_measure (G:A group) (m:A measure_space) <=>
        measure_carrier m = group_carrier G /\
        !a. a IN group_carrier G
            ==> pushforward_measure (\x. group_mul G x a) (group_carrier G) m =
                m`;;

let haar_measure = new_definition
 `haar_measure (G:A group) (top:A topology) (m:A measure_space) <=>
        topological_group G top /\ locally_compact_space top /\
        hausdorff_space top /\ radon_measure top m /\
        left_invariant_measure G m /\ ~measure_null m (group_carrier G)`;;

let haar_modulus = new_definition
 `haar_modulus (G:A group) (top:A topology) (f:A->A) =
        @c. &0 < c /\
            !m s. haar_measure G top m /\ s IN measure_finite m
                  ==> IMAGE f s IN measure_finite m /\
                      measure_value m (IMAGE f s) = c * measure_value m s`;;

let fundamental_domain = new_definition
 `fundamental_domain (h:B->bool) (act:B->A->A) (m:A measure_space)
                     (s:A->bool) <=>
        s IN measure_sets m /\
        measure_ae m (\x. ?z. z IN h /\ act z x IN s) /\
        (!z w. z IN h /\ w IN h /\ ~(z = w)
               ==> measure_null m (IMAGE (act z) s INTER IMAGE (act w) s))`;;

(* ------------------------------------------------------------------------- *)
(* Basic lemmas of :A measure_space.                                         *)
(* ------------------------------------------------------------------------- *)

let MEASURE_SPACE_EXTRACT = MATCH_MP(MESON[]
  `(!a:B. (mk:C->B)(dest a) = a) /\ (!r:C. P r <=> dest(mk r) = r)
   ==> !a:B. P((dest:B->C) a)`) measure_space_tybij;;

let MEASURE_SPACE = prove
 (`!m:A measure_space.
        sigma_algebra (measure_sets m) /\
        measure_finite m SUBSET measure_sets m /\
        {} IN measure_finite m /\
        (!s. s IN measure_finite m ==> &0 <= measure_value m s) /\
        (!s. ~(s IN measure_finite m) ==> measure_value m s = &0) /\
        (!a:num->A->bool.
            (!n. a n IN measure_sets m) /\
            (!i j. ~(i = j) ==> DISJOINT (a i) (a j))
            ==> (UNIONS {a n | n IN (:num)} IN measure_finite m <=>
                 (!n. a n IN measure_finite m) /\
                 real_summable (from 0) (\n. measure_value m (a n))) /\
                (UNIONS {a n | n IN (:num)} IN measure_finite m
                 ==> ((\n. measure_value m (a n)) real_sums
                      measure_value m (UNIONS {a n | n IN (:num)}))
                     (from 0))) /\
        (!s t. t IN measure_finite m /\ measure_value m t = &0 /\
               s SUBSET t
               ==> s IN measure_sets m)`,
  GEN_TAC THEN MP_TAC(SPEC `m:A measure_space` MEASURE_SPACE_EXTRACT) THEN
  REWRITE_TAC[measure_sets; measure_finite; measure_value] THEN
  DISCH_THEN ACCEPT_TAC);;

let MEASURE_SPACE_COMPONENTS = prove
 (`!(sets:(A->bool)->bool) fin v.
        sigma_algebra sets /\
        fin SUBSET sets /\
        {} IN fin /\
        (!s. s IN fin ==> &0 <= v s) /\
        (!s. ~(s IN fin) ==> v s = &0) /\
        (!a:num->A->bool.
            (!n. a n IN sets) /\
            (!i j. ~(i = j) ==> DISJOINT (a i) (a j))
            ==> (UNIONS {a n | n IN (:num)} IN fin <=>
                 (!n. a n IN fin) /\ real_summable (from 0) (\n. v(a n))) /\
                (UNIONS {a n | n IN (:num)} IN fin
                 ==> ((\n. v(a n)) real_sums v(UNIONS {a n | n IN (:num)}))
                     (from 0))) /\
        (!s t. t IN fin /\ v t = &0 /\ s SUBSET t ==> s IN sets)
        ==> measure_sets(measure_space(sets,fin,v)) = sets /\
            measure_finite(measure_space(sets,fin,v)) = fin /\
            measure_value(measure_space(sets,fin,v)) = v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[measure_sets; measure_finite; measure_value] THEN
  SUBGOAL_THEN
   `measure_space_operations(measure_space(sets,fin,v)) =
    (sets:(A->bool)->bool,fin,v)`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM(CONJUNCT2 measure_space_tybij)] THEN
  ASM_REWRITE_TAC[]);;

let MEASURE_SPACE_EQ = prove
 (`!m1 m2:A measure_space.
        measure_sets m1 = measure_sets m2 /\
        measure_finite m1 = measure_finite m2 /\
        measure_value m1 = measure_value m2
        ==> m1 = m2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:A measure_space. measure_space_operations m =
                         (measure_sets m,measure_finite m,measure_value m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_sets; measure_finite; measure_value; PAIR];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(CONJUNCT1 measure_space_tybij)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The components one by one.                                                *)
(* ------------------------------------------------------------------------- *)

let MEASURE_SETS_SIGMA_ALGEBRA = prove
 (`!m:A measure_space. sigma_algebra(measure_sets m)`,
  REWRITE_TAC[MEASURE_SPACE]);;

let MEASURE_FINITE_SUBSET_SETS = prove
 (`!m:A measure_space. measure_finite m SUBSET measure_sets m`,
  REWRITE_TAC[MEASURE_SPACE]);;

let MEASURE_FINITE_IMP_SETS = prove
 (`!m s:A->bool. s IN measure_finite m ==> s IN measure_sets m`,
  MESON_TAC[MEASURE_FINITE_SUBSET_SETS; SUBSET]);;

let MEASURE_FINITE_EMPTY = prove
 (`!m:A measure_space. {} IN measure_finite m`,
  REWRITE_TAC[MEASURE_SPACE]);;

let MEASURE_SETS_EMPTY = prove
 (`!m:A measure_space. {} IN measure_sets m`,
  MESON_TAC[MEASURE_FINITE_EMPTY; MEASURE_FINITE_IMP_SETS]);;

let MEASURE_VALUE_NOT_FINITE = prove
 (`!m s:A->bool. ~(s IN measure_finite m) ==> measure_value m s = &0`,
  SMT_TAC[MEASURE_SPACE]);;

let MEASURE_VALUE_POS = prove
 (`!m s:A->bool. &0 <= measure_value m s`,
  SMT_TAC[MEASURE_SPACE; REAL_LE_REFL]);;

let MEASURE_VALUE_COUNTABLE_UNIONS = prove
 (`!m a:num->A->bool.
        (!n. a n IN measure_sets m) /\
        (!i j. ~(i = j) ==> DISJOINT (a i) (a j))
        ==> (UNIONS {a n | n IN (:num)} IN measure_finite m <=>
             (!n. a n IN measure_finite m) /\
             real_summable (from 0) (\n. measure_value m (a n))) /\
            (UNIONS {a n | n IN (:num)} IN measure_finite m
             ==> ((\n. measure_value m (a n)) real_sums
                  measure_value m (UNIONS {a n | n IN (:num)})) (from 0))`,
  GEN_TAC THEN
  ACCEPT_TAC(CONJUNCT1(funpow 5 CONJUNCT2
   (SPEC `m:A measure_space` MEASURE_SPACE))));;

let MEASURE_FINITE_DISJOINT_UNIONS = prove
 (`!m a:num->A->bool.
        (!n. a n IN measure_sets m) /\
        (!i j. ~(i = j) ==> DISJOINT (a i) (a j))
        ==> (UNIONS {a n | n IN (:num)} IN measure_finite m <=>
             (!n. a n IN measure_finite m) /\
             real_summable (from 0) (\n. measure_value m (a n)))`,
  SIMP_TAC[MEASURE_VALUE_COUNTABLE_UNIONS]);;

let MEASURE_VALUE_DISJOINT_UNIONS = prove
 (`!m a:num->A->bool.
        (!n. a n IN measure_sets m) /\
        (!i j. ~(i = j) ==> DISJOINT (a i) (a j)) /\
        UNIONS {a n | n IN (:num)} IN measure_finite m
        ==> ((\n. measure_value m (a n)) real_sums
             measure_value m (UNIONS {a n | n IN (:num)})) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `a:num->A->bool`]
         MEASURE_VALUE_COUNTABLE_UNIONS) THEN
  ASM_SIMP_TAC[]);;

let MEASURE_NULL_COMPLETE = prove
 (`!m s t:A->bool. measure_null m t /\ s SUBSET t ==> s IN measure_sets m`,
  REWRITE_TAC[measure_null] THEN SMT_TAC[MEASURE_SPACE]);;

(* ------------------------------------------------------------------------- *)
(* The carrier and closure of the sets.                                      *)
(* ------------------------------------------------------------------------- *)

let MEASURE_SETS_CARRIER = prove
 (`!m:A measure_space. measure_carrier m IN measure_sets m`,
  REWRITE_TAC[measure_carrier] THEN
  MESON_TAC[MEASURE_SETS_SIGMA_ALGEBRA; SIGMA_ALGEBRA_CARRIER]);;

let MEASURE_SETS_SUBSET_CARRIER = prove
 (`!m s:A->bool. s IN measure_sets m ==> s SUBSET measure_carrier m`,
  REWRITE_TAC[measure_carrier] THEN MESON_TAC[SIGMA_ALGEBRA_SUBSET]);;

let MEASURE_FINITE_SUBSET_CARRIER = prove
 (`!m s:A->bool. s IN measure_finite m ==> s SUBSET measure_carrier m`,
  MESON_TAC[MEASURE_SETS_SUBSET_CARRIER; MEASURE_FINITE_IMP_SETS]);;

let MEASURE_SETS_COMPL = prove
 (`!m s:A->bool.
        s IN measure_sets m ==> measure_carrier m DIFF s IN measure_sets m`,
  REWRITE_TAC[measure_carrier] THEN
  MESON_TAC[MEASURE_SETS_SIGMA_ALGEBRA; SIGMA_ALGEBRA_COMPL]);;

let MEASURE_SETS_UNION = prove
 (`!m s t:A->bool.
        s IN measure_sets m /\ t IN measure_sets m
        ==> s UNION t IN measure_sets m`,
  MESON_TAC[MEASURE_SETS_SIGMA_ALGEBRA; SIGMA_ALGEBRA_UNION]);;

let MEASURE_SETS_INTER = prove
 (`!m s t:A->bool.
        s IN measure_sets m /\ t IN measure_sets m
        ==> s INTER t IN measure_sets m`,
  MESON_TAC[MEASURE_SETS_SIGMA_ALGEBRA; SIGMA_ALGEBRA_INTER]);;

let MEASURE_SETS_DIFF = prove
 (`!m s t:A->bool.
        s IN measure_sets m /\ t IN measure_sets m
        ==> s DIFF t IN measure_sets m`,
  MESON_TAC[MEASURE_SETS_SIGMA_ALGEBRA; SIGMA_ALGEBRA_DIFF]);;

let MEASURE_SETS_UNIONS = prove
 (`!m c:(A->bool)->bool.
        COUNTABLE c /\ c SUBSET measure_sets m
        ==> UNIONS c IN measure_sets m`,
  MESON_TAC[MEASURE_SETS_SIGMA_ALGEBRA; SIGMA_ALGEBRA_UNION_COUNTABLE]);;

let MEASURE_SETS_INTERS = prove
 (`!m c:(A->bool)->bool.
        COUNTABLE c /\ ~(c = {}) /\ c SUBSET measure_sets m
        ==> INTERS c IN measure_sets m`,
  MESON_TAC[MEASURE_SETS_SIGMA_ALGEBRA; SIGMA_ALGEBRA_INTERS_COUNTABLE]);;

let MEASURE_SETS_UNIONS_SEQ = prove
 (`!m a:num->A->bool.
        (!n. a n IN measure_sets m)
        ==> UNIONS {a n | n IN (:num)} IN measure_sets m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
  SIMP_TAC[SIMPLE_IMAGE; COUNTABLE_IMAGE; NUM_COUNTABLE] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV]);;

let MEASURE_SETS_INTERS_SEQ = prove
 (`!m a:num->A->bool.
        (!n. a n IN measure_sets m)
        ==> INTERS {a n | n IN (:num)} IN measure_sets m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SETS_INTERS THEN
  SIMP_TAC[SIMPLE_IMAGE; COUNTABLE_IMAGE; NUM_COUNTABLE] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IMAGE_EQ_EMPTY;
                  UNIV_NOT_EMPTY]);;

(* ------------------------------------------------------------------------- *)
(* The empty set, binary additivity, monotonicity.                           *)
(* ------------------------------------------------------------------------- *)

let MEASURE_VALUE_EMPTY = prove
 (`!m:A measure_space. measure_value m {} = &0`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `(\n. {}):num->A->bool`]
         MEASURE_VALUE_DISJOINT_UNIONS) THEN
  SUBGOAL_THEN `UNIONS {(\n. {}) n | n IN (:num)} = {}:A->bool`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; NOT_IN_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_SETS_EMPTY; DISJOINT_EMPTY; MEASURE_FINITE_EMPTY] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_SERIES_TERMS_TOZERO) THEN
  REWRITE_TAC[REALLIM_CONST_EQ; TRIVIAL_LIMIT_SEQUENTIALLY]);;

let MEASURE_UNIONS_PAIR_SEQ = prove
 (`!s t:A->bool.
        UNIONS {(if n = 0 then s else if n = 1 then t else {}) |
                n IN (:num)} = s UNION t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNION; IN_UNIV] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC) THEN
    REPEAT COND_CASES_TAC THEN SIMP_TAC[NOT_IN_EMPTY];
    STRIP_TAC THENL [EXISTS_TAC `0`; EXISTS_TAC `1`] THEN
    ASM_REWRITE_TAC[ARITH_EQ]]);;

let MEASURE_SPACE_DISJOINT_UNION = prove
 (`!m s t:A->bool.
        s IN measure_sets m /\ t IN measure_sets m /\ DISJOINT s t
        ==> (s UNION t IN measure_finite m <=>
             s IN measure_finite m /\ t IN measure_finite m) /\
            (s UNION t IN measure_finite m
             ==> measure_value m (s UNION t) =
                 measure_value m s + measure_value m t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\n:num. if n = 0 then s else if n = 1 then t else {}:A->bool`]
   MEASURE_VALUE_COUNTABLE_UNIONS) THEN
  REWRITE_TAC[MEASURE_UNIONS_PAIR_SEQ] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_REWRITE_TAC[MEASURE_SETS_EMPTY];
      REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_REWRITE_TAC[DISJOINT_EMPTY] THEN ASM_MESON_TAC[DISJOINT_SYM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. (if n = 0 then s else if n = 1 then t else {}) IN
         measure_finite m) <=>
    s IN measure_finite m /\ (t:A->bool) IN measure_finite m`
  SUBST1_TAC THENL
   [EQ_TAC THENL
     [DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
      REWRITE_TAC[ARITH_EQ] THEN MESON_TAC[];
      STRIP_TAC THEN GEN_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_REWRITE_TAC[MEASURE_FINITE_EMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. measure_value m (if n = 0 then s else if n = 1 then t else {}))
     real_sums (measure_value m s + measure_value m (t:A->bool))) (from 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\n. measure_value m
            (if n = 0 then s else if n = 1 then t else {}:A->bool)`;
      `{0,1}`; `from 0`] REAL_SERIES_FINITE_SUPPORT) THEN
    REWRITE_TAC[FROM_0; INTER_UNIV; FINITE_INSERT; FINITE_EMPTY] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MEASURE_VALUE_EMPTY];
      SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_RULE `~(0 = 1) /\ ~(1 = 0)`;
                  REAL_ADD_RID]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP REAL_SUMS_SUMMABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SMT_TAC[REAL_SERIES_UNIQUE]);;

let MEASURE_FINITE_DISJOINT_UNION = prove
 (`!m s t:A->bool.
        s IN measure_sets m /\ t IN measure_sets m /\ DISJOINT s t
        ==> (s UNION t IN measure_finite m <=>
             s IN measure_finite m /\ t IN measure_finite m)`,
  SIMP_TAC[MEASURE_SPACE_DISJOINT_UNION]);;

let MEASURE_VALUE_DISJOINT_UNION = prove
 (`!m s t:A->bool.
        s IN measure_finite m /\ t IN measure_finite m /\ DISJOINT s t
        ==> measure_value m (s UNION t) =
            measure_value m s + measure_value m t`,
  MESON_TAC[MEASURE_SPACE_DISJOINT_UNION; MEASURE_FINITE_IMP_SETS]);;

let MEASURE_FINITE_SUBSET = prove
 (`!m s t:A->bool.
        s IN measure_sets m /\ t IN measure_finite m /\ s SUBSET t
        ==> s IN measure_finite m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `t DIFF s:A->bool`]
         MEASURE_FINITE_DISJOINT_UNION) THEN
  ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET t ==> s UNION (t DIFF s) = t`] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_MESON_TAC[MEASURE_SETS_DIFF; MEASURE_FINITE_IMP_SETS;
                SET_RULE `DISJOINT (s:A->bool) (t DIFF s)`]);;

let MEASURE_VALUE_DIFF_SUBSET = prove
 (`!m s t:A->bool.
        s IN measure_sets m /\ t IN measure_finite m /\ s SUBSET t
        ==> measure_value m (t DIFF s) =
            measure_value m t - measure_value m s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `t DIFF s:A->bool`]
         MEASURE_VALUE_DISJOINT_UNION) THEN
  ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET t ==> s UNION (t DIFF s) = t`] THEN
  ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  ASM_MESON_TAC[MEASURE_FINITE_SUBSET; MEASURE_SETS_DIFF;
                MEASURE_FINITE_IMP_SETS; SUBSET_DIFF;
                SET_RULE `DISJOINT (s:A->bool) (t DIFF s)`]);;

let MEASURE_VALUE_MONO = prove
 (`!m s t:A->bool.
        s IN measure_sets m /\ t IN measure_finite m /\ s SUBSET t
        ==> measure_value m s <= measure_value m t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `t:A->bool`]
         MEASURE_VALUE_DIFF_SUBSET) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `t DIFF s:A->bool`]
         MEASURE_VALUE_POS) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let MEASURE_FINITE_UNION = prove
 (`!m s t:A->bool.
        s IN measure_finite m /\ t IN measure_finite m
        ==> s UNION t IN measure_finite m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s UNION t:A->bool = s UNION (t DIFF s)` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `t DIFF s:A->bool`]
         MEASURE_FINITE_DISJOINT_UNION) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_MESON_TAC[MEASURE_FINITE_SUBSET; MEASURE_SETS_DIFF;
                MEASURE_FINITE_IMP_SETS; SUBSET_DIFF;
                SET_RULE `DISJOINT (s:A->bool) (t DIFF s)`]);;

let MEASURE_FINITE_INTER = prove
 (`!m s t:A->bool.
        s IN measure_finite m /\ t IN measure_sets m
        ==> s INTER t IN measure_finite m /\ t INTER s IN measure_finite m`,
  MESON_TAC[MEASURE_FINITE_SUBSET; MEASURE_SETS_INTER; INTER_SUBSET;
            MEASURE_FINITE_IMP_SETS; INTER_COMM]);;

let MEASURE_FINITE_DIFF = prove
 (`!m s t:A->bool.
        s IN measure_finite m /\ t IN measure_sets m
        ==> s DIFF t IN measure_finite m`,
  MESON_TAC[MEASURE_FINITE_SUBSET; MEASURE_SETS_DIFF; SUBSET_DIFF;
            MEASURE_FINITE_IMP_SETS]);;

let MEASURE_VALUE_UNION = prove
 (`!m s t:A->bool.
        s IN measure_finite m /\ t IN measure_finite m
        ==> measure_value m (s UNION t) =
            measure_value m s + measure_value m t -
            measure_value m (s INTER t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s UNION t:A->bool = s UNION (t DIFF (s INTER t))`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`;
                 `t DIFF (s INTER t):A->bool`]
         MEASURE_VALUE_DISJOINT_UNION) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s INTER t:A->bool`; `t:A->bool`]
         MEASURE_VALUE_DIFF_SUBSET) THEN
  ASM_SIMP_TAC[MEASURE_FINITE_DIFF; MEASURE_FINITE_IMP_SETS;
               MEASURE_SETS_INTER; INTER_SUBSET;
               SET_RULE `DISJOINT (s:A->bool) (t DIFF (s INTER t))`] THEN
  REAL_ARITH_TAC);;

let MEASURE_VALUE_SUBADDITIVE = prove
 (`!m s t:A->bool.
        s IN measure_finite m /\ t IN measure_finite m
        ==> measure_value m (s UNION t) <=
            measure_value m s + measure_value m t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_VALUE_UNION] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s INTER t:A->bool`]
         MEASURE_VALUE_POS) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Disjointification, countable subadditivity, continuity from below and     *)
(* above, null sets, a.e., sigma-finiteness.                                 *)
(* ------------------------------------------------------------------------- *)

let MEASURE_SETS_UNIONS_LT = prove
 (`!m (a:num->A->bool) n.
        (!k. a k IN measure_sets m)
        ==> UNIONS {a k | k < n} IN measure_sets m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN
    MATCH_MP_TAC FINITE_IMP_COUNTABLE THEN REWRITE_TAC[FINITE_NUMSEG_LT];
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC]]);;

let MEASURE_DISJOINTED_SEQ = prove
 (`!a:num->A->bool.
        ?b. (!n. b n = a n DIFF UNIONS {a k | k < n}) /\
            (!n. b n SUBSET a n) /\
            (!i j. ~(i = j) ==> DISJOINT (b i) (b j)) /\
            UNIONS {b n | n IN (:num)} = UNIONS {a n | n IN (:num)}`,
  GEN_TAC THEN
  EXISTS_TAC `\n. (a:num->A->bool) n DIFF UNIONS {a k | k < n}` THEN
  REWRITE_TAC[SUBSET_DIFF] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_DIFF; UNIONS_GSPEC;
                IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[LT_CASES];
    REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [MESON_TAC[];
      GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN MESON_TAC[]]]);;

let MEASURE_DISJOINTED_SETS = prove
 (`!m a:num->A->bool.
        (!n. a n IN measure_sets m)
        ==> ?b. (!n. b n IN measure_sets m) /\ (!n. b n SUBSET a n) /\
                (!i j. ~(i = j) ==> DISJOINT (b i) (b j)) /\
                UNIONS {b n | n IN (:num)} = UNIONS {a n | n IN (:num)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `a:num->A->bool` MEASURE_DISJOINTED_SEQ) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num->A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN MATCH_MP_TAC MEASURE_SETS_DIFF THEN
  ASM_SIMP_TAC[MEASURE_SETS_UNIONS_LT]);;

let MEASURE_VALUE_COUNTABLE_SUBADDITIVE = prove
 (`!m (a:num->A->bool) l.
        (!n. a n IN measure_finite m) /\
        ((\n. measure_value m (a n)) real_sums l) (from 0)
        ==> UNIONS {a n | n IN (:num)} IN measure_finite m /\
            measure_value m (UNIONS {a n | n IN (:num)}) <= l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `a:num->A->bool`]
         MEASURE_DISJOINTED_SETS) THEN
  ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `!n. (b:num->A->bool) n IN measure_finite m` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `(a:num->A->bool) n` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_value m ((b:num->A->bool) n) <= measure_value m (a n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_summable (from 0) (\n. measure_value m ((b:num->A->bool) n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\n. measure_value m ((a:num->A->bool) n)` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[REAL_SUMS_SUMMABLE]; ALL_TAC] THEN
    EXISTS_TAC `0` THEN
    ASM_SIMP_TAC[MEASURE_VALUE_POS; REAL_ARITH `&0 <= (x:real) ==> abs x = x`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `b:num->A->bool`]
         MEASURE_VALUE_COUNTABLE_UNIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_SERIES_LE THEN
  MAP_EVERY EXISTS_TAC
   [`\n. measure_value m ((b:num->A->bool) n)`;
    `\n. measure_value m ((a:num->A->bool) n)`; `from 0`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Continuity from below and from above.                                     *)
(* ------------------------------------------------------------------------- *)

let MEASURE_SEQ_SUBSET_UNIONS = prove
 (`!(a:num->A->bool) n. a n SUBSET UNIONS {a n | n IN (:num)}`,
  REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]);;

let MEASURE_INCREASING_DIFFS = prove
 (`!a:num->A->bool.
        (!n. a n SUBSET a(SUC n))
        ==> ?d. d 0 = a 0 /\ (!n. d(SUC n) = a(SUC n) DIFF a n) /\
                (!i j. ~(i = j) ==> DISJOINT (d i) (d j)) /\
                UNIONS {d n | n IN (:num)} = UNIONS {a n | n IN (:num)}`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\n. if n = 0 then (a:num->A->bool) 0 else a n DIFF a(n - 1)` THEN
  REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
  SUBGOAL_THEN `!i j. i <= j ==> (a:num->A->bool) i SUBSET a j`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN MESON_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC WLOG_LT THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [MESON_TAC[DISJOINT_SYM]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(a:num->A->bool) i SUBSET a(j - 1)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[];
    REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC) THEN
      COND_CASES_TAC THEN REWRITE_TAC[IN_DIFF] THEN MESON_TAC[];
      GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THEN
      ASM_REWRITE_TAC[IN_DIFF] THENL
       [ASM_SMT_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]]);;

let MEASURE_INCREASING_UNIONS = prove
 (`!m a:num->A->bool.
        (!n. a n IN measure_sets m) /\ (!n. a n SUBSET a(SUC n))
        ==> (UNIONS {a n | n IN (:num)} IN measure_finite m <=>
             (!n. a n IN measure_finite m) /\
             (?b. !n. measure_value m (a n) <= b)) /\
            (UNIONS {a n | n IN (:num)} IN measure_finite m
             ==> ((\n. measure_value m (a n)) --->
                  measure_value m (UNIONS {a n | n IN (:num)}))
                 sequentially)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:num->A->bool` STRIP_ASSUME_TAC o
              MATCH_MP MEASURE_INCREASING_DIFFS) THEN
  SUBGOAL_THEN `!n. (d:num->A->bool) n IN measure_sets m` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[MEASURE_SETS_DIFF]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (d:num->A->bool) n SUBSET a n` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL; SUBSET_DIFF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. (a:num->A->bool) n IN measure_finite m)
    ==> !n. sum(0..n) (\k. measure_value m (d k)) = measure_value m (a n)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
    ASM_SIMP_TAC[MEASURE_VALUE_DIFF_SUBSET] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `UNIONS {a n | n IN (:num)} IN measure_finite m
    ==> !n. (a:num->A->bool) n IN measure_finite m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS {a n | n IN (:num)}:A->bool` THEN
    ASM_REWRITE_TAC[MEASURE_SEQ_SUBSET_UNIONS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `d:num->A->bool`]
         MEASURE_VALUE_COUNTABLE_UNIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `measure_value m (UNIONS {a n | n IN (:num)}:A->bool)` THEN
      GEN_TAC THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[MEASURE_SEQ_SUBSET_UNIONS]];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:real`)) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
        EXISTS_TAC `(a:num->A->bool) n` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\n. measure_value m ((d:num->A->bool) n)`; `0`;
                     `b:real`] REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
      ASM_SIMP_TAC[MEASURE_VALUE_POS]];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `((\n. measure_value m ((d:num->A->bool) n)) real_sums
       measure_value m (UNIONS {a n | n IN (:num)})) (from 0)`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[real_sums; FROM_0; INTER_UNIV] THEN
    SUBGOAL_THEN
     `!n. sum(0..n) (\n. measure_value m ((d:num->A->bool) n)) =
          measure_value m (a n)`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[]]);;

let MEASURE_SCALE_INCREASING_UNIONS = prove
 (`!m1 m2 (a:num->A->bool) (c:real).
        &0 <= c /\
        (!j. a j IN measure_finite m1 /\ a j IN measure_finite m2 /\
             measure_value m1 (a j) = c * measure_value m2 (a j)) /\
        (!j. a j SUBSET a(SUC j))
        ==> (UNIONS {a j | j IN (:num)} IN measure_finite m1 <=>
             c = &0 \/ UNIONS {a j | j IN (:num)} IN measure_finite m2) /\
            measure_value m1 (UNIONS {a j | j IN (:num)}) =
            c * measure_value m2 (UNIONS {a j | j IN (:num)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `v = UNIONS {(a:num->A->bool) j | j IN (:num)}` THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `a:num->A->bool`]
    MEASURE_INCREASING_UNIONS) THEN
  MP_TAC(ISPECL [`m2:A measure_space`; `a:num->A->bool`]
    MEASURE_INCREASING_UNIONS) THEN
  ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
  ASM_CASES_TAC `c:real = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[MESON[REAL_LE_REFL] `?b:real. &0 <= b`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\n:num. (&0:real)` THEN
    ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; REALLIM_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (c:real)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(?b. !n. c * measure_value m2 ((a:num->A->bool) n) <= b) <=>
    (?b. !n. measure_value m2 ((a:num->A->bool) n) <= b)`
  (fun th -> REWRITE_TAC[th]) THENL
   [EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THENL
     [EXISTS_TAC `b / c:real` THEN X_GEN_TAC `j:num` THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `c * b:real` THEN X_GEN_TAC `j:num` THEN
      ASM_SIMP_TAC[REAL_LE_LMUL_EQ]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(v:A->bool) IN measure_finite m2` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\n:num. c * measure_value m2 ((a:num->A->bool) n)` THEN
    ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; REALLIM_LMUL];
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE; REAL_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Null sets and almost everywhere.                                          *)
(* ------------------------------------------------------------------------- *)

let MEASURE_NULL_EMPTY = prove
 (`!m:A measure_space. measure_null m {}`,
  REWRITE_TAC[measure_null; MEASURE_FINITE_EMPTY; MEASURE_VALUE_EMPTY]);;

let MEASURE_NULL_IMP_FINITE = prove
 (`!m s:A->bool. measure_null m s ==> s IN measure_finite m`,
  SIMP_TAC[measure_null]);;

let MEASURE_NULL_IMP_SETS = prove
 (`!m s:A->bool. measure_null m s ==> s IN measure_sets m`,
  MESON_TAC[MEASURE_NULL_IMP_FINITE; MEASURE_FINITE_IMP_SETS]);;

let MEASURE_NULL_SUBSET = prove
 (`!m s t:A->bool. measure_null m t /\ s SUBSET t ==> measure_null m s`,
  REWRITE_TAC[measure_null] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_COMPLETE THEN EXISTS_TAC `t:A->bool` THEN
    ASM_REWRITE_TAC[measure_null];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `t:A->bool` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `t:A->bool`]
         MEASURE_VALUE_MONO) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`] MEASURE_VALUE_POS) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let MEASURE_NULL_UNION = prove
 (`!m s t:A->bool.
        measure_null m s /\ measure_null m t ==> measure_null m (s UNION t)`,
  REWRITE_TAC[measure_null] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[MEASURE_FINITE_UNION]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM; MEASURE_VALUE_POS] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `t:A->bool`]
         MEASURE_VALUE_SUBADDITIVE) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let MEASURE_NULL_COUNTABLE_UNIONS = prove
 (`!m a:num->A->bool.
        (!n. measure_null m (a n))
        ==> measure_null m (UNIONS {a n | n IN (:num)})`,
  REWRITE_TAC[measure_null; FORALL_AND_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `a:num->A->bool`; `&0:real`]
         MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
  ASM_REWRITE_TAC[REAL_SERIES_0] THEN
  SIMP_TAC[GSYM REAL_LE_ANTISYM; MEASURE_VALUE_POS]);;

let MEASURE_AE_TRIVIAL = prove
 (`!m P:A->bool. (!x. x IN measure_carrier m ==> P x) ==> measure_ae m P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_ae] THEN
  EXISTS_TAC `{}:A->bool` THEN ASM_SIMP_TAC[MEASURE_NULL_EMPTY]);;

let MEASURE_AE_MONO = prove
 (`!m P Q:A->bool.
        measure_ae m P /\ (!x. x IN measure_carrier m /\ P x ==> Q x)
        ==> measure_ae m Q`,
  REWRITE_TAC[measure_ae] THEN MESON_TAC[]);;

let MEASURE_AE_AND = prove
 (`!m P Q:A->bool.
        measure_ae m (\x. P x /\ Q x) <=> measure_ae m P /\ measure_ae m Q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_ae] THEN EQ_TAC THENL
   [MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n1:A->bool`)
                               (X_CHOOSE_TAC `n2:A->bool`)) THEN
    EXISTS_TAC `n1 UNION n2:A->bool` THEN
    ASM_SIMP_TAC[MEASURE_NULL_UNION; IN_UNION] THEN ASM_MESON_TAC[]]);;

let MEASURE_AE_COUNTABLE = prove
 (`!m P:num->A->bool.
        measure_ae m (\x. !n. P n x) <=> !n. measure_ae m (P n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_ae] THEN EQ_TAC THENL
   [MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `UNIONS {(z:num->A->bool) n | n IN (:num)}` THEN
    ASM_SIMP_TAC[MEASURE_NULL_COUNTABLE_UNIONS] THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN ASM_MESON_TAC[]]);;

let MEASURE_AE_NULL = prove
 (`!m s:A->bool. measure_null m s ==> measure_ae m (\x. ~(x IN s))`,
  REWRITE_TAC[measure_ae] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite unions; sigma-finiteness by an increasing sequence.                *)
(* ------------------------------------------------------------------------- *)

let MEASURE_FINITE_UNIONS_FINITE = prove
 (`!m c:(A->bool)->bool.
        FINITE c /\ c SUBSET measure_finite m
        ==> UNIONS c IN measure_finite m`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[UNIONS_0; UNIONS_INSERT; MEASURE_FINITE_EMPTY;
              INSERT_SUBSET] THEN
  MESON_TAC[MEASURE_FINITE_UNION]);;

let SIGMA_FINITE_MEASURE_INCREASING = prove
 (`!m:A measure_space.
        sigma_finite_measure m <=>
        ?a. (!n. a n IN measure_finite m) /\ (!n. a n SUBSET a(SUC n)) /\
            UNIONS {a n | n IN (:num)} = measure_carrier m`,
  GEN_TAC THEN REWRITE_TAC[sigma_finite_measure] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `c:(A->bool)->bool = {}` THENL
     [EXISTS_TAC `(\n. {}):num->A->bool` THEN
      REWRITE_TAC[MEASURE_FINITE_EMPTY; SUBSET_REFL] THEN
      UNDISCH_TAC `UNIONS c = measure_carrier(m:A measure_space)` THEN
      ASM_REWRITE_TAC[UNIONS_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; NOT_IN_EMPTY];
      ALL_TAC] THEN
    MP_TAC(ISPEC `c:(A->bool)->bool` COUNTABLE_AS_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->A->bool` SUBST_ALL_TAC) THEN
    EXISTS_TAC `\n. UNIONS (IMAGE (f:num->A->bool) (0..n))` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_FINITE_UNIONS_FINITE THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `IMAGE (f:num->A->bool) (:num)` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[IMAGE_SUBSET; SUBSET_UNIV];
      GEN_TAC THEN MATCH_MP_TAC SUBSET_UNIONS THEN
      MATCH_MP_TAC IMAGE_SUBSET THEN REWRITE_TAC[SUBSET_NUMSEG] THEN
      ARITH_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[EXTENSION; UNIONS_GSPEC; UNIONS_IMAGE; IN_ELIM_THM;
                  IN_UNIV; IN_NUMSEG] THEN
      MESON_TAC[LE_0; LE_REFL]];
    DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `IMAGE (a:num->A->bool) (:num)` THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE];
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ASM_REWRITE_TAC[GSYM SIMPLE_IMAGE]]]);;

let OPEN_IN_COMPACT_EXHAUSTION = prove
 (`!(top:A topology) w.
        locally_compact_space top /\ hausdorff_space top /\
        second_countable top /\ open_in top w
        ==> ?k:num->A->bool.
                (!n. compact_in top (k n)) /\
                (!n. k n SUBSET k(SUC n)) /\
                UNIONS {k n | n IN (:num)} = w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?f:num->A->bool.
        (!n. ?c. compact_in top c /\ f n SUBSET c /\ c SUBSET w) /\
        w SUBSET UNIONS {f n | n IN (:num)}`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `lindelof_space(subtopology top (w:A->bool))` MP_TAC THENL
     [ASM_MESON_TAC[SECOND_COUNTABLE_SUBTOPOLOGY;
                    SECOND_COUNTABLE_IMP_LINDELOF_SPACE];
      REWRITE_TAC[LINDELOF_SPACE_SUBTOPOLOGY]] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{u:A->bool | open_in top u /\
                   ?c. compact_in top c /\ u SUBSET c /\ c SUBSET w}`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
      GEN_REWRITE_TAC I [SUBSET] THEN
      REWRITE_TAC[IN_INTER; IN_UNIONS; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      MP_TAC(ISPEC `top:A topology`
        LOCALLY_COMPACT_SPACE_NEIGHBOURHOOD_BASE_CLOSED_IN) THEN
      ASM_REWRITE_TAC[NEIGHBOURHOOD_BASE_OF] THEN
      DISCH_THEN(MP_TAC o SPECL [`w:A->bool`; `x:A`]) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `({}:A->bool) INSERT v` COUNTABLE_AS_IMAGE) THEN
    ASM_REWRITE_TAC[COUNTABLE_INSERT; NOT_INSERT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `f:num->A->bool`) THEN
    EXISTS_TAC `f:num->A->bool` THEN CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN `(f:num->A->bool) n IN {} INSERT v` MP_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THENL
       [EXISTS_TAC `{}:A->bool` THEN
        ASM_REWRITE_TAC[COMPACT_IN_EMPTY; EMPTY_SUBSET];
        FIRST_X_ASSUM(MP_TAC o SPEC `(f:num->A->bool) n` o
          GEN_REWRITE_RULE I [SET_RULE
           `(s:(A->bool)->bool) SUBSET {x | P x} <=>
            !x. x IN s ==> P x`]) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      REWRITE_TAC[SIMPLE_IMAGE] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `UNIONS (v:(A->bool)->bool)` THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `topspace top INTER w SUBSET UNIONS (v:(A->bool)->bool)` THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN SET_TAC[];
        REWRITE_TAC[UNIONS_INSERT; UNION_EMPTY; SUBSET_REFL]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->A->bool`) THEN
  EXISTS_TAC `\n. UNIONS (IMAGE (c:num->A->bool) {i:num | i <= n})` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN MATCH_MP_TAC COMPACT_IN_UNIONS THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LE; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `n:num` THEN MATCH_MP_TAC SUBSET_UNIONS THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
     [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV;
                  FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `UNIONS {(f:num->A->bool) n | n IN (:num)}` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
      X_GEN_TAC `n:num` THEN
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `(c:num->A->bool) n` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      EXISTS_TAC `UNIONS (IMAGE (c:num->A->bool) {i:num | i <= n})` THEN
      CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[LE_REFL]]]);;

let SIGMA_FINITE_COMPACTS_FINITE = prove
 (`!(top:A topology) (m:A measure_space).
        locally_compact_space top /\ hausdorff_space top /\
        second_countable top /\ measure_carrier m = topspace top /\
        (!k. compact_in top k ==> k IN measure_finite m)
        ==> sigma_finite_measure m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `topspace top:A->bool`]
    OPEN_IN_COMPACT_EXHAUSTION) THEN
  ASM_REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num->A->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[sigma_finite_measure] THEN
  EXISTS_TAC `{(k:num->A->bool) n | n IN (:num)}` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SIMPLE_IMAGE; SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  ASM_SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE]);;

(* ------------------------------------------------------------------------- *)
(* Additivity over finite disjoint indexed families.                         *)
(* ------------------------------------------------------------------------- *)

let MEASURE_VALUE_FINITE_DISJOINT_UNIONS = prove
 (`!m (a:I->A->bool) k.
        FINITE k /\ (!i. i IN k ==> a i IN measure_finite m) /\
        (!i j. i IN k /\ j IN k /\ ~(i = j) ==> DISJOINT (a i) (a j))
        ==> UNIONS (IMAGE a k) IN measure_finite m /\
            measure_value m (UNIONS (IMAGE a k)) =
            sum k (\i. measure_value m (a i))`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
   `!k. FINITE k
        ==> (!i. i IN k ==> (a:I->A->bool) i IN measure_finite m) /\
            (!i j. i IN k /\ j IN k /\ ~(i = j) ==> DISJOINT (a i) (a j))
            ==> UNIONS (IMAGE a k) IN measure_finite m /\
                measure_value m (UNIONS (IMAGE a k)) =
                sum k (\i. measure_value m (a i))`
   (fun th -> SMT_TAC[th]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; SUM_CLAUSES; MEASURE_FINITE_EMPTY;
              MEASURE_VALUE_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `k:I->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES; UNIONS_INSERT] THEN
  SUBGOAL_THEN `DISJOINT ((a:I->A->bool) i) (UNIONS (IMAGE a k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SET_RULE
     `DISJOINT (s:A->bool) (UNIONS (IMAGE (a:I->A->bool) k)) <=>
      !j. j IN k ==> DISJOINT s (a j)`] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:I->A->bool) i IN measure_finite m` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_FINITE_UNION; MEASURE_VALUE_DISJOINT_UNION]);;

(* ------------------------------------------------------------------------- *)
(* The covering outer measure inf(covering_sums p e): positivity,            *)
(* monotonicity, the empty set and countable subadditivity (interleaved      *)
(* covers indexed by NUMPAIR). Costs are assumed >= 0.                       *)
(* ------------------------------------------------------------------------- *)

let COVERING_SUMS_POS = prove
 (`!p (e:A->bool) r.
        (!z. z IN p ==> &0 <= SND z) /\ r IN covering_sums p e ==> &0 <= r`,
  REWRITE_TAC[covering_sums; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_SERIES_POS THEN
  EXISTS_TAC `\n. SND((c:num->(A->bool)#real) n)` THEN
  EXISTS_TAC `from 0` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[REAL_LE_REFL]);;

let COVERING_SUMS_EMPTY = prove
 (`!p:(A->bool)#real->bool. &0 IN covering_sums p {}`,
  GEN_TAC THEN REWRITE_TAC[covering_sums; IN_ELIM_THM] THEN
  EXISTS_TAC `(\n. ({},&0)):num->(A->bool)#real` THEN
  REWRITE_TAC[EMPTY_SUBSET; REAL_SERIES_0]);;

let COVERING_SUMS_SUBSET = prove
 (`!p (e:A->bool) e'.
        e SUBSET e' ==> covering_sums p e' SUBSET covering_sums p e`,
  REWRITE_TAC[covering_sums; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let COVERING_INF_POS = prove
 (`!p (e:A->bool).
        (!z. z IN p ==> &0 <= SND z) /\ ~(covering_sums p e = {})
        ==> &0 <= inf(covering_sums p e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INF THEN
  ASM_MESON_TAC[COVERING_SUMS_POS]);;

let COVERING_INF_LE = prove
 (`!p (e:A->bool) r.
        (!z. z IN p ==> &0 <= SND z) /\ r IN covering_sums p e
        ==> inf(covering_sums p e) <= r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INF_LE_ELEMENT THEN
  ASM_MESON_TAC[COVERING_SUMS_POS]);;

let COVERING_INF_EMPTY = prove
 (`!p:(A->bool)#real->bool.
        (!z. z IN p ==> &0 <= SND z) ==> inf(covering_sums p {}) = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COVERING_INF_LE THEN ASM_REWRITE_TAC[COVERING_SUMS_EMPTY];
    MATCH_MP_TAC COVERING_INF_POS THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[COVERING_SUMS_EMPTY]]);;

let COVERING_INF_MONO = prove
 (`!p (e:A->bool) e'.
        (!z. z IN p ==> &0 <= SND z) /\ e SUBSET e' /\
        ~(covering_sums p e' = {})
        ==> ~(covering_sums p e = {}) /\
            inf(covering_sums p e) <= inf(covering_sums p e')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `covering_sums p e' SUBSET covering_sums p (e:A->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[COVERING_SUMS_SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INF THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN MATCH_MP_TAC COVERING_INF_LE THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM SET_TAC[]]);;

let COVERING_SUMS_PREIMAGE_MAP = prove
 (`!p q u (h:A->B) e.
        (!z. z IN q ==> ({x | x IN u /\ h x IN FST z},SND z) IN p)
        ==> covering_sums q e SUBSET
            covering_sums p {x | x IN u /\ h x IN e}`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[covering_sums; IN_ELIM_THM] THEN X_GEN_TAC `r:real` THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->(B->bool)#real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n. ({x | x IN u /\ (h:A->B) x IN
                        FST((c:num->(B->bool)#real) n)},SND(c n))` THEN
  REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o SPEC `n:num`) THENL
     [DISJ1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN
      ASM_REWRITE_TAC[FST; SND; NOT_IN_EMPTY; EMPTY_GSPEC]];
    UNDISCH_TAC `(e:B->bool) SUBSET
                 UNIONS {FST((c:num->(B->bool)#real) n) | n IN (:num)}` THEN
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    MESON_TAC[]]);;

let COVERING_SUMS_PREIMAGE_BIJ = prove
 (`!p q u v (f:A->B) g t.
        (!z. z IN q ==> ({x | x IN u /\ f x IN FST z},SND z) IN p) /\
        (!z. z IN p ==> ({y | y IN v /\ g y IN FST z},SND z) IN q) /\
        (!x. x IN u ==> f x IN v /\ g(f x) = x) /\
        (!y. y IN v ==> g y IN u /\ f(g y) = y) /\
        t SUBSET v
        ==> covering_sums p {x | x IN u /\ f x IN t} = covering_sums q t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `t = {y | y IN v /\ (g:B->A) y IN {x | x IN u /\ (f:A->B) x IN t}}`
    (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `y:B` THEN ASM_CASES_TAC `(y:B) IN v` THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(t:B->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COVERING_SUMS_PREIMAGE_MAP THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC COVERING_SUMS_PREIMAGE_MAP THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two arithmetic helpers.                                                   *)
(* ------------------------------------------------------------------------- *)

let SUM_INV_POW2_NUMSEG = prove
 (`!n. sum(0..n) (\k. inv(&2 pow (k + 1))) = &1 - inv(&2 pow (n + 1))`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THENL
   [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[ADD_CLAUSES; real_pow] THEN
    MP_TAC(SPECL [`&2:real`; `(n:num) + 1`] REAL_POW_NZ) THEN
    CONV_TAC REAL_FIELD]);;

let NUMPAIR_LE = prove
 (`!n j. n <= NUMPAIR n j /\ j <= NUMPAIR n j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NUMPAIR] THEN
  MP_TAC(SPEC `n:num` LT_POW2_REFL) THEN
  SUBGOAL_THEN `1 * (2 * j + 1) <= 2 EXP n * (2 * j + 1)` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL; ARITH_RULE `1 <= x <=> ~(x = 0)`;
                EXP_EQ_0] THEN ARITH_TAC;
    REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Countable subadditivity of the covering outer measure.                    *)
(* ------------------------------------------------------------------------- *)

let COVERING_INF_COUNTABLE_UNIONS = prove
 (`!p (e:num->A->bool) l.
        (!z. z IN p ==> &0 <= SND z) /\
        (!n. ~(covering_sums p (e n) = {})) /\
        ((\n. inf(covering_sums p (e n))) real_sums l) (from 0)
        ==> ~(covering_sums p (UNIONS {e n | n IN (:num)}) = {}) /\
            inf(covering_sums p (UNIONS {e n | n IN (:num)})) <= l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d. &0 < d
        ==> ?r. r IN covering_sums p (UNIONS {(e:num->A->bool) n |
                                              n IN (:num)}) /\
                r <= l + d`
  ASSUME_TAC THENL
   [ALL_TAC;
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&1:real`) THEN REWRITE_TAC[REAL_LT_01] THEN
      SET_TAC[];
      REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `(inf(covering_sums p (UNIONS {(e:num->A->bool) n | n IN (:num)})) -
         l) / &2`) THEN
      ASM_REWRITE_TAC[REAL_HALF; REAL_SUB_LT; NOT_EXISTS_THM] THEN
      X_GEN_TAC `r:real` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`p:(A->bool)#real->bool`;
                     `UNIONS {(e:num->A->bool) n | n IN (:num)}`; `r:real`]
             COVERING_INF_LE) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH
       `!l i r:real. l < i /\ r <= l + (i - l) / &2 ==> ~(i <= r)`) THEN
      EXISTS_TAC `l:real` THEN ASM_REWRITE_TAC[]]] THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. ?c:num->(A->bool)#real.
        (!j. c j IN p \/ c j = ({},&0)) /\
        (e:num->A->bool) n SUBSET UNIONS {FST(c j) | j IN (:num)} /\
        real_summable (from 0) (\j. SND(c j)) /\
        real_infsum (from 0) (\j. SND(c j)) <
        inf(covering_sums p (e n)) + d * inv(&2 pow (n + 1))`
  MP_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`covering_sums p ((e:num->A->bool) n)`;
                   `inf(covering_sums p ((e:num->A->bool) n)) +
                    d * inv(&2 pow (n + 1))`] INF_APPROACH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[COVERING_SUMS_POS];
        REWRITE_TAC[REAL_LT_ADDR] THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]];
      REWRITE_TAC[covering_sums; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `c:num->(A->bool)#real` STRIP_ASSUME_TAC)
       ASSUME_TAC)) THEN
      EXISTS_TAC `c:num->(A->bool)#real` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP REAL_SUMS_SUMMABLE) THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->num->(A->bool)#real`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `?cc:num->(A->bool)#real.
        (!k. cc k IN p \/ cc k = ({},&0)) /\
        (!n j. cc(NUMPAIR n j) = c n j) /\
        (!k. ~(?n j. k = NUMPAIR n j) ==> cc k = ({},&0))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\k. if ?n j. k = NUMPAIR n j
                    then (c:num->num->(A->bool)#real) (NUMFST k) (NUMSND k)
                    else ({},&0)` THEN
    REWRITE_TAC[NUMPAIR_DEST] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SMT_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. &0 <= SND((cc:num->(A->bool)#real) k)` ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o SPEC `k:num` o check
     (fun th -> is_forall(concl th) &&
                is_disj(snd(dest_forall(concl th))))) THEN
    ASM_SIMP_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n j. &0 <= SND((c:num->num->(A->bool)#real) n j)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!kk. sum(0..kk) (\k. SND((cc:num->(A->bool)#real) k)) <= l + d`
  ASSUME_TAC THENL
   [X_GEN_TAC `kk:num` THEN
    SUBGOAL_THEN
     `sum(0..kk) (\k. SND((cc:num->(A->bool)#real) k)) =
      sum {k | k IN 0..kk /\ ?n j. k = NUMPAIR n j}
          (\k. SND((cc:num->(A->bool)#real) k))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [MESON_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `x:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(cc:num->(A->bool)#real) x = ({},&0)` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]; REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum {n,j | n IN 0..kk /\ j IN 0..kk}
          (\(n,j). SND((c:num->num->(A->bool)#real) n j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_INCLUDED THEN
      EXISTS_TAC `\(n:num,j:num). NUMPAIR n j` THEN
      SIMP_TAC[FINITE_PRODUCT; FINITE_NUMSEG; FINITE_RESTRICT] THEN
      ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
      REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `j:num`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      EXISTS_TAC `(n:num,j:num)` THEN
      ASM_REWRITE_TAC[IN_ELIM_PAIR_THM; IN_NUMSEG; LE_0; REAL_LE_REFL] THEN
      MP_TAC(SPECL [`n:num`; `j:num`] NUMPAIR_LE) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`0..kk`; `\i:num. 0..kk`;
                   `\i j. SND((c:num->num->(A->bool)#real) i j)`]
           SUM_SUM_PRODUCT) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum(0..kk) (\n. inf(covering_sums p ((e:num->A->bool) n)) +
                     d * inv(&2 pow (n + 1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `real_infsum (from 0) (\j. SND((c:num->num->(A->bool)#real) n j))` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\j. SND((c:num->num->(A->bool)#real) n j)`; `from 0`; `kk:num`]
         REAL_PARTIAL_SUMS_LE_INFSUM) THEN
        ASM_REWRITE_TAC[FROM_0; INTER_UNIV] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM FROM_0];
        ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_ADD_NUMSEG; SUM_LMUL; SUM_INV_POW2_NUMSEG] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a <= l /\ &0 <= d /\ &0 <= d * i ==> a + d * (&1 - i) <= l + d:real`) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL; REAL_LE_INV_EQ; REAL_POW_LE;
                 REAL_POS] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INFSUM_UNIQUE) THEN
    MP_TAC(ISPECL
     [`\n. inf(covering_sums p ((e:num->A->bool) n))`; `from 0`; `kk:num`]
     REAL_PARTIAL_SUMS_LE_INFSUM) THEN
    REWRITE_TAC[FROM_0; INTER_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM FROM_0] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[COVERING_INF_POS]; ASM_SMT_TAC[REAL_SUMS_SUMMABLE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\k. SND((cc:num->(A->bool)#real) k)`; `0`; `l + d:real`]
         REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `real_infsum (from 0) (\k. SND((cc:num->(A->bool)#real) k))` THEN
  ASM_REWRITE_TAC[covering_sums; IN_ELIM_THM] THEN
  EXISTS_TAC `cc:num->(A->bool)#real` THEN
  ASM_REWRITE_TAC[REAL_SUMS_INFSUM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV]) THEN
  REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
  X_GEN_TAC `x:A` THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:A`] o check
   (fun th -> try fst(dest_var(fst(dest_forall(concl th)))) = "n"
              with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
  EXISTS_TAC `NUMPAIR n j` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Caratheodory's theorem for caratheodory_measure: the sets satisfying the  *)
(* Caratheodory condition form a sigma-algebra on which the covering outer   *)
(* measure is countably additive, and the space is complete.                 *)
(* ------------------------------------------------------------------------- *)

let COVERING_SUMS_NONEMPTY_MONO = prove
 (`!p (e:A->bool) e'.
        e SUBSET e' /\ ~(covering_sums p e' = {})
        ==> ~(covering_sums p e = {})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `covering_sums p e' SUBSET covering_sums p (e:A->bool)`
  MP_TAC THENL [ASM_SIMP_TAC[COVERING_SUMS_SUBSET]; ASM SET_TAC[]]);;

let REAL_SUMS_PAIR_SEQ = prove
 (`!x y:real.
        ((\n. if n = 0 then x else if n = 1 then y else &0) real_sums
         (x + y)) (from 0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`(\n. if n = 0 then x else if n = 1 then y else &0):
                  num->real`; `{0,1}`; `from 0`]
         REAL_SERIES_FINITE_SUPPORT) THEN
  REWRITE_TAC[FROM_0; INTER_UNIV; FINITE_INSERT; FINITE_EMPTY] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_RULE `~(0 = 1) /\ ~(1 = 0)`;
                REAL_ADD_RID]]);;

let COVERING_INF_UNION = prove
 (`!p (a:A->bool) b.
        (!z. z IN p ==> &0 <= SND z) /\
        ~(covering_sums p a = {}) /\ ~(covering_sums p b = {})
        ==> ~(covering_sums p (a UNION b) = {}) /\
            inf(covering_sums p (a UNION b)) <=
            inf(covering_sums p a) + inf(covering_sums p b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`;
                 `\n:num. if n = 0 then a else if n = 1 then b else {}:A->bool`;
                 `inf(covering_sums p (a:A->bool)) + inf(covering_sums p b)`]
         COVERING_INF_COUNTABLE_UNIONS) THEN
  REWRITE_TAC[MEASURE_UNIONS_PAIR_SEQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[COVERING_SUMS_EMPTY];
    MP_TAC(SPECL [`inf(covering_sums p (a:A->bool))`;
                  `inf(covering_sums p (b:A->bool))`] REAL_SUMS_PAIR_SEQ) THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC REAL_SUMS_IFF THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `n = 1` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COVERING_INF_EMPTY]]);;

let UNIONS_LE_0 = prove
 (`!a:num->A->bool. UNIONS {a k | k <= 0} = a 0`,
  REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; LE] THEN MESON_TAC[]);;

let UNIONS_LE_SUC = prove
 (`!(a:num->A->bool) n.
        UNIONS {a k | k <= SUC n} = UNIONS {a k | k <= n} UNION a(SUC n)`,
  REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNION; LE] THEN
  MESON_TAC[]);;

let UNIONS_LT_0 = prove
 (`!a:num->A->bool. UNIONS {a k | k < 0} = {}`,
  REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; LT; NOT_IN_EMPTY]);;

let CARA_UNIONS_LT_SUC = prove
 (`!(a:num->A->bool) n.
        UNIONS {a k | k < SUC n} = a n UNION UNIONS {a k | k < n}`,
  REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNION; LT] THEN
  MESON_TAC[]);;

let MEASURE_DISJOINTED_EXPLICIT = prove
 (`!a:num->A->bool.
        (!i j. ~(i = j)
               ==> DISJOINT (a i DIFF UNIONS {a k | k < i})
                            (a j DIFF UNIONS {a k | k < j})) /\
        UNIONS {a n DIFF UNIONS {a k | k < n} | n IN (:num)} =
        UNIONS {a n | n IN (:num)}`,
  GEN_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_DIFF; UNIONS_GSPEC;
                IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[LT_CASES];
    REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [MESON_TAC[];
      GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The Caratheodory condition: closure properties.                          *)
(* ------------------------------------------------------------------------- *)

let CARA_CARRIER = prove
 (`!u (p:(A->bool)#real->bool).
        (!z. z IN p ==> &0 <= SND z)
        ==> (u SUBSET u /\
             !e. e SUBSET u /\ ~(covering_sums p e = {})
                 ==> inf(covering_sums p (e INTER u)) +
                     inf(covering_sums p (e DIFF u)) <=
                     inf(covering_sums p e))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SUBSET_REFL] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SET_RULE
   `(e:A->bool) SUBSET u ==> e INTER u = e /\ e DIFF u = {}`;
   COVERING_INF_EMPTY] THEN
  REAL_ARITH_TAC);;

let CARA_EMPTY = prove
 (`!u (p:(A->bool)#real->bool).
        (!z. z IN p ==> &0 <= SND z)
        ==> ({} SUBSET u /\
             !e. e SUBSET u /\ ~(covering_sums p e = {})
                 ==> inf(covering_sums p (e INTER {})) +
                     inf(covering_sums p (e DIFF {})) <=
                     inf(covering_sums p e))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[EMPTY_SUBSET; INTER_EMPTY; DIFF_EMPTY] THEN
  ASM_SIMP_TAC[COVERING_INF_EMPTY; REAL_ADD_LID; REAL_LE_REFL]);;

let CARA_COMPL = prove
 (`!u (p:(A->bool)#real->bool) s.
        (!z. z IN p ==> &0 <= SND z) /\
        (s SUBSET u /\
         !e. e SUBSET u /\ ~(covering_sums p e = {})
             ==> inf(covering_sums p (e INTER s)) +
                 inf(covering_sums p (e DIFF s)) <=
                 inf(covering_sums p e))
        ==> ((u DIFF s) SUBSET u /\
             !e. e SUBSET u /\ ~(covering_sums p e = {})
                 ==> inf(covering_sums p (e INTER (u DIFF s))) +
                     inf(covering_sums p (e DIFF (u DIFF s))) <=
                     inf(covering_sums p e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SUBSET_DIFF] THEN
  X_GEN_TAC `e:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool`) THEN
  ASM_SIMP_TAC[SET_RULE
   `(e:A->bool) SUBSET u
    ==> e INTER (u DIFF s) = e DIFF s /\ e DIFF (u DIFF s) = e INTER s`] THEN
  REAL_ARITH_TAC);;

let CARA_UNION = prove
 (`!u (p:(A->bool)#real->bool) s t.
        (!z. z IN p ==> &0 <= SND z) /\
        (s SUBSET u /\
         !e. e SUBSET u /\ ~(covering_sums p e = {})
             ==> inf(covering_sums p (e INTER s)) +
                 inf(covering_sums p (e DIFF s)) <=
                 inf(covering_sums p e)) /\
        (t SUBSET u /\
         !e. e SUBSET u /\ ~(covering_sums p e = {})
             ==> inf(covering_sums p (e INTER t)) +
                 inf(covering_sums p (e DIFF t)) <=
                 inf(covering_sums p e))
        ==> ((s UNION t) SUBSET u /\
             !e. e SUBSET u /\ ~(covering_sums p e = {})
                 ==> inf(covering_sums p (e INTER (s UNION t))) +
                     inf(covering_sums p (e DIFF (s UNION t))) <=
                     inf(covering_sums p e))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qs"))
                    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qt")))) THEN
  ASM_REWRITE_TAC[UNION_SUBSET] THEN
  X_GEN_TAC `e:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(covering_sums p (e DIFF s:A->bool) = {}) /\
    ~(covering_sums p (e INTER s:A->bool) = {}) /\
    ~(covering_sums p ((e DIFF s) INTER t:A->bool) = {})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC COVERING_SUMS_NONEMPTY_MONO THEN
    EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "qs" (MP_TAC o SPEC `e:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "qt" (MP_TAC o SPEC `e DIFF s:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `e INTER s:A->bool`;
                 `(e DIFF s) INTER t:A->bool`] COVERING_INF_UNION) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SET_RULE `(e INTER s) UNION ((e DIFF s) INTER t) =
                        (e:A->bool) INTER (s UNION t)`;
              SET_RULE `((e:A->bool) DIFF s) DIFF t = e DIFF (s UNION t)`] THEN
  REAL_ARITH_TAC);;

let CARA_INTER = prove
 (`!u (p:(A->bool)#real->bool) s t.
        (!z. z IN p ==> &0 <= SND z) /\
        (s SUBSET u /\
         !e. e SUBSET u /\ ~(covering_sums p e = {})
             ==> inf(covering_sums p (e INTER s)) +
                 inf(covering_sums p (e DIFF s)) <=
                 inf(covering_sums p e)) /\
        (t SUBSET u /\
         !e. e SUBSET u /\ ~(covering_sums p e = {})
             ==> inf(covering_sums p (e INTER t)) +
                 inf(covering_sums p (e DIFF t)) <=
                 inf(covering_sums p e))
        ==> ((s INTER t) SUBSET u /\
             !e. e SUBSET u /\ ~(covering_sums p e = {})
                 ==> inf(covering_sums p (e INTER (s INTER t))) +
                     inf(covering_sums p (e DIFF (s INTER t))) <=
                     inf(covering_sums p e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) INTER t = u DIFF ((u DIFF s) UNION (u DIFF t))`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CARA_COMPL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CARA_UNION THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC CARA_COMPL THEN ASM_REWRITE_TAC[]);;

let CARA_DIFF = prove
 (`!u (p:(A->bool)#real->bool) s t.
        (!z. z IN p ==> &0 <= SND z) /\
        (s SUBSET u /\
         !e. e SUBSET u /\ ~(covering_sums p e = {})
             ==> inf(covering_sums p (e INTER s)) +
                 inf(covering_sums p (e DIFF s)) <=
                 inf(covering_sums p e)) /\
        (t SUBSET u /\
         !e. e SUBSET u /\ ~(covering_sums p e = {})
             ==> inf(covering_sums p (e INTER t)) +
                 inf(covering_sums p (e DIFF t)) <=
                 inf(covering_sums p e))
        ==> ((s DIFF t) SUBSET u /\
             !e. e SUBSET u /\ ~(covering_sums p e = {})
                 ==> inf(covering_sums p (e INTER (s DIFF t))) +
                     inf(covering_sums p (e DIFF (s DIFF t))) <=
                     inf(covering_sums p e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) DIFF t = s INTER (u DIFF t)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CARA_INTER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CARA_COMPL THEN ASM_REWRITE_TAC[]);;

let CARA_UNIONS_LT = prove
 (`!u (p:(A->bool)#real->bool) (a:num->A->bool).
        (!z. z IN p ==> &0 <= SND z) /\
        (!n. (a n SUBSET u /\
              !e. e SUBSET u /\ ~(covering_sums p e = {})
                  ==> inf(covering_sums p (e INTER a n)) +
                      inf(covering_sums p (e DIFF a n)) <=
                      inf(covering_sums p e)))
        ==> !n. (UNIONS {a k | k < n} SUBSET u /\
                 !e. e SUBSET u /\ ~(covering_sums p e = {})
                     ==> inf(covering_sums p (e INTER UNIONS {a k | k < n})) +
                         inf(covering_sums p (e DIFF UNIONS {a k | k < n})) <=
                         inf(covering_sums p e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[UNIONS_LT_0] THEN
    MATCH_MP_TAC CARA_EMPTY THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[CARA_UNIONS_LT_SUC] THEN MATCH_MP_TAC CARA_UNION THEN
    ASM_REWRITE_TAC[]]);;

let CARA_DISJOINT_UNIONS = prove
 (`!u (p:(A->bool)#real->bool) (a:num->A->bool).
        (!z. z IN p ==> &0 <= SND z) /\
        (!n. (a n SUBSET u /\
              !e. e SUBSET u /\ ~(covering_sums p e = {})
                  ==> inf(covering_sums p (e INTER a n)) +
                      inf(covering_sums p (e DIFF a n)) <=
                      inf(covering_sums p e))) /\
        (!i j. ~(i = j) ==> DISJOINT (a i) (a j))
        ==> (UNIONS {a n | n IN (:num)} SUBSET u /\
             !e. e SUBSET u /\ ~(covering_sums p e = {})
                 ==> inf(covering_sums p (e INTER UNIONS {a n | n IN (:num)})) +
                     inf(covering_sums p (e DIFF UNIONS {a n | n IN (:num)})) <=
                     inf(covering_sums p e)) /\
            !e. e SUBSET u /\ ~(covering_sums p e = {})
                ==> ((\n. inf(covering_sums p (e INTER a n))) real_sums
                     inf(covering_sums p (e INTER UNIONS {a n | n IN (:num)})))
                    (from 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qa"))
                    ASSUME_TAC)) THEN
  ABBREV_TAC `S = UNIONS {(a:num->A->bool) n | n IN (:num)}` THEN
  SUBGOAL_THEN `(S:A->bool) SUBSET u` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ss:num->A->bool.
        ss 0 = a 0 /\ (!n. ss(SUC n) = ss n UNION a(SUC n)) /\
        (!n. DISJOINT (ss n) (a(SUC n))) /\ (!n. ss n SUBSET S) /\
        (!n. ss n SUBSET u) /\
        (!n e. e SUBSET u /\ ~(covering_sums p e = {})
               ==> inf(covering_sums p (e INTER ss n)) +
                   inf(covering_sums p (e DIFF ss n)) <=
                   inf(covering_sums p e))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\n. UNIONS {(a:num->A->bool) k | k <= n}` THEN
    REWRITE_TAC[UNIONS_LE_0; UNIONS_LE_SUC] THEN CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN
      REWRITE_TAC[SET_RULE
       `DISJOINT (UNIONS s) (t:A->bool) <=> !x. x IN s ==> DISJOINT x t`] THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "S" THEN
      REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM FORALL_AND_THM] THEN INDUCT_TAC THEN
    REWRITE_TAC[UNIONS_LE_0; UNIONS_LE_SUC] THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC CARA_UNION THEN ASM_REWRITE_TAC[]];
    POP_ASSUM(LABEL_TAC "qss")] THEN
  SUBGOAL_THEN
   `!e. e SUBSET u /\ ~(covering_sums p e = {})
        ==> real_summable (from 0)
             (\n. inf(covering_sums p (e INTER (a:num->A->bool) n))) /\
            real_infsum (from 0)
             (\n. inf(covering_sums p (e INTER (a:num->A->bool) n))) =
            inf(covering_sums p (e INTER S)) /\
            inf(covering_sums p (e INTER S)) +
            inf(covering_sums p (e DIFF S)) <= inf(covering_sums p e)`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n. ~(covering_sums p (e INTER (a:num->A->bool) n) = {})`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC COVERING_SUMS_NONEMPTY_MONO THEN
      EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. &0 <= inf(covering_sums p (e INTER (a:num->A->bool) n))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC COVERING_INF_POS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(covering_sums p (e INTER S:A->bool) = {})` ASSUME_TAC THENL
     [MATCH_MP_TAC COVERING_SUMS_NONEMPTY_MONO THEN
      EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!N. sum(0..N)
          (\n. inf(covering_sums p (e INTER (a:num->A->bool) n))) <=
          inf(covering_sums p (e INTER ss N))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; REAL_LE_REFL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
      USE_THEN "qa" (MP_TAC o SPECL
       [`SUC N`;
        `e INTER ((ss:num->A->bool) N UNION (a:num->A->bool)(SUC N))`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `e:A->bool` THEN
          ASM_REWRITE_TAC[INTER_SUBSET];
          MATCH_MP_TAC COVERING_SUMS_NONEMPTY_MONO THEN
          EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET]];
        ALL_TAC] THEN
      MP_TAC(SPEC `N:num` (ASSUME
       `!n. DISJOINT ((ss:num->A->bool) n) ((a:num->A->bool)(SUC n))`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (SET_RULE
       `!s t e:A->bool. DISJOINT s t
              ==> (e INTER (s UNION t)) INTER t = e INTER t /\
                  (e INTER (s UNION t)) DIFF t = e INTER s`) th]) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!N. inf(covering_sums p (e INTER (ss:num->A->bool) N)) +
          inf(covering_sums p (e DIFF S)) <= inf(covering_sums p e)`
    ASSUME_TAC THENL
     [X_GEN_TAC `N:num` THEN
      USE_THEN "qss" (MP_TAC o SPECL [`N:num`; `e:A->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `e DIFF S:A->bool`;
                     `e DIFF (ss:num->A->bool) N`] COVERING_INF_MONO) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(SPEC `N:num` (ASSUME `!n. (ss:num->A->bool) n SUBSET S`)) THEN
          SET_TAC[];
          MATCH_MP_TAC COVERING_SUMS_NONEMPTY_MONO THEN
          EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[SUBSET_DIFF]];
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n. inf(covering_sums p (e INTER (a:num->A->bool) n))`; `0`;
      `inf(covering_sums p (e INTER S:A->bool))`]
     REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `N:num` THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `inf(covering_sums p (e INTER (ss:num->A->bool) N))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `e INTER (ss:num->A->bool) N`;
                     `e INTER S:A->bool`] COVERING_INF_MONO) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MP_TAC(SPEC `N:num` (ASSUME `!n. (ss:num->A->bool) n SUBSET S`)) THEN
        SET_TAC[];
        SIMP_TAC[]];
      STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`\n. inf(covering_sums p (e INTER (a:num->A->bool) n))`; `0`;
      `inf(covering_sums p e) - inf(covering_sums p (e DIFF S:A->bool))`]
     REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `N:num` THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `inf(covering_sums p (e INTER (ss:num->A->bool) N))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `N:num` (ASSUME
       `!N. inf(covering_sums p (e INTER (ss:num->A->bool) N)) +
            inf(covering_sums p (e DIFF S)) <= inf(covering_sums p e)`)) THEN
      REAL_ARITH_TAC;
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`p:(A->bool)#real->bool`;
                   `\n. e INTER (a:num->A->bool) n`;
                   `real_infsum (from 0)
                     (\n. inf(covering_sums p (e INTER (a:num->A->bool) n)))`]
           COVERING_INF_COUNTABLE_UNIONS) THEN
    ASM_REWRITE_TAC[REAL_SUMS_INFSUM] THEN
    SUBGOAL_THEN
     `UNIONS {e INTER (a:num->A->bool) n | n IN (:num)} = e INTER S`
    SUBST1_TAC THENL
     [EXPAND_TAC "S" THEN
      REWRITE_TAC[EXTENSION; IN_INTER; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      MESON_TAC[];
      STRIP_TAC] THEN
    CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `e:A->bool` THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  ASM_REWRITE_TAC[REAL_SUMS_INFSUM]);;

let CARA_COUNTABLE_UNIONS = prove
 (`!u (p:(A->bool)#real->bool) (c:(A->bool)->bool).
        (!z. z IN p ==> &0 <= SND z) /\
        COUNTABLE c /\
        (!s. s IN c ==> (s SUBSET u /\
                         !e. e SUBSET u /\ ~(covering_sums p e = {})
                             ==> inf(covering_sums p (e INTER s)) +
                                 inf(covering_sums p (e DIFF s)) <=
                                 inf(covering_sums p e)))
        ==> (UNIONS c SUBSET u /\
             !e. e SUBSET u /\ ~(covering_sums p e = {})
                 ==> inf(covering_sums p (e INTER UNIONS c)) +
                     inf(covering_sums p (e DIFF UNIONS c)) <=
                     inf(covering_sums p e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `c:(A->bool)->bool = {}` THENL
   [ASM_REWRITE_TAC[UNIONS_0] THEN MATCH_MP_TAC CARA_EMPTY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `c:(A->bool)->bool` COUNTABLE_AS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A->bool` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_IMAGE; IN_UNIV]) THEN
  MP_TAC(ISPEC `f:num->A->bool` MEASURE_DISJOINTED_EXPLICIT) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`u:A->bool`; `p:(A->bool)#real->bool`;
                 `\n. (f:num->A->bool) n DIFF UNIONS {f k | k < n}`]
         CARA_DISJOINT_UNIONS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CARA_DIFF THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`u:A->bool`; `p:(A->bool)#real->bool`; `f:num->A->bool`]
           CARA_UNIONS_LT) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[SIMPLE_IMAGE] THEN SIMP_TAC[]]);;

let CARATHEODORY_MEASURE = prove
 (`!u (p:(A->bool)#real->bool).
        (!z. z IN p ==> &0 <= SND z)
        ==> measure_sets(caratheodory_measure u p) =
            {s | (s SUBSET u /\
                   !e. e SUBSET u /\ ~(covering_sums p e = {})
                       ==> inf(covering_sums p (e INTER s)) +
                           inf(covering_sums p (e DIFF s)) <=
                           inf(covering_sums p e))} /\
            measure_finite(caratheodory_measure u p) =
            {s | s IN measure_sets(caratheodory_measure u p) /\
                 ~(covering_sums p s = {})} /\
            (!s. s IN measure_finite(caratheodory_measure u p)
                 ==> measure_value(caratheodory_measure u p) s =
                     inf(covering_sums p s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[caratheodory_measure; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC
   `cs = {s:A->bool | (s SUBSET u /\
                          !e. e SUBSET u /\ ~(covering_sums p e = {})
                              ==> inf(covering_sums p (e INTER s)) +
                                  inf(covering_sums p (e DIFF s)) <=
                                  inf(covering_sums p e))}` THEN
  ABBREV_TAC
   `fs = {s:A->bool | s IN cs /\ ~(covering_sums p s = {})}` THEN
  ABBREV_TAC
   `v = \s:A->bool. if s IN fs then inf(covering_sums p s) else &0` THEN
  SUBGOAL_THEN
   `!s:A->bool. s IN cs <=> (s SUBSET u /\
                          !e. e SUBSET u /\ ~(covering_sums p e = {})
                              ==> inf(covering_sums p (e INTER s)) +
                                  inf(covering_sums p (e DIFF s)) <=
                                  inf(covering_sums p e))`
  (LABEL_TAC "cs") THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:A->bool. s IN fs <=> s IN cs /\ ~(covering_sums p s = {})`
  (LABEL_TAC "fs") THENL
   [EXPAND_TAC "fs" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`cs:(A->bool)->bool`; `fs:(A->bool)->bool`;
                 `v:(A->bool)->real`] MEASURE_SPACE_COMPONENTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[sigma_algebra] THEN
      SUBGOAL_THEN `UNIONS cs = u:A->bool` SUBST1_TAC THENL
       [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [REWRITE_TAC[UNIONS_SUBSET] THEN
          USE_THEN "cs" (fun th -> SIMP_TAC[th]);
          REWRITE_TAC[SUBSET; IN_UNIONS] THEN X_GEN_TAC `x:A` THEN
          DISCH_TAC THEN EXISTS_TAC `u:A->bool` THEN
          USE_THEN "cs" (fun th -> REWRITE_TAC[th]) THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARA_CARRIER THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      USE_THEN "cs" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [MATCH_MP_TAC CARA_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `a:A->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC CARA_COMPL THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `c:(A->bool)->bool` THEN STRIP_TAC THEN
        MATCH_MP_TAC CARA_COUNTABLE_UNIONS THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `c SUBSET (cs:(A->bool)->bool)` THEN
        USE_THEN "cs" (fun th -> REWRITE_TAC[SUBSET; th]) THEN
        DISCH_THEN ACCEPT_TAC];
      USE_THEN "fs" (fun th -> SIMP_TAC[SUBSET; th]);
      USE_THEN "fs" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cs" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [MATCH_MP_TAC CARA_EMPTY THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        MESON_TAC[COVERING_SUMS_EMPTY]];
      EXPAND_TAC "v" THEN USE_THEN "fs" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC COVERING_INF_POS THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "v" THEN SIMP_TAC[];
      X_GEN_TAC `a:num->A->bool` THEN
      USE_THEN "fs" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cs" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`u:A->bool`; `p:(A->bool)#real->bool`; `a:num->A->bool`]
             CARA_DISJOINT_UNIONS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (MP_TAC o SPEC `UNIONS {(a:num->A->bool) n | n IN (:num)}`)) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "v" THEN
      USE_THEN "fs" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cs" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[INTER_IDEMPOT; MATCH_MP
       (SET_RULE `!s t:A->bool. s SUBSET t ==> t INTER s = s`)
       (SPEC_ALL(ISPEC `a:num->A->bool` MEASURE_SEQ_SUBSET_UNIONS))] THEN
      DISCH_TAC THEN
      ASM_CASES_TAC
       `covering_sums p (UNIONS {(a:num->A->bool) n | n IN (:num)}) = {}` THEN
      ASM_REWRITE_TAC[] THENL
       [STRIP_TAC THEN
        UNDISCH_TAC
         `covering_sums p (UNIONS {(a:num->A->bool) n | n IN (:num)}) = {}` THEN
        REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check
         (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "real_summable" with Failure _ -> false)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `a:num->A->bool`;
                       `real_infsum (from 0)
                         (\n. inf(covering_sums p ((a:num->A->bool) n)))`]
               COVERING_INF_COUNTABLE_UNIONS) THEN
        ASM_REWRITE_TAC[REAL_SUMS_INFSUM] THEN SIMP_TAC[];
        SUBGOAL_THEN `!n. ~(covering_sums p ((a:num->A->bool) n) = {})`
        ASSUME_TAC THENL
         [GEN_TAC THEN MATCH_MP_TAC COVERING_SUMS_NONEMPTY_MONO THEN
          EXISTS_TAC `UNIONS {(a:num->A->bool) n | n IN (:num)}` THEN
          ASM_REWRITE_TAC[MEASURE_SEQ_SUBSET_UNIONS];
          ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[REAL_SUMS_SUMMABLE]]];
      MAP_EVERY X_GEN_TAC [`s:A->bool`; `t:A->bool`] THEN
      EXPAND_TAC "v" THEN USE_THEN "fs" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cs" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `t:A->bool` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `e:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `e INTER s:A->bool`;
                     `t:A->bool`] COVERING_INF_MONO) THEN
      MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `e DIFF s:A->bool`;
                     `e:A->bool`] COVERING_INF_MONO) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [SET_TAC[]; STRIP_TAC] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [EXPAND_TAC "fs" THEN REWRITE_TAC[];
      EXPAND_TAC "v" THEN SIMP_TAC[]]]);;

let CARA_PREIMAGE_SETS_BIJ = prove
 (`!u v p q (f:A->B) g s.
        (!z. z IN p ==> &0 <= SND z) /\
        (!z. z IN q ==> &0 <= SND z) /\
        (!z. z IN q ==> ({x | x IN u /\ f x IN FST z},SND z) IN p) /\
        (!z. z IN p ==> ({y | y IN v /\ g y IN FST z},SND z) IN q) /\
        (!x. x IN u ==> f x IN v /\ g(f x) = x) /\
        (!y. y IN v ==> g y IN u /\ f(g y) = y) /\
        s IN measure_sets(caratheodory_measure v q)
        ==> {x | x IN u /\ f x IN s} IN
            measure_sets(caratheodory_measure u p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "posp posq pf pg fu gv s" THEN
  REMOVE_THEN "s" MP_TAC THEN
  MP_TAC(ISPECL [`v:B->bool`; `q:(B->bool)#real->bool`]
    CARATHEODORY_MEASURE) THEN
  MP_TAC(ISPECL [`u:A->bool`; `p:(A->bool)#real->bool`]
    CARATHEODORY_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN INTRO_TAC "su cara" THEN
  CONJ_TAC THENL [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC]
    THEN
  X_GEN_TAC `e:A->bool` THEN INTRO_TAC "eu ne" THEN
  SUBGOAL_THEN
   `e INTER {x | x IN u /\ (f:A->B) x IN s} =
    {x | x IN u /\ f x IN ({y | y IN v /\ (g:B->A) y IN e} INTER s)} /\
    e DIFF {x | x IN u /\ (f:A->B) x IN s} =
    {x | x IN u /\ f x IN ({y | y IN v /\ (g:B->A) y IN e} DIFF s)}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTER; IN_DIFF] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN u` THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(e:A->bool) SUBSET u` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{y | y IN v /\ (g:B->A) y IN e} INTER s SUBSET v /\
                {y | y IN v /\ (g:B->A) y IN e} DIFF s SUBSET v /\
                {y | y IN v /\ (g:B->A) y IN e} SUBSET v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_DIFF; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `covering_sums q {y | y IN v /\ (g:B->A) y IN e} = covering_sums p e`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COVERING_SUMS_PREIMAGE_BIJ THEN
    MAP_EVERY EXISTS_TAC [`u:A->bool`; `f:A->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `q:(B->bool)#real->bool`;
                 `u:A->bool`; `v:B->bool`; `f:A->B`; `g:B->A`;
                 `{y | y IN v /\ (g:B->A) y IN e} INTER s`]
    COVERING_SUMS_PREIMAGE_BIJ) THEN
  MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `q:(B->bool)#real->bool`;
                 `u:A->bool`; `v:B->bool`; `f:A->B`; `g:B->A`;
                 `{y | y IN v /\ (g:B->A) y IN e} DIFF s`]
    COVERING_SUMS_PREIMAGE_BIJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  USE_THEN "cara" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Measurable functions of :A measure_space.                                 *)
(* ------------------------------------------------------------------------- *)

let MEASURE_SETS_LT_FROM_GT = prove
 (`!m (g:A->real).
        (!t. {x | x IN measure_carrier m /\ t < g x} IN measure_sets m)
        ==> !t. {x | x IN measure_carrier m /\ g x < t} IN measure_sets m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ (g:A->real) x < t} =
    UNIONS {measure_carrier m DIFF
            {x | x IN measure_carrier m /\ t - inv(&n + &1) < g x} |
            n IN (:num)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN measure_carrier m` THEN
    ASM_REWRITE_TAC[REAL_NOT_LT] THEN EQ_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPEC `t - (g:A->real) x` REAL_ARCH_INV) THEN
      ASM_REWRITE_TAC[REAL_SUB_LT] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `n:num` THEN
      SUBGOAL_THEN `inv(&n + &1) <= inv(&n:real)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV2 THEN
        ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ] THEN REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
      MP_TAC(SPEC `&n + &1:real` REAL_LT_INV) THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN GEN_TAC THEN
    MATCH_MP_TAC MEASURE_SETS_DIFF THEN
    ASM_REWRITE_TAC[MEASURE_SETS_CARRIER]]);;

let MEASURE_SETS_LE_FROM_GT = prove
 (`!m (g:A->real).
        (!t. {x | x IN measure_carrier m /\ t < g x} IN measure_sets m)
        ==> (!t. {x | x IN measure_carrier m /\ g x <= t} IN
                 measure_sets m) /\
            (!t. {x | x IN measure_carrier m /\ t <= g x} IN
                 measure_sets m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_SETS_LT_FROM_GT) THEN
  CONJ_TAC THEN X_GEN_TAC `t:real` THENL
   [SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ (g:A->real) x <= t} =
      measure_carrier m DIFF {x | x IN measure_carrier m /\ t < g x}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; REAL_NOT_LT] THEN
      MESON_TAC[REAL_NOT_LT];
      ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_SETS_CARRIER]];
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ t <= (g:A->real) x} =
      measure_carrier m DIFF {x | x IN measure_carrier m /\ g x < t}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; REAL_NOT_LT] THEN
      MESON_TAC[REAL_NOT_LT];
      ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_SETS_CARRIER]]]);;

let MEASURE_MEASURABLE_COMPONENTWISE = prove
 (`!m (f:A->real^N).
        measure_measurable m f <=>
        !i t. 1 <= i /\ i <= dimindex(:N)
              ==> {x | x IN measure_carrier m /\ t < f x$i} IN
                  measure_sets m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_measurable] THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{y:real^N | y$i > t}`) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN
    REWRITE_TAC[IN_ELIM_THM; real_gt];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!i t. 1 <= i /\ i <= dimindex(:N)
          ==> {x | x IN measure_carrier m /\ (f:A->real^N) x$i < t} IN
              measure_sets m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (f:A->real^N) x$i`]
      MEASURE_SETS_LT_FROM_GT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_COUNTABLE_UNION_OPEN_INTERVALS) THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(real^N->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ (f:A->real^N) x IN u} =
    UNIONS (IMAGE (\w. {x | x IN measure_carrier m /\ f x IN w}) D)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[UNIONS_IMAGE] THEN
    REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
  ASM_SIMP_TAC[COUNTABLE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `w:real^N->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real^N->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real^N` (X_CHOOSE_THEN `b:real^N`
    SUBST1_TAC) o CONJUNCT2) THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ (f:A->real^N) x IN interval(a,b)} =
    INTERS (IMAGE (\i. {x | x IN measure_carrier m /\ a$i < f x$i} INTER
                       {x | x IN measure_carrier m /\ f x$i < b$i})
                  (1..dimindex(:N)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; INTERS_IMAGE; IN_INTERVAL; IN_ELIM_THM;
                IN_INTER; IN_NUMSEG] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN measure_carrier m` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NOT_FORALL_THM] THEN EXISTS_TAC `1` THEN
    REWRITE_TAC[LE_REFL; DIMINDEX_GE_1];
    MATCH_MP_TAC MEASURE_SETS_INTERS THEN
    SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_IMAGE; FINITE_NUMSEG;
             IMAGE_EQ_EMPTY; NUMSEG_EMPTY; NOT_LT; DIMINDEX_GE_1;
             SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SETS_INTER THEN
    ASM_SIMP_TAC[]]);;

let MEASURE_MEASURABLE_REAL = prove
 (`!m (f:A->real).
        measure_measurable m (lift o f) <=>
        !t. {x | x IN measure_carrier m /\ t < f x} IN measure_sets m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
  REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 1 <=> i = 1`] THEN
  REWRITE_TAC[MESON[]
   `(!i:num t:real. i = 1 ==> P i t) <=> (!t. P 1 t)`] THEN
  REWRITE_TAC[o_THM; GSYM drop; LIFT_DROP]);;

let MEASURE_MEASURABLE_COMPOSE_CONTINUOUS = prove
 (`!m (f:A->real^M) (h:real^M->real^N).
        measure_measurable m f /\ (!y. h continuous at y)
        ==> measure_measurable m (h o f)`,
  REWRITE_TAC[measure_measurable; o_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `{y:real^M | (h:real^M->real^N) y IN u}`) THEN
  ASM_SIMP_TAC[CONTINUOUS_OPEN_PREIMAGE_UNIV; IN_ELIM_THM]);;

let MEASURE_MEASURABLE_PASTECART = prove
 (`!m (f:A->real^M) (g:A->real^N).
        measure_measurable m f /\ measure_measurable m g
        ==> measure_measurable m (\x. pastecart (f x) (g x))`,
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_FINITE_SUM] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM] THEN
  ASM_CASES_TAC `i <= dimindex(:M)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let MEASURE_MEASURABLE_CONST = prove
 (`!m (c:real^N). measure_measurable m (\x:A. c)`,
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `t < (c:real^N)$i` THEN
  ASM_REWRITE_TAC[SET_RULE `{x:A | x IN s} = s`; EMPTY_GSPEC;
                  MEASURE_SETS_CARRIER; MEASURE_SETS_EMPTY]);;

let MEASURE_MEASURABLE_ADD = prove
 (`!m (f:A->real^N) g.
        measure_measurable m f /\ measure_measurable m g
        ==> measure_measurable m (\x. f x + g x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x. pastecart ((f:A->real^N) x) ((g:A->real^N) x)`;
                 `\z:real^(N,N)finite_sum. fstcart z + sndcart z`]
         MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_PASTECART; o_DEF; FSTCART_PASTECART;
               SNDCART_PASTECART] THEN
  DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ADD THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART; ETA_AX]);;

let MEASURE_MEASURABLE_CMUL = prove
 (`!m (f:A->real^N) c.
        measure_measurable m f ==> measure_measurable m (\x. c % f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`;
                 `\y:real^N. c % y`]
         MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ASM_SIMP_TAC[o_DEF; LINEAR_CONTINUOUS_AT; LINEAR_SCALING]);;

let MEASURE_MEASURABLE_NEG = prove
 (`!m (f:A->real^N).
        measure_measurable m f ==> measure_measurable m (\x. --(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`; `--(&1):real`]
         MEASURE_MEASURABLE_CMUL) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LNEG; VECTOR_MUL_LID]);;

let MEASURE_MEASURABLE_SUB = prove
 (`!m (f:A->real^N) g.
        measure_measurable m f /\ measure_measurable m g
        ==> measure_measurable m (\x. f x - g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VECTOR_SUB] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_ADD THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_NEG]);;

let MEASURE_MEASURABLE_VSUM = prove
 (`!m (f:I->A->real^N) k.
        FINITE k /\ (!i. i IN k ==> measure_measurable m (f i))
        ==> measure_measurable m (\x. vsum k (\i. f i x))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; MEASURE_MEASURABLE_CONST; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `(f:I->A->real^N) x`;
                 `\y:A. vsum k (\i. (f:I->A->real^N) i y)`]
         MEASURE_MEASURABLE_ADD) THEN
  ASM_SIMP_TAC[ETA_AX]);;

let MEASURE_MEASURABLE_BOREL_CASES = prove
 (`!(top:B topology) (m:B measure_space) w (h:B->real).
        measure_carrier m = topspace top /\
        (!s. borel_in top s ==> s IN measure_sets m) /\
        borel_in top w /\
        (!t. borel_in top {z | z IN topspace top /\ t < h z})
        ==> measure_measurable m (lift o (\z. if z IN w then h z else &0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
  X_GEN_TAC `t:real` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN topspace top /\ t < (if x IN w then (h:B->real) x else &0)} =
    (w INTER {x | x IN topspace top /\ t < h x}) UNION
    (if t < &0 then topspace top DIFF w else {})`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTER; IN_UNION] THEN
    ASM_CASES_TAC `(x:B) IN w` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; IN_DIFF];
    MATCH_MP_TAC BOREL_IN_UNION THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_IN_INTER THEN ASM_REWRITE_TAC[];
      COND_CASES_TAC THEN REWRITE_TAC[BOREL_IN_EMPTY] THEN
      MATCH_MP_TAC BOREL_IN_DIFF THEN ASM_REWRITE_TAC[BOREL_IN_TOPSPACE]]]);;

(* ------------------------------------------------------------------------- *)
(* Real-valued functions (lift o f).                                         *)
(* ------------------------------------------------------------------------- *)

let MEASURE_MEASURABLE_REAL_ADD = prove
 (`!m (f:A->real) g.
        measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
        ==> measure_measurable m (lift o (\x. f x + g x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `lift o (\x. (f:A->real) x + g x) = (\x. (lift o f) x + (lift o g) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_ADD];
    MATCH_MP_TAC MEASURE_MEASURABLE_ADD THEN ASM_REWRITE_TAC[ETA_AX]]);;

let MEASURE_MEASURABLE_REAL_CMUL = prove
 (`!m (f:A->real) c.
        measure_measurable m (lift o f)
        ==> measure_measurable m (lift o (\x. c * f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lift o (\x. c * (f:A->real) x) = (\x. c % (lift o f) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL];
    MATCH_MP_TAC MEASURE_MEASURABLE_CMUL THEN ASM_REWRITE_TAC[ETA_AX]]);;

let MEASURE_MEASURABLE_REAL_NEG = prove
 (`!m (f:A->real).
        measure_measurable m (lift o f)
        ==> measure_measurable m (lift o (\x. --(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`; `--(&1):real`]
         MEASURE_MEASURABLE_REAL_CMUL) THEN
  ASM_REWRITE_TAC[REAL_MUL_LNEG; REAL_MUL_LID]);;

let MEASURE_MEASURABLE_REAL_SUB = prove
 (`!m (f:A->real) g.
        measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
        ==> measure_measurable m (lift o (\x. f x - g x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_sub] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ADD THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_NEG]);;

let MEASURE_MEASURABLE_REAL_CONST = prove
 (`!m c. measure_measurable m (lift o (\x:A. c))`,
  REWRITE_TAC[o_DEF; MEASURE_MEASURABLE_CONST]);;

let MEASURE_MEASURABLE_REAL_MAX = prove
 (`!m (f:A->real) g.
        measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
        ==> measure_measurable m (lift o (\x. max (f x) (g x)))`,
  REWRITE_TAC[MEASURE_MEASURABLE_REAL; REAL_LT_MAX] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SET_RULE
   `{x:A | x IN s /\ (P x \/ Q x)} =
    {x | x IN s /\ P x} UNION {x | x IN s /\ Q x}`] THEN
  ASM_SIMP_TAC[MEASURE_SETS_UNION]);;

let MEASURE_MEASURABLE_REAL_MIN = prove
 (`!m (f:A->real) g.
        measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
        ==> measure_measurable m (lift o (\x. min (f x) (g x)))`,
  REWRITE_TAC[MEASURE_MEASURABLE_REAL; REAL_LT_MIN] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SET_RULE
   `{x:A | x IN s /\ P x /\ Q x} =
    {x | x IN s /\ P x} INTER {x | x IN s /\ Q x}`] THEN
  ASM_SIMP_TAC[MEASURE_SETS_INTER]);;

let MEASURE_MEASURABLE_REAL_ABS = prove
 (`!m (f:A->real).
        measure_measurable m (lift o f)
        ==> measure_measurable m (lift o (\x. abs(f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. abs((f:A->real) x)) = (\x. max (f x) (--(f x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC MEASURE_MEASURABLE_REAL_MAX THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_NEG]]);;

let MEASURE_MEASURABLE_REAL_INDICATOR = prove
 (`!m (e:A->bool) c.
        e IN measure_sets m
        ==> measure_measurable m (lift o (\x. if x IN e then c else &0))`,
  REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`]
    MEASURE_SETS_SUBSET_CARRIER) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY ASM_CASES_TAC [`t < c:real`; `t < &0:real`] THENL
   [SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ t < (if (x:A) IN e then c else &0:real)} =
      measure_carrier m` SUBST1_TAC THENL
     [ALL_TAC; REWRITE_TAC[MEASURE_SETS_CARRIER]];
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ t < (if (x:A) IN e then c else &0:real)} =
      e` SUBST1_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ t < (if (x:A) IN e then c else &0:real)} =
      measure_carrier m DIFF e` SUBST1_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_SETS_CARRIER]];
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ t < (if (x:A) IN e then c else &0:real)} =
      {}` SUBST1_TAC THENL
     [ALL_TAC; REWRITE_TAC[MEASURE_SETS_EMPTY]]] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; NOT_IN_EMPTY] THEN
  X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM SET_TAC[]);;

let MEASURE_MEASURABLE_REAL_INCREASING_LIMIT = prove
 (`!m (f:num->A->real) g.
        (!n. measure_measurable m (lift o f n)) /\
        (!n x. x IN measure_carrier m ==> f n x <= f (SUC n) x) /\
        (!x. x IN measure_carrier m ==> ((\n. f n x) ---> g x) sequentially)
        ==> measure_measurable m (lift o g)`,
  REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ t < (g:A->real) x} =
    UNIONS {{x | x IN measure_carrier m /\ t < (f:num->A->real) n x} |
            n IN (:num)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN measure_carrier m` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
      DISCH_THEN(MP_TAC o SPEC `(g:A->real) x - t`) THEN
      ASM_REWRITE_TAC[REAL_SUB_LT] THEN
      DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
      REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN EXISTS_TAC `N:num` THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
      MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `(f:num->A->real) n x` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
      EXISTS_TAC `\k. (f:num->A->real) k x` THEN
      ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
      EXISTS_TAC `n:num` THEN
      MP_TAC(ISPEC `\i j. (f:num->A->real) i x <= f j x`
        TRANSITIVE_STEPWISE_LE) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_REFL] THEN MESON_TAC[REAL_LE_TRANS];
        MESON_TAC[]]];
    MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pushforward measure: components, measurability and integrals against  *)
(* it.                                                                       *)
(* ------------------------------------------------------------------------- *)

let PUSHFORWARD_MEASURE = prove
 (`!(f:A->B) u (m:A measure_space).
        (!x. x IN measure_carrier m ==> f x IN u)
        ==> measure_carrier(pushforward_measure f u m) = u /\
            measure_sets(pushforward_measure f u m) =
            {t | t SUBSET u /\
                 {x | x IN measure_carrier m /\ f x IN t} IN
                 measure_sets m} /\
            measure_finite(pushforward_measure f u m) =
            {t | t SUBSET u /\
                 {x | x IN measure_carrier m /\ f x IN t} IN
                 measure_finite m} /\
            measure_value(pushforward_measure f u m) =
            (\t. if t SUBSET u
                 then measure_value m {x | x IN measure_carrier m /\ f x IN t}
                 else &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `UNIONS {t | t SUBSET u /\
                {x | x IN measure_carrier m /\ (f:A->B) x IN t} IN
                measure_sets m} = u`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[UNIONS_SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MESON_TAC[];
      MATCH_MP_TAC(SET_RULE `(u:B->bool) IN s ==> u SUBSET UNIONS s`) THEN
      REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN
      SUBGOAL_THEN `{x | x IN measure_carrier m /\ (f:A->B) x IN u} =
                    measure_carrier m`
       (fun th -> REWRITE_TAC[th; MEASURE_SETS_CARRIER]) THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) /\ b ==> a /\ b`) THEN CONJ_TAC THENL
   [DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [measure_carrier] THEN
                         REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[pushforward_measure] THEN
  MATCH_MP_TAC MEASURE_SPACE_COMPONENTS THEN
  REWRITE_TAC[sigma_algebra] THEN FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN
    SUBGOAL_THEN `{x | x IN measure_carrier m /\ (f:A->B) x IN u} =
                  measure_carrier m`
     (fun th -> REWRITE_TAC[th; MEASURE_SETS_CARRIER]) THEN
    ASM SET_TAC[];
    X_GEN_TAC `a:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[SUBSET_DIFF] THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ (f:A->B) x IN u DIFF a} =
      measure_carrier m DIFF {x | x IN measure_carrier m /\ f x IN a}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[MEASURE_SETS_COMPL]];
    X_GEN_TAC `c:(B->bool)->bool` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_UNIONS] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ (f:A->B) x IN UNIONS c} =
      UNIONS (IMAGE (\t. {x | x IN measure_carrier m /\ f x IN t}) c)`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIONS_IMAGE] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIONS] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
    ASM_SIMP_TAC[COUNTABLE_IMAGE; SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[MEASURE_FINITE_IMP_SETS];
    REWRITE_TAC[IN_ELIM_THM; EMPTY_SUBSET; NOT_IN_EMPTY; EMPTY_GSPEC] THEN
    REWRITE_TAC[MEASURE_FINITE_EMPTY];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[MEASURE_VALUE_POS; REAL_LE_REFL];
    REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE];
    X_GEN_TAC `a:num->B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; FORALL_AND_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `UNIONS {(a:num->B->bool) n | n IN (:num)} SUBSET u`
    ASSUME_TAC THENL
     [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ (f:A->B) x IN UNIONS {a n | n IN (:num)}} =
      UNIONS {{x | x IN measure_carrier m /\ f x IN a n} | n IN (:num)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIONS_GSPEC] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV; IN_UNIONS] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\n:num. {x | x IN measure_carrier m /\ (f:A->B) x IN a n}`]
     MEASURE_VALUE_COUNTABLE_UNIONS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`s:B->bool`; `t:B->bool`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(t:B->bool) SUBSET u` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_NULL_COMPLETE THEN
    EXISTS_TAC `{x | x IN measure_carrier m /\ (f:A->B) x IN t}` THEN
    ASM_REWRITE_TAC[measure_null] THEN
    UNDISCH_TAC `(s:B->bool) SUBSET t` THEN SET_TAC[]]);;

let PUSHFORWARD_MEASURE_PREIMAGE = prove
 (`!(f:A->B) u (m:A measure_space) (q:B->bool).
        (!x. x IN measure_carrier m ==> f x IN u)
        ==> {x | x IN measure_carrier m /\ f x IN {y | y IN u /\ q y}} =
            {x | x IN measure_carrier m /\ q(f x)}`,
  SET_TAC[]);;

let MEASURE_MEASURABLE_PUSHFORWARD = prove
 (`!(f:A->B) u (m:A measure_space) (h:B->real^N).
        (!x. x IN measure_carrier m ==> f x IN u)
        ==> (measure_measurable (pushforward_measure f u m) h <=>
             measure_measurable m (h o f))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PUSHFORWARD_MEASURE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PUSHFORWARD_MEASURE_PREIMAGE) THEN
  ASM_REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; IN_ELIM_THM;
                  SUBSET_RESTRICT; o_THM]);;

let MEASURE_REAL_INTEGRAL_PUSHFORWARD = prove
 (`!(f:A->B) u (m:A measure_space) (h:B->real).
        (!x. x IN measure_carrier m ==> f x IN u)
        ==> (measure_real_integrable (pushforward_measure f u m) h <=>
             measure_real_integrable m (h o f)) /\
            measure_real_integral (pushforward_measure f u m) h =
            measure_real_integral m (h o f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PUSHFORWARD_MEASURE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PUSHFORWARD_MEASURE_PREIMAGE) THEN
  REWRITE_TAC[measure_real_integrable; measure_real_integral;
              MEASURE_MEASURABLE_REAL] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT; o_THM]);;

let MEASURE_INTEGRAL_PUSHFORWARD = prove
 (`!(f:A->B) u (m:A measure_space) (h:B->real^N).
        (!x. x IN measure_carrier m ==> f x IN u)
        ==> (measure_integrable (pushforward_measure f u m) h <=>
             measure_integrable m (h o f)) /\
            measure_integral (pushforward_measure f u m) h =
            measure_integral m (h o f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[measure_integrable; measure_integral; o_DEF]);;

let CARA_PUSHFORWARD_BIJ = prove
 (`!u v p q (f:A->B) g.
        (!z. z IN p ==> &0 <= SND z) /\
        (!z. z IN q ==> &0 <= SND z) /\
        (!z. z IN q ==> ({x | x IN u /\ f x IN FST z},SND z) IN p) /\
        (!z. z IN p ==> ({y | y IN v /\ g y IN FST z},SND z) IN q) /\
        (!x. x IN u ==> f x IN v /\ g(f x) = x) /\
        (!y. y IN v ==> g y IN u /\ f(g y) = y)
        ==> pushforward_measure f v (caratheodory_measure u p) =
            caratheodory_measure v q`,
  REPEAT GEN_TAC THEN INTRO_TAC "posp posq pf pg fu gv" THEN
  SUBGOAL_THEN `measure_carrier(caratheodory_measure u p) = (u:A->bool)`
  (LABEL_TAC "car") THENL
   [REWRITE_TAC[measure_carrier] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[CARATHEODORY_MEASURE; UNIONS_SUBSET; IN_ELIM_THM] THEN
    MATCH_MP_TAC(SET_RULE `(s:A->bool) IN f ==> s SUBSET UNIONS f`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC CARA_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN measure_sets(caratheodory_measure v q) ==> (t:B->bool) SUBSET v`
  (LABEL_TAC "su") THENL
   [ASM_SIMP_TAC[CARATHEODORY_MEASURE; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET v
        ==> ({x | x IN u /\ (f:A->B) x IN t} IN
             measure_sets(caratheodory_measure u p) <=>
             t IN measure_sets(caratheodory_measure v q))`
  (LABEL_TAC "seq") THENL
   [X_GEN_TAC `t:B->bool` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `t = {y | y IN v /\ (g:B->A) y IN {x | x IN u /\ (f:A->B) x IN t}}`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `y:B` THEN ASM_CASES_TAC `(y:B) IN v` THEN
        ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `(t:B->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CARA_PREIMAGE_SETS_BIJ THEN
        MAP_EVERY EXISTS_TAC
         [`u:A->bool`; `p:(A->bool)#real->bool`; `f:A->B`] THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC CARA_PREIMAGE_SETS_BIJ THEN
      MAP_EVERY EXISTS_TAC
       [`v:B->bool`; `q:(B->bool)#real->bool`; `g:B->A`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET v
        ==> covering_sums p {x | x IN u /\ (f:A->B) x IN t} =
            covering_sums q t`
  (LABEL_TAC "ceq") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COVERING_SUMS_PREIMAGE_BIJ THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `g:B->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->B`; `v:B->bool`;
                 `caratheodory_measure u (p:(A->bool)#real->bool)`]
    PUSHFORWARD_MEASURE) THEN
  USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC MEASURE_SPACE_EQ THEN REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`u:A->bool`; `p:(A->bool)#real->bool`]
    CARATHEODORY_MEASURE) THEN
  MP_TAC(ISPECL [`v:B->bool`; `q:(B->bool)#real->bool`]
    CARATHEODORY_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "finq") (LABEL_TAC "valq"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "finp") (LABEL_TAC "valp"))) THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `t:B->bool` THEN ASM_CASES_TAC `(t:B->bool) SUBSET v` THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "su" (MP_TAC o SPEC `t:B->bool`) THEN ASM_REWRITE_TAC[];
    USE_THEN "finp" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "finq" (fun th -> REWRITE_TAC[th]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `t:B->bool` THEN ASM_CASES_TAC `(t:B->bool) SUBSET v` THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "su" (MP_TAC o SPEC `t:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC TAUT;
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:B->bool` THEN
    ASM_CASES_TAC `(t:B->bool) SUBSET v` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `{x | x IN u /\ (f:A->B) x IN t} IN
        measure_finite(caratheodory_measure u p) <=>
        t IN measure_finite(caratheodory_measure v q)`
      ASSUME_TAC THENL
       [USE_THEN "finp" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "finq" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC `(t:B->bool) IN measure_finite(caratheodory_measure v q)`
      THENL
       [REMOVE_THEN "valp"
          (MP_TAC o SPEC `{x | x IN u /\ (f:A->B) x IN t}`) THEN
        REMOVE_THEN "valq" (MP_TAC o SPEC `t:B->bool`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MEASURE_VALUE_NOT_FINITE THEN
      DISCH_THEN(MP_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
      REMOVE_THEN "su" (MP_TAC o SPEC `t:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC TAUT]]);;

(* ------------------------------------------------------------------------- *)
(* Components of the counting, restricted, scaled and Lebesgue measure       *)
(* spaces.                                                                   *)
(* ------------------------------------------------------------------------- *)

let DISJOINT_SEQ_FINITE_UNIONS_EMPTY = prove
 (`!a:num->A->bool.
        (!i j. ~(i = j) ==> DISJOINT (a i) (a j)) /\
        FINITE (UNIONS {a n | n IN (:num)})
        ==> ?N. !n. N <= n ==> a n = {}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {n | ~((a:num->A->bool) n = {})}` MP_TAC THENL
   [MP_TAC(ISPECL [`a:num->A->bool`; `{n | ~((a:num->A->bool) n = {})}`]
      FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
      ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{(a:num->A->bool) n | n IN (:num)}` THEN
      CONJ_TAC THENL [ASM_MESON_TAC[FINITE_UNIONS]; SET_TAC[]]];
    REWRITE_TAC[num_FINITE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
    ASM_MESON_TAC[ARITH_RULE `!N n. ~(N + 1 <= n /\ n <= N)`]]);;

let CARD_SUMMABLE_SEQ_EMPTY = prove
 (`!a:num->A->bool.
        (!n. FINITE (a n)) /\ real_summable (from 0) (\n. &(CARD (a n)))
        ==> ?N. !n. N <= n ==> a n = {}`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_SUMMABLE_IMP_TOZERO) THEN
  REWRITE_TAC[IN_FROM; LE_0; REALLIM_SEQUENTIALLY; REAL_SUB_RZERO;
              REAL_ABS_NUM] THEN
  DISCH_THEN(MP_TAC o SPEC `&1:real`) THEN
  REWRITE_TAC[REAL_LT_01; REAL_OF_NUM_LT] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[GSYM CARD_EQ_0] THEN ARITH_TAC);;

let CARD_DISJOINT_UNIONS_IMAGE = prove
 (`!(a:I->A->bool) k.
        FINITE k /\ (!i. i IN k ==> FINITE (a i)) /\
        (!i j. i IN k /\ j IN k /\ ~(i = j) ==> DISJOINT (a i) (a j))
        ==> FINITE (UNIONS (IMAGE a k)) /\
            &(CARD (UNIONS (IMAGE a k))) = sum k (\i. &(CARD (a i)))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!k. FINITE k
        ==> (!i. i IN k ==> FINITE ((a:I->A->bool) i)) /\
            (!i j. i IN k /\ j IN k /\ ~(i = j) ==> DISJOINT (a i) (a j))
            ==> FINITE (UNIONS (IMAGE a k)) /\
                &(CARD (UNIONS (IMAGE a k))) = sum k (\i. &(CARD (a i)))`
   (fun th -> SMT_TAC[th]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; SUM_CLAUSES; FINITE_EMPTY;
              CARD_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `k:I->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES; UNIONS_INSERT] THEN
  SUBGOAL_THEN `(a:I->A->bool) i INTER UNIONS (IMAGE a k) = {}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SET_RULE
     `(s:A->bool) INTER UNIONS (IMAGE (a:I->A->bool) k) = {} <=>
      !j. j IN k ==> DISJOINT s (a j)`] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE((a:I->A->bool) i)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_UNION; CARD_UNION; GSYM REAL_OF_NUM_ADD]);;

let CARD_DISJOINT_SEQ_SUMS = prove
 (`!(a:num->A->bool) N.
        (!i j. ~(i = j) ==> DISJOINT (a i) (a j)) /\
        (!n. FINITE (a n)) /\ (!n. N <= n ==> a n = {})
        ==> FINITE (UNIONS {a n | n IN (:num)}) /\
            ((\n. &(CARD (a n))) real_sums
             &(CARD (UNIONS {a n | n IN (:num)}))) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `UNIONS {(a:num->A->bool) n | n IN (:num)} =
    UNIONS (IMAGE a {n | n < N})`
  SUBST1_TAC THENL
   [REWRITE_TAC[UNIONS_GSPEC; UNIONS_IMAGE] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN
    ASM_MESON_TAC[NOT_IN_EMPTY; NOT_LE; NOT_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:num->A->bool`; `{n:num | n < N}`]
    CARD_DISJOINT_UNIONS_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. &(CARD((a:num->A->bool) n)):real`; `{n:num | n < N}`;
                 `from 0`] REAL_SERIES_FINITE_SUPPORT) THEN
  REWRITE_TAC[FROM_0; INTER_UNIV; FINITE_NUMSEG_LT; IN_ELIM_THM; NOT_LT] THEN
  ASM_SIMP_TAC[CARD_CLAUSES]);;

let COUNTING_MEASURE = prove
 (`!u:A->bool.
        measure_carrier(counting_measure u) = u /\
        measure_sets(counting_measure u) = {s | s SUBSET u} /\
        measure_finite(counting_measure u) = {s | s SUBSET u /\ FINITE s} /\
        measure_value(counting_measure u) =
        (\s. if s SUBSET u /\ FINITE s then &(CARD s) else &0)`,
  GEN_TAC THEN
  SUBGOAL_THEN `UNIONS {s:A->bool | s SUBSET u} = u` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM] THEN
    MESON_TAC[SUBSET_REFL; SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) /\ b ==> a /\ b`) THEN CONJ_TAC THENL
   [DISCH_THEN(fun th -> REWRITE_TAC[measure_carrier; th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[counting_measure] THEN
  MATCH_MP_TAC MEASURE_SPACE_COMPONENTS THEN
  REWRITE_TAC[sigma_algebra] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL];
    REWRITE_TAC[IN_ELIM_THM; SUBSET_DIFF];
    REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_UNIONS] THEN MESON_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM; EMPTY_SUBSET; FINITE_EMPTY];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_POS; REAL_LE_REFL];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    X_GEN_TAC `a:num->A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; FORALL_AND_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `UNIONS {(a:num->A->bool) n | n IN (:num)} SUBSET u`
    ASSUME_TAC THENL
     [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `FINITE (UNIONS {(a:num->A->bool) n | n IN (:num)})` THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPEC `a:num->A->bool` DISJOINT_SEQ_FINITE_UNIONS_EMPTY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
      SUBGOAL_THEN `!n. FINITE((a:num->A->bool) n)` ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `UNIONS {(a:num->A->bool) n | n IN (:num)}` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`a:num->A->bool`; `N:num`] CARD_DISJOINT_SEQ_SUMS) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[REAL_SUMS_SUMMABLE];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPEC `a:num->A->bool` CARD_SUMMABLE_SEQ_EMPTY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
      MP_TAC(ISPECL [`a:num->A->bool`; `N:num`] CARD_DISJOINT_SEQ_SUMS) THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[SUBSET_TRANS]]);;

let RESTRICT_MEASURE = prove
 (`!(m:A measure_space) s.
        s IN measure_sets m
        ==> measure_carrier(restrict_measure m s) = s /\
            measure_sets(restrict_measure m s) =
            {t | t IN measure_sets m /\ t SUBSET s} /\
            measure_finite(restrict_measure m s) =
            {t | t IN measure_finite m /\ t SUBSET s} /\
            measure_value(restrict_measure m s) =
            (\t. if t SUBSET s then measure_value m t else &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `UNIONS {t | t IN measure_sets m /\ t SUBSET (s:A->bool)} = s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[UNIONS_SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MESON_TAC[];
      MATCH_MP_TAC(SET_RULE `(u:A->bool) IN s ==> u SUBSET UNIONS s`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) /\ b ==> a /\ b`) THEN CONJ_TAC THENL
   [DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [measure_carrier] THEN
                         REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[restrict_measure] THEN
  MATCH_MP_TAC MEASURE_SPACE_COMPONENTS THEN
  REWRITE_TAC[sigma_algebra] THEN FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL];
    X_GEN_TAC `t:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_SETS_DIFF; SUBSET_DIFF];
    X_GEN_TAC `c:(A->bool)->bool` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_SETS_UNIONS THEN ASM_SIMP_TAC[SUBSET];
      REWRITE_TAC[IN_UNIONS] THEN ASM_MESON_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[MEASURE_FINITE_IMP_SETS];
    REWRITE_TAC[IN_ELIM_THM; MEASURE_FINITE_EMPTY; EMPTY_SUBSET];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[MEASURE_VALUE_POS; REAL_LE_REFL];
    REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE];
    X_GEN_TAC `a:num->A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; FORALL_AND_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `UNIONS {(a:num->A->bool) n | n IN (:num)} SUBSET s`
    ASSUME_TAC THENL
     [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_VALUE_COUNTABLE_UNIONS THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`r:A->bool`; `t:A->bool`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(t:A->bool) SUBSET s` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_COMPLETE THEN EXISTS_TAC `t:A->bool` THEN
      ASM_REWRITE_TAC[measure_null];
      ASM_MESON_TAC[SUBSET_TRANS]]]);;

let MEASURE_SCALE_COMPONENTS = prove
 (`!c (m:A measure_space).
        &0 < c
        ==> measure_carrier(measure_scale c m) = measure_carrier m /\
            measure_sets(measure_scale c m) = measure_sets m /\
            measure_finite(measure_scale c m) = measure_finite m /\
            measure_value(measure_scale c m) = (\s. c * measure_value m s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(b ==> a) /\ b ==> a /\ b`) THEN CONJ_TAC THENL
   [DISCH_THEN(fun th -> REWRITE_TAC[measure_carrier; th]); ALL_TAC] THEN
  REWRITE_TAC[measure_scale] THEN MATCH_MP_TAC MEASURE_SPACE_COMPONENTS THEN
  REWRITE_TAC[MEASURE_SETS_SIGMA_ALGEBRA; MEASURE_FINITE_SUBSET_SETS;
              MEASURE_FINITE_EMPTY] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; MEASURE_VALUE_POS;
               MEASURE_VALUE_NOT_FINITE; REAL_MUL_RZERO] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:num->A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_VALUE_COUNTABLE_UNIONS) THEN
    SUBGOAL_THEN
     `!x:num->real. real_summable (from 0) (\n. c * x n) <=>
                    real_summable (from 0) x`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
                    MATCH_MP REAL_SUMMABLE_LMUL) THEN
        ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
                     REAL_MUL_LID; ETA_AX];
        ASM_SIMP_TAC[REAL_SUMMABLE_LMUL]];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT
     `(r ==> s) ==> (p <=> q) /\ (p ==> r) ==> (p <=> q) /\ (p ==> s)`) THEN
    DISCH_THEN(MP_TAC o SPEC `c:real` o MATCH_MP REAL_SERIES_LMUL) THEN
    REWRITE_TAC[];
    REWRITE_TAC[REAL_ENTIRE] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    MESON_TAC[MEASURE_NULL_COMPLETE; measure_null]]);;

let LEBESGUE_MEASURE_COMPONENTS = prove
 (`measure_carrier(lebesgue_measure:(real^N)measure_space) = (:real^N) /\
   measure_sets(lebesgue_measure:(real^N)measure_space) =
   {s | lebesgue_measurable s} /\
   measure_finite(lebesgue_measure:(real^N)measure_space) =
   {s | measurable s} /\
   measure_value(lebesgue_measure:(real^N)measure_space) =
   (\s. if measurable s then measure s else &0)`,
  SUBGOAL_THEN `UNIONS {s:real^N->bool | lebesgue_measurable s} = (:real^N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN
    MESON_TAC[LEBESGUE_MEASURABLE_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) /\ b ==> a /\ b`) THEN CONJ_TAC THENL
   [DISCH_THEN(fun th -> REWRITE_TAC[measure_carrier; th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[lebesgue_measure] THEN
  MATCH_MP_TAC MEASURE_SPACE_COMPONENTS THEN
  REWRITE_TAC[sigma_algebra] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; LEBESGUE_MEASURABLE_UNIV];
    REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[LEBESGUE_MEASURABLE_DIFF; LEBESGUE_MEASURABLE_UNIV];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_COUNTABLE_UNIONS THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[MEASURABLE_IMP_LEBESGUE_MEASURABLE];
    REWRITE_TAC[IN_ELIM_THM; MEASURABLE_EMPTY];
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[MEASURE_POS_LE];
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    X_GEN_TAC `a:num->real^N->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!m n. ~(m = n) ==> negligible((a:num->real^N->bool) m INTER a n)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[DISJOINT; NEGLIGIBLE_EMPTY]; ALL_TAC] THEN
    ASM_CASES_TAC
     `measurable(UNIONS {(a:num->real^N->bool) n | n IN (:num)})` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `!n. measurable((a:num->real^N->bool) n)` ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC MEASURABLE_LEBESGUE_MEASURABLE_SUBSET THEN
        EXISTS_TAC `UNIONS {(a:num->real^N->bool) n | n IN (:num)}` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `((\n. measure((a:num->real^N->bool) n)) real_sums
         measure(UNIONS {a n | n IN (:num)})) (from 0)`
       (fun th -> MESON_TAC[th; REAL_SUMS_SUMMABLE]) THEN
      REWRITE_TAC[REAL_SUMS; o_DEF] THEN
      MP_TAC(ISPECL
       [`a:num->real^N->bool`;
        `measure(UNIONS {(a:num->real^N->bool) n | n IN (:num)})`]
       HAS_MEASURE_COUNTABLE_NEGLIGIBLE_UNIONS) THEN
      ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`a:num->real^N->bool`; `0..n`]
        MEASURE_NEGLIGIBLE_UNIONS_IMAGE) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC MEASURE_SUBSET THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURABLE_UNIONS THEN
        ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE];
        SET_TAC[]];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[FROM_0]) THEN
      UNDISCH_TAC
       `~measurable(UNIONS {(a:num->real^N->bool) n | n IN (:num)})` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC MEASURABLE_COUNTABLE_UNIONS THEN
      EXISTS_TAC
       `real_infsum (:num) (\n. measure((a:num->real^N->bool) n))` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`\n. measure((a:num->real^N->bool) n)`; `(:num)`;
                     `n:num`] REAL_PARTIAL_SUMS_LE_INFSUM) THEN
      ASM_SIMP_TAC[MEASURE_POS_LE; INTER_UNIV; IN_UNIV]];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:real^N->bool`; `t:real^N->bool`] THEN
    ASM_CASES_TAC `measurable(t:real^N->bool)` THEN
    ASM_SIMP_TAC[MEASURABLE_MEASURE_EQ_0] THEN
    MESON_TAC[NEGLIGIBLE_SUBSET; NEGLIGIBLE_IMP_LEBESGUE_MEASURABLE]]);;

