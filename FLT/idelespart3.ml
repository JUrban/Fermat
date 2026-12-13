(* ========================================================================= *)
(* Integrals against the S-part measure of products of functions of the      *)
(* valuations at finitely many primes: translation by uniformizer ideles.    *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 25 theorems of this file are kept.  *)

type_invention_error := false;;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/metric.ml";;
needs "Library/ring_groups.ml";;
needs "Library/grouptheory.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "Algebra/completion.ml";;
needs "ANT/integral.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Library/floor.ml";;
needs "Library/galois.ml";;
needs "Library/symmetric_group.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/sunits.ml";;
needs "Algebra/algebras.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/unit_theorem.ml";;
needs "Algebra/integral.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "Library/pocklington.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Multivariate/measure.ml";;
needs "ANT/places.ml";;
needs "Library/rational_field.ml";;
needs "Library/modules.ml";;
needs "Library/sl2z.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/unit_ideles.ml";;
needs "FLT/cft_descent.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/haaropensub.ml";;
needs "FLT/idelemaxcompact.ml";;
needs "FLT/idelespart.ml";;
needs "FLT/idelespart2.ml";;
type_invention_error := true;;

let idelespart3_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General: the uniformizer idele at a nonzero prime P is a unit with        *)
(* infinite part 1 and valuation 1 at P, 0 at the other nonzero primes       *)
(* (its uniformizer-existence step is as in the proof of                     *)
(* IDELE_NORM_UNIFORMIZER_IDELE, FLT/heckechar.ml; same statement as         *)
(* NF_UNIFORMIZER, Elliptic/nfreduce.ml, outside the closure).               *)
(* ------------------------------------------------------------------------- *)

let UNIFORMIZER_IDELE_VALUATION = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_unit (adele_ring k) (uniformizer_idele k P) /\
            FST(uniformizer_idele k P) = ring_1(infinite_adele_ring k) /\
            !Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                ==> finite_adele_valuation (ring_of_integers k) Q
                      (SND(uniformizer_idele k P)) =
                    if Q = P then &1 else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[uniformizer_idele] THEN
  SUBGOAL_THEN
   `?w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
          dedekind_valuation (ring_of_integers k,k) I P w = &1`
  MP_TAC THENL
   [SUBGOAL_THEN `ring_ideal (ring_of_integers k) (P:A->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(t = ring_0(ring_of_integers(k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((t:A) IN ideal_pow (ring_of_integers k) P 2)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `t:A`] DEDEKIND_VALUATION_IMAGE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC IDEAL_VALUATION_UNIQUE THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
      REWRITE_TAC[ARITH_RULE `SUC 1 = 2`] THEN
      DISCH_THEN(MP_TAC o SPEC `t:A` o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_SING; SING_SUBSET]];
    DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
  ABBREV_TAC
   `w = @w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
              dedekind_valuation (ring_of_integers k,k) I P w = &1` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `adele_map k (w:A)`; `{P:A->bool}`]
      UNIT_IDELE_SPLIT_AT_PLACES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
      ASM_SMT_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[adele_map; IN_SING; SND] THEN
      MATCH_MP_TAC EQ_IMP THEN REPEAT AP_TERM_TAC THEN ABS_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[SND] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      TRANS_TAC EQ_TRANS
       `finite_adele_valuation (ring_of_integers k) P
          (finite_adele_map (ring_of_integers k,k) I (w:A))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
        ASM_SIMP_TAC[FINITE_ADELE_VALUATION_MAP]];
      TRANS_TAC EQ_TRANS
       `finite_adele_valuation (ring_of_integers k) Q
          (ring_1(finite_adele_ring(ring_of_integers(k:A ring))))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
        REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        MATCH_MP_TAC FINITE_ADELE_VALUATION_1 THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS]]]]);;

(* ------------------------------------------------------------------------- *)
(* General: the uniformizer idele is a unit with infinite part 1.            *)
(* ------------------------------------------------------------------------- *)

let UNIFORMIZER_IDELE_UNIT = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_unit (adele_ring k) (uniformizer_idele k P) /\
            FST(uniformizer_idele k P) = ring_1(infinite_adele_ring k)`,
  MESON_TAC[UNIFORMIZER_IDELE_VALUATION]);;

(* ------------------------------------------------------------------------- *)
(* General: multiplying an adele by a uniformizer idele keeps its            *)
(* infinite part.                                                            *)
(* ------------------------------------------------------------------------- *)

let UNIFORMIZER_IDELE_MUL_FST = prove
 (`!(k:A ring) P (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ x IN ring_carrier(adele_ring k)
        ==> FST(ring_mul (adele_ring k) (uniformizer_idele k P) x) = FST x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] UNIFORMIZER_IDELE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)) IN ring_carrier(adele_ring k)` THEN
  UNDISCH_TAC
   `FST(uniformizer_idele (k:A ring) P) = ring_1(infinite_adele_ring k)` THEN
  SPEC_TAC(`uniformizer_idele (k:A ring) P`,`u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)`) THEN
  SPEC_TAC(`x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)`,`x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
  SIMP_TAC[RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* General: a function on the integers invariant under n -> n + 1 is         *)
(* constant.                                                                 *)
(* ------------------------------------------------------------------------- *)

let INT_SHIFT_INVARIANT = prove
 (`!g:int->B. (!n. g(n + &1) = g n) ==> !n. g n = g(&0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. (g:int->B)(&j) = g(&0) /\ g(--(&j)) = g(&0)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[INT_NEG_0] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `--(&j + &1):int`) THEN
      REWRITE_TAC[INT_ARITH `--(x + &1) + &1:int = --x`] THEN
      ASM_MESON_TAC[]];
    GEN_TAC THEN DISJ_CASES_TAC(SPEC `n:int` INT_IMAGE) THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Helper: for g invariant under the uniformizer ideles of a finite set t    *)
(* of nonzero primes outside b and finitely supported phv P (P in t), the    *)
(* integral over the units outside b UNION t of g x times the product over   *)
(* t of phv P (v_P(x)) is the integral of g over the units outside b         *)
(* times the product over t of the sums of phv P (translation by the         *)
(* uniformizers and left invariance of the Haar measure).                    *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_PRODUCT_VALUATION = prove
 (`!(k:A ring) (m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space) (g:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real)
    (phv:(A->bool)->int->real) (b:(A->bool)->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        measure_real_integrable m (\x. if x IN unit_ideles_outside k b then g
            x else &0)
        ==> !t. FINITE t /\
                (!P. P IN t
                     ==> prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k}) /\ ~(P IN b) /\
                         FINITE {n | ~(phv P n = &0)} /\
                         !x. ring_unit (adele_ring k) x
                             ==> g(ring_mul (adele_ring k)
                                    (uniformizer_idele k P) x) = g x)
                ==> measure_real_integrable m
                      (\x. if x IN unit_ideles_outside k (b UNION t)
                           then g x * product t (\P. phv P
                    (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0) /\
                    measure_real_integral m
                      (\x. if x IN unit_ideles_outside k (b UNION t)
                           then g x * product t (\P. phv P
                    (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0) =
                    measure_real_integral m (\x. if x IN unit_ideles_outside
                    k b then g x else &0) *
                    product t (\P. sum {n | ~(phv P n = &0)} (phv P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier m = {x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool) | ring_unit (adele_ring (k:A ring)) x} /\
    left_invariant_measure (unit_group(adele_ring k)) m`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[haar_measure];
      SIMP_TAC[left_invariant_measure; UNIT_GROUP]];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[UNION_EMPTY; PRODUCT_CLAUSES; REAL_MUL_RID] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Q:A->bool`; `t:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    ASSUME_TAC) THEN MP_TAC ih) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REWRITE_TAC[SET_RULE
   `(b:(A->bool)->bool) UNION (Q INSERT t) = Q INSERT (b UNION t)`] THEN
  MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`] UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool). ring_unit (adele_ring (k:A ring)) x
          ==> ring_unit (adele_ring k) (ring_mul (adele_ring k)
              (uniformizer_idele k Q) x) /\
              (g:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real)(ring_mul (adele_ring k) (uniformizer_idele
         k Q) x) = g x /\
              !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                  ==> finite_adele_valuation (ring_of_integers k) P
                        (SND(ring_mul (adele_ring k) (uniformizer_idele k Q)
                    x)) =
                      (if P = Q then &1 else &0) +
                      finite_adele_valuation (ring_of_integers k) P (SND x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL]; DISCH_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IDELE_FINITE_VALUATION_MUL_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:int.
      (measure_real_integrable m (\x. if x IN unit_ideles_outside (k:A ring)
          (Q INSERT (b UNION t)) /\
            finite_adele_valuation (ring_of_integers k) Q (SND x) = n
         then g x * product t (\P. phv P (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0) <=>
                    measure_real_integrable m (\x. if x IN
                    unit_ideles_outside k (b UNION t) then g x * product t
                    (\P. phv P (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0)) /\
      measure_real_integral m (\x. if x IN unit_ideles_outside (k:A ring) (Q
          INSERT (b UNION t)) /\
            finite_adele_valuation (ring_of_integers k) Q (SND x) = n
         then g x * product t (\P. phv P (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0) =
                    measure_real_integral m (\x. if x IN unit_ideles_outside
                    k (b UNION t) then g x * product t (\P. phv P
                    (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `\n:int. measure_real_integrable m (\x. if x IN unit_ideles_outside (k:A
         ring) (Q INSERT (b UNION t)) /\
            finite_adele_valuation (ring_of_integers k) Q (SND x) = n
         then g x * product t (\P. phv P (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0),
                    measure_real_integral m (\x. if x IN unit_ideles_outside
                    (k:A ring) (Q INSERT (b UNION t)) /\
            finite_adele_valuation (ring_of_integers k) Q (SND x) = n
         then g x * product t (\P. phv P (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0)`
     INT_SHIFT_INVARIANT) THEN
    REWRITE_TAC[PAIR_EQ] THEN ANTS_TAC THENL
     [X_GEN_TAC `n:int` THEN
      MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
                     `m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space`; `uniformizer_idele (k:A ring) Q`;
                     `\x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool). if x IN unit_ideles_outside k (Q INSERT (b UNION
         t)) /\
                            finite_adele_valuation (ring_of_integers k) Q
                    (SND x) = n + &1
                         then g x * product t (\P. phv P
                    (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0`]
        LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      MATCH_MP_TAC(MESON[]
       `(a <=> a') /\ (i:real) = i'
        ==> (a <=> b) /\ i = j ==> (b <=> a') /\ j = i'`) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)` THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
       (ASSUME `ring_unit (adele_ring (k:A ring)) (x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))`)) THEN
      SUBGOAL_THEN
       `(ring_mul (adele_ring k) (uniformizer_idele k Q) x IN
           unit_ideles_outside (k:A ring) (Q INSERT (b UNION t)) <=>
         x IN unit_ideles_outside k (Q INSERT (b UNION t))) /\
        (finite_adele_valuation (ring_of_integers k) Q
           (SND(ring_mul (adele_ring k) (uniformizer_idele k Q) x)) = n + &1
               <=>
         finite_adele_valuation (ring_of_integers k) Q (SND x) = n) /\
        product t (\P. phv P (finite_adele_valuation (ring_of_integers k) P
                     (SND(ring_mul (adele_ring k) (uniformizer_idele k Q)
                    x)))) =
        product t (\P. phv P (finite_adele_valuation (ring_of_integers k) P
                     (SND x)))`
      (fun th -> ASM_REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE] THEN
        REWRITE_TAC[IN_INSERT; IN_UNION; DE_MORGAN_THM] THEN
        ASM_SIMP_TAC[INT_ADD_LID];
        ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
        MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN
        DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
        SUBGOAL_THEN `~(P:A->bool = Q)` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `(P:A->bool) IN t`)) THEN
        ASM_SIMP_TAC[INT_ADD_LID]];
      DISCH_TAC THEN X_GEN_TAC `n:int` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:int`) THEN
      MATCH_MP_TAC(MESON[]
       `(a' <=> b) /\ (i':real) = j
        ==> (a <=> a') /\ i = i' ==> (a <=> b) /\ i = j`) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `x IN unit_ideles_outside (k:A ring) (Q INSERT (b UNION t)) /\
           finite_adele_valuation (ring_of_integers k) Q (SND x) = &0 <=>
        x IN unit_ideles_outside k (b UNION t)`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE; IN_INSERT; IN_UNION; DE_MORGAN_THM]
          THEN
      EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool).
      (if x IN unit_ideles_outside (k:A ring) (Q INSERT (b UNION t))
       then g x * product (Q INSERT t)
              (\P. phv P (finite_adele_valuation (ring_of_integers k) P
                           (SND x)))
       else &0) =
      sum {n | ~(phv Q n = &0)} (\n. phv Q n *
        (if x IN unit_ideles_outside k (Q INSERT (b UNION t)) /\
            finite_adele_valuation (ring_of_integers k) Q (SND x) = n
         then g x * product t (\P. phv P (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)` THEN ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `a * b * c:real = b * a * c`] THEN
    ABBREV_TAC `vq = finite_adele_valuation (ring_of_integers (k:A ring)) Q
                      (SND (x:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)))` THEN
    ABBREV_TAC `fxq = (g:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) x * product t
       (\P. (phv:(A->bool)->int->real) P
             (finite_adele_valuation (ring_of_integers (k:A ring)) P
               (SND x)))` THEN
    REWRITE_TAC[COND_RAND; REAL_MUL_RZERO] THEN
    ASM_CASES_TAC `x IN unit_ideles_outside (k:A ring) (Q INSERT (b UNION
        t))` THEN
    ASM_REWRITE_TAC[SUM_0] THEN
    SUBGOAL_THEN
     `!n:int. (if (vq:int) = n
              then (phv:(A->bool)->int->real) Q n * (fxq:real) else &0) =
          (if n = vq then phv Q vq * fxq else &0)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN ASM_CASES_TAC `n:int = vq` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_MESON_TAC[];
      REWRITE_TAC[SUM_DELTA; IN_ELIM_THM] THEN
      ASM_CASES_TAC `(phv:(A->bool)->int->real) Q vq = &0` THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space`;
                 `\n:int x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool). phv (Q:A->bool) n *
                    (if x IN unit_ideles_outside (k:A ring) (Q INSERT (b
                    UNION t)) /\
                        finite_adele_valuation (ring_of_integers k) Q (SND x)
                    = n
                     then g x * product t (\P. phv P (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0)`;
                 `{n:int | ~((phv:(A->bool)->int->real) (Q:A->bool) n = &0)}`]
    MEASURE_REAL_INTEGRAL_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  TRANS_TAC EQ_TRANS
   `sum {n:int | ~(phv (Q:A->bool) n = &0)}
     (\n. phv Q n * measure_real_integral (m:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space) (\x. if x IN unit_ideles_outside k
         (b UNION t) then g x * product t (\P. phv P (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `n:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
    ASM_SIMP_TAC[SUM_RMUL; PRODUCT_CLAUSES; ETA_AX] THEN
    REWRITE_TAC[REAL_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* General: every unit idele is a unit outside a finite set of nonzero       *)
(* primes.                                                                   *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_COVER = prove
 (`!(k:A ring) (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)).
        number_field k /\ ring_unit (adele_ring k) x
        ==> ?T. FINITE T /\
                (!P. P IN T
                     ==> prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})) /\
                x IN unit_ideles_outside k T`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(finite_adele_valuation (ring_of_integers (k:A ring)) P
             (SND(x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))) = &0)}` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
       `SND(x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))`]
      FINITE_ADELE_VALUATION_FINITE) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD] THEN
    UNDISCH_TAC `ring_unit (adele_ring k) (x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))` THEN
    SPEC_TAC(`x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)`,`x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
    SIMP_TAC[];
    SIMP_TAC[IN_ELIM_THM];
    ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General: a number field has countably many nonzero primes.                *)
(* ------------------------------------------------------------------------- *)

let COUNTABLE_NONZERO_PRIME_IDEALS = prove
 (`!k:A ring.
        number_field k
        ==> COUNTABLE {P | prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k})}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
  EXISTS_TAC `{j | ring_ideal (ring_of_integers(k:A ring)) j}` THEN
  ASM_SIMP_TAC[COUNTABLE_NOETHERIAN_RING_IDEALS; NOETHERIAN_RING_OF_INTEGERS;
               COUNTABLE_RING_OF_INTEGERS] THEN
  SIMP_TAC[SUBSET; IN_ELIM_THM; PRIME_IMP_RING_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* General: the integral of f for the S-part measure is the integral over    *)
(* the units outside s of f composed with the S-part map.                    *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_REAL_INTEGRAL_PART = prove
 (`!(k:A ring) (s:(A->bool)->bool) (m:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space) (f:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m
        ==> (measure_real_integrable (s_part_measure k s m) f <=>
             measure_real_integrable m
               (\x. if x IN unit_ideles_outside k s
                    then f(idele_part_at k s x) else &0)) /\
            measure_real_integral (s_part_measure k s m) f =
            measure_real_integral m
              (\x. if x IN unit_ideles_outside k s
                   then f(idele_part_at k s x) else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `unit_ideles_outside (k:A ring) s IN measure_sets m`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[UNIT_IDELES_OUTSIDE_IN_MEASURE_SETS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool). x IN unit_ideles_outside (k:A ring) s
            ==> ring_unit (adele_ring k) x`
  ASSUME_TAC THENL
   [SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[s_part_measure] THEN
  MP_TAC(ISPECL [`idele_part_at (k:A ring) s`;
                 `{x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool) | ring_unit (adele_ring (k:A ring)) x}`;
                 `restrict_measure (m:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space)
                    (unit_ideles_outside (k:A ring) s)`;
                 `f:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; IDELE_PART_AT_UNIT];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* General: the S-part map is invariant under multiplication by the          *)
(* uniformizer idele of a nonzero prime outside s.                           *)
(* ------------------------------------------------------------------------- *)

let IDELE_PART_AT_UNIFORMIZER_MUL = prove
 (`!(k:A ring) (s:(A->bool)->bool) P
    (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(P IN s) /\ x IN ring_carrier(adele_ring k)
        ==> idele_part_at k s
              (ring_mul (adele_ring k) (uniformizer_idele k P) x) =
            idele_part_at k s x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[idele_part_at; PAIR_EQ] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[UNIFORMIZER_IDELE_MUL_FST]; ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(q:A->bool = P)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `(x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)) IN ring_carrier(adele_ring (k:A ring))` THEN
  SPEC_TAC(`x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)`,`x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS;
              uniformizer_idele] THEN
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FINITE_ADELE_RING; IN_ELIM_THM;
                              cartesian_product; RING_OF_INTEGERS]) THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM;
               RING_OF_INTEGERS; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* General: a finite set whose points all lie in some member of an           *)
(* increasing sequence of sets lies in all members from some index on.       *)
(* ------------------------------------------------------------------------- *)

let FINITE_SUBSET_INCREASING_SEQUENCE = prove
 (`!(L:num->B->bool) M.
        (!i j. i <= j ==> L i SUBSET L j) /\ FINITE M /\
        (!a. a IN M ==> ?N. a IN L N)
        ==> ?N0. !n. N0 <= n ==> M SUBSET L n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`M:B->bool`,`M:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [MESON_TAC[EMPTY_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[INSERT_SUBSET; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `t:B->bool`] THEN STRIP_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?N1. (x:B) IN (L:num->B->bool) N1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?N2. !n. N2 <= n ==> (t:B->bool) SUBSET (L:num->B->bool) n`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `N1 + N2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SUBSET; ARITH_RULE `N1 + N2 <= n ==> N1 <= n:num`];
    ASM_MESON_TAC[ARITH_RULE `N1 + N2 <= n ==> N2 <= n:num`]]);;

(* ------------------------------------------------------------------------- *)
(* General: for an increasing exhaustion L N of the points satisfying ok     *)
(* by finite sets and factors 1 <= S N P <= Z P with S N P -> Z P, the       *)
(* products over L N of S N tend to the supremum of the products of Z        *)
(* over the finite sets of such points (bounded by b). Its finite            *)
(* product-of-limits step copies REALLIM_PRODUCT_FINITE                      *)
(* (Probability/clt.ml, outside the closure).                                *)
(* ------------------------------------------------------------------------- *)

let REALLIM_PRODUCT_EXHAUSTION_SUP = prove
 (`!(ok:B->bool) (L:num->B->bool) (S:num->B->real) (Z:B->real) b.
        (!N. FINITE (L N) /\ !P. P IN L N ==> ok P) /\
        (!m n. m <= n ==> L m SUBSET L n) /\
        (!P. ok P ==> ?N. P IN L N) /\
        (!N P. ok P ==> &1 <= S N P /\ S N P <= Z P) /\
        (!P. ok P ==> ((\N. S N P) ---> Z P) sequentially) /\
        (!M. FINITE M /\ (!P. P IN M ==> ok P) ==> product M Z <= b)
        ==> ((\N. product (L N) (S N)) --->
             sup {product M Z | FINITE M /\ (!P. P IN M ==> ok P)})
            sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `X = {product M (Z:B->real) | FINITE M /\
                                          (!P:B. P IN M ==> ok P)}` THEN
  MP_TAC(ISPEC `X:real->bool` SUP) THEN ANTS_TAC THENL
   [EXPAND_TAC "X" THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`product {} (Z:B->real)`; `{}:B->bool`] THEN
      REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY];
      EXISTS_TAC `b:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "supu") (LABEL_TAC "supl"))] THEN
  SUBGOAL_THEN
   `!M. FINITE M ==> (!P:B. P IN M ==> ok P)
        ==> ((\N. product M ((S:num->B->real) N)) ---> product M Z)
            sequentially`
  (LABEL_TAC "lim") THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[PRODUCT_CLAUSES; REALLIM_CONST; FORALL_IN_INSERT] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_MUL THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. FINITE M ==> (!P:B. P IN M ==> ok P)
        ==> ?N0. !n. N0 <= n ==> M SUBSET (L:num->B->bool) n`
  (LABEL_TAC "exh") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET_INCREASING_SEQUENCE THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M N. M SUBSET (L:num->B->bool) N
          ==> product M ((S:num->B->real) N) <= product (L N) (S N)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FINITE (M:B->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(L:num->B->bool) N = M UNION (L N DIFF M)`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_UNION; FINITE_DIFF;
                 SET_RULE `DISJOINT (s:B->bool) (t DIFF s)`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[SUBSET; REAL_ARITH `&1 <= (x:real) ==> &0 <= x`];
      TRANS_TAC REAL_LE_TRANS
       `product ((L:num->B->bool) N DIFF M) (\x:B. &1)` THEN
      CONJ_TAC THENL [REWRITE_TAC[PRODUCT_ONE; REAL_LE_REFL]; ALL_TAC] THEN
      MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF] THEN
      ASM_SMT_TAC[REAL_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. product ((L:num->B->bool) N) ((S:num->B->real) N) <= sup X`
  ASSUME_TAC THENL
   [GEN_TAC THEN TRANS_TAC REAL_LE_TRANS
     `product ((L:num->B->bool) N) (Z:B->real)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN
      ASM_SMT_TAC[REAL_ARITH `&1 <= (x:real) ==> &0 <= x`];
      USE_THEN "supu" MATCH_MP_TAC THEN EXPAND_TAC "X" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `(L:num->B->bool) N` THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?x. x IN X /\ sup X - e / &2 < x` STRIP_ASSUME_TAC THENL
   [USE_THEN "supl" (MP_TAC o SPEC `sup X - e / &2`) THEN
    UNDISCH_TAC `&0 < (e:real)` THEN
    MESON_TAC[REAL_NOT_LT; REAL_ARITH `&0 < (e:real) ==> ~((s:real) <= s - e /
      &2)`];
    ALL_TAC] THEN
  UNDISCH_TAC `(x:real) IN X` THEN EXPAND_TAC "X" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REMOVE_THEN "exh" (MP_TAC o SPEC `M:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  REMOVE_THEN "lim" (MP_TAC o SPEC `M:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  EXISTS_TAC `N1 + N2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `product M ((S:num->B->real) n) <= product (L n) (S n) /\
    product (L n) (S n) <= sup X /\
    abs(product M (S n) - product M (Z:B->real)) < e / &2`
  MP_TAC THENL
   [ASM_SMT_TAC[ARITH_RULE `N1 + N2 <= n ==> N1 <= n /\ N2 <= n:num`];
    UNDISCH_TAC `sup X - e / &2 < product M (Z:B->real)` THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For f >= 0 integrable for the S-part measure and phv P >= 0 with phv P 0  *)
(* = 1 off s, summable over the integers (the sum = sum over n >= 0 of phv P *)
(* n + sum over n >= 1 of phv P (-n), partial products bounded), f(S-part of *)
(* a) times the product of phv P (v_P(a)) over the primes off s with v_P(a)  *)
(* <> 0 is integrable and its integral is the S-part integral of f times the *)
(* supremum over finite sets L of primes off s of the products of the sums   *)
(* (monotone convergence over truncations and an exhaustion of the primes).  *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_INTEGRAL_MUL_FINPROD_SUP = prove
 (`!(k:A ring) (m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space) (s:(A->bool)->bool)
    (f:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real)
    (phv:(A->bool)->int->real).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        FINITE s /\
        (!P. P IN s
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!a. &0 <= f a) /\
        measure_real_integrable (s_part_measure k s m) f /\
        (!P. prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\ ~(P IN s)
             ==> (!n. &0 <= phv P n) /\ phv P (&0) = &1 /\
                 real_summable (from 0) (\n. phv P (&n)) /\
                 real_summable (from 1) (\n. phv P (--(&n)))) /\
        (?B. !L. FINITE L /\ (!P. P IN L ==> prime_ideal (ring_of_integers k)
          P /\
       ~(P = {ring_0 k}) /\ ~(P IN s))
                 ==> product L
                       (\P. real_infsum (from 0) (\n. phv P (&n)) +
                            real_infsum (from 1) (\n. phv P (--(&n)))) <= B)
        ==> measure_real_integrable m
              (\a. f(idele_part_at k s a) *
                   product {P | prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\ ~(P IN s) /\
                                ~(finite_adele_valuation
       (ring_of_integers k) P (SND a) = &0)}
                     (\P. phv P (finite_adele_valuation
       (ring_of_integers k) P (SND a)))) /\
            measure_real_integral m
              (\a. f(idele_part_at k s a) *
                   product {P | prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\ ~(P IN s) /\
                                ~(finite_adele_valuation
       (ring_of_integers k) P (SND a) = &0)}
                     (\P. phv P (finite_adele_valuation
       (ring_of_integers k) P (SND a)))) =
            measure_real_integral (s_part_measure k s m) f *
            sup {product L
                   (\P. real_infsum (from 0) (\n. phv P (&n)) +
                        real_infsum (from 1) (\n. phv P (--(&n)))) |
                 FINITE L /\ (!P. P IN L ==> prime_ideal (ring_of_integers k)
                   P /\
       ~(P = {ring_0 k}) /\ ~(P IN s))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!P n. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) ==> &0 <= (phv:(A->bool)->int->real) P n) /\
    (!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) ==> phv P (&0) = &1) /\
    (!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) ==> real_summable (from 0) (\n. phv P (&n)))
       /\
    (!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) ==> real_summable (from 1) (\n. phv P
       (--(&n))))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space) =
    {x | ring_unit (adele_ring (k:A ring)) x}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `left_invariant_measure (unit_group(adele_ring (k:A ring)))
                             (m:(((A->complex)->complex)#
                               ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space)`
    MP_TAC THENL
     [ASM_SMT_TAC[haar_measure];
      SIMP_TAC[left_invariant_measure; UNIT_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?g:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real. !x. f(idele_part_at (k:A ring) s x) = g x`
  (X_CHOOSE_THEN `g:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real` (LABEL_TAC "gdef")) THENL
   [EXISTS_TAC `\x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool). (f:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real)(idele_part_at (k:A ring) s x)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `m:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space`;
                 `f:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real`] S_PART_MEASURE_REAL_INTEGRAL_PART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)). prime_ideal (ring_of_integers (k:A ring)) P /\
       ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ring_unit (adele_ring k) x
          ==> (g:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real)(ring_mul (adele_ring k) (uniformizer_idele k
       P) x) =
              g x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "gdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC IDELE_PART_AT_UNIFORMIZER_MUL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e:num->(A->bool). !P. prime_ideal (ring_of_integers (k:A ring)) P /\
                           ~(P = {ring_0 k}) ==> ?i. P = e i`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
                       ~(P = {ring_0 k})}` COUNTABLE_AS_IMAGE_SUBSET) THEN
    ASM_SIMP_TAC[COUNTABLE_NONZERO_PRIME_IDEALS] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?L. !N. {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
     k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ P IN IMAGE (e:num->(A->bool)) (0..N)} =
            (L:num->(A->bool)->bool) N`
  (X_CHOOSE_THEN `L:num->(A->bool)->bool` (LABEL_TAC "Ldef")) THENL
   [EXISTS_TAC `\N. {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
     {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ P IN IMAGE (e:num->(A->bool)) (0..N)}` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N P. P IN (L:num->(A->bool)->bool) N <=>
          prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ?i. i <= N /\ P = (e:num->(A->bool)) i`
  (LABEL_TAC "Lmem") THENL
   [USE_THEN "Ldef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. FINITE ((L:num->(A->bool)->bool) N) /\ (!P. P IN L N ==> prime_ideal
     (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (e:num->(A->bool)) (0..N)` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
    ASM_REWRITE_TAC[SUBSET; IN_IMAGE; IN_NUMSEG] THEN MESON_TAC[LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i <= j ==> (L:num->(A->bool)->bool) i SUBSET L j`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[LE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
    {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) ==> ?N. P IN (L:num->(A->bool)->bool) N`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[LE_REFL]; ALL_TAC] THEN
  REMOVE_THEN "Lmem" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `?TN. !N. IMAGE (\i. &i) (0..N) UNION IMAGE (\i. --(&i)) (1..N) =
             (TN:num->int->bool) N`
  (X_CHOOSE_THEN `TN:num->int->bool` (LABEL_TAC "Tdef")) THENL
   [EXISTS_TAC `\N. IMAGE (\i. &i:int) (0..N) UNION
                   IMAGE (\i. --(&i):int) (1..N)` THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i j. i <= j ==> (TN:num->int->bool) i SUBSET TN j) /\
    (!N. &0 IN TN N) /\
    (!z:int. ?N0. !N. N0 <= N ==> z IN TN N)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "Tdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_NUMSEG] THEN
    REPEAT CONJ_TAC THENL
     [MESON_TAC[LE_TRANS];
      MESON_TAC[LE_0];
      GEN_TAC THEN
      DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST1_TAC)
        (SPEC `z:int` INT_IMAGE) THEN
      EXISTS_TAC `j:num` THEN ASM_CASES_TAC `j = 0` THEN
      ASM_REWRITE_TAC[INT_NEG_0] THEN
      ASM_SMT_TAC[LE_0; LE_REFL; ARITH_RULE `~((j:num) = 0) ==> 1 <= j`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ph. !N P n. (if n IN (TN:num->int->bool) N
                  then (phv:(A->bool)->int->real) P n else &0) =
                 (ph:num->(A->bool)->int->real) N P n`
  (X_CHOOSE_THEN `ph:num->(A->bool)->int->real` (LABEL_TAC "phdef")) THENL
   [EXISTS_TAC `\N P n. if n IN (TN:num->int->bool) N
                        then (phv:(A->bool)->int->real) P n else &0` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!N P n. ~(n IN (TN:num->int->bool) N)
             ==> (ph:num->(A->bool)->int->real) N P n = &0) /\
    (!N P n. n IN TN N ==> ph N P n = (phv:(A->bool)->int->real) P n) /\
    (!N P n. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
      /\
     ~(P IN (s:(A->bool)->bool)) ==> &0 <= ph N P n) /\
    (!N P n. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
      /\
     ~(P IN (s:(A->bool)->bool)) ==> ph N P n <= ph (SUC N) P n)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "phdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL] THEN
    ASM_MESON_TAC[SUBSET; ARITH_RULE `N <= SUC N`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?SN. !N P. sum (0..N) (\i. (phv:(A->bool)->int->real) P (&i)) +
               sum (1..N) (\i. phv P (--(&i))) =
               (SN:num->(A->bool)->real) N P`
  (X_CHOOSE_THEN `SN:num->(A->bool)->real` (LABEL_TAC "SNdef")) THENL
   [EXISTS_TAC `\N P. sum (0..N) (\i. (phv:(A->bool)->int->real) P (&i)) +
                     sum (1..N) (\i. phv P (--(&i)))` THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N P. sum {n | ~((ph:num->(A->bool)->int->real) N P n = &0)} (ph N P) =
          (SN:num->(A->bool)->real) N P`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `sum ((TN:num->int->bool) N) ((ph:num->(A->bool)->int->real) N P)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `sum ((TN:num->int->bool) N) ((phv:(A->bool)->int->real) P)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "SNdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "Tdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_NUMSEG;
                  NOT_IN_EMPTY] THEN
      MESON_TAC[INT_POS; INT_OF_NUM_LE;
                INT_ARITH `!a b:int. &0 <= a /\ &1 <= b ==> ~(a = --b)`];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
    REWRITE_TAC[INT_EQ_NEG2; INT_OF_NUM_EQ; o_DEF] THEN
    DISCH_THEN MATCH_MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Z. !P. real_infsum (from 0) (\n. (phv:(A->bool)->int->real) P (&n)) +
            real_infsum (from 1) (\n. phv P (--(&n))) =
            (Z:(A->bool)->real) P`
  (X_CHOOSE_THEN `Z:(A->bool)->real` (LABEL_TAC "Zdef")) THENL
   [EXISTS_TAC
     `\P. real_infsum (from 0) (\n. (phv:(A->bool)->int->real) P (&n)) +
          real_infsum (from 1) (\n. phv P (--(&n)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\P. real_infsum (from 0) (\n. (phv:(A->bool)->int->real) P (&n)) +
         real_infsum (from 1) (\n. phv P (--(&n)))) = (Z:(A->bool)->real)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN USE_THEN "Zdef" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!N P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) ==> &1 <= (SN:num->(A->bool)->real) N P /\
                       SN N P <= (Z:(A->bool)->real) P) /\
    (!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) ==> ((\N. SN N P) ---> Z P) sequentially)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "SNdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "Zdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`\i. (phv:(A->bool)->int->real) P (&i)`; `0`; `N:num`]
          SUM_CLAUSES_LEFT) THEN
        REWRITE_TAC[LE_0; ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC(REAL_ARITH
         `&0 <= (a:real) /\ &0 <= (b:real) ==> &1 <= (&1 + a) + b`) THEN
        CONJ_TAC THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC(REAL_ARITH `(a:real) <= c /\ (b:real) <= d ==> a + b <= c
          + d`) THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`\n. (phv:(A->bool)->int->real) P (&n)`;
                         `from 0`; `N:num`] REAL_PARTIAL_SUMS_LE_INFSUM);
          MP_TAC(ISPECL [`\n. (phv:(A->bool)->int->real) P (--(&n))`;
                         `from 1`; `N:num`] REAL_PARTIAL_SUMS_LE_INFSUM)] THEN
        ASM_SIMP_TAC[FROM_INTER_NUMSEG; IN_FROM]];
      MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\n. (phv:(A->bool)->int->real) P (&n)`; `from 0`]
          REAL_SUMS_INFSUM);
        MP_TAC(ISPECL [`\n. (phv:(A->bool)->int->real) P (--(&n))`; `from 1`]
          REAL_SUMS_INFSUM)] THEN
      ASM_SIMP_TAC[real_sums; FROM_INTER_NUMSEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool). &0 <= (g:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) x` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!S1 P (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)). ring_unit (adele_ring (k:A ring)) x /\
           x IN unit_ideles_outside k S1 /\
           prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(P IN S1)
           ==> finite_adele_valuation
       (ring_of_integers k) P (SND x) = &0) /\
    (!S1 S2 (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)). ring_unit (adele_ring (k:A ring)) x /\
           x IN unit_ideles_outside k S1 /\ S1 SUBSET S2
           ==> x IN unit_ideles_outside k S2)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "umono")) THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `S1:(A->bool)->bool`;
       `x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)`]
        UNIT_IDELES_OUTSIDE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `S1:(A->bool)->bool`;
        `x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)`]
        UNIT_IDELES_OUTSIDE) THEN
      MP_TAC(ISPECL [`k:A ring`; `S2:(A->bool)->bool`;
        `x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)`]
        UNIT_IDELES_OUTSIDE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `(S1:(A->bool)->bool) SUBSET S2` THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?FN. !N (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)).
       (if x IN unit_ideles_outside (k:A ring)
                  (s UNION (L:num->(A->bool)->bool) N)
        then (g:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) x *
             product (L N)
               (\P. (ph:num->(A->bool)->int->real) N P (finite_adele_valuation
       (ring_of_integers k) P (SND x)))
        else &0) = (FN:num->((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) N x`
  (X_CHOOSE_THEN `FN:num->((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real` (LABEL_TAC "FNdef")) THENL
   [EXISTS_TAC
     `\N (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)). if x IN unit_ideles_outside (k:A ring)
                         (s UNION (L:num->(A->bool)->bool) N)
                  then (g:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) x *
                       product (L N)
                        (\P. (ph:num->(A->bool)->int->real) N P
                          (finite_adele_valuation
       (ring_of_integers k) P (SND x)))
                  else &0` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?FF. !a:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool).
       (g:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) a *
       product {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
         {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ~(finite_adele_valuation
       (ring_of_integers k) P (SND a) = &0)}
               (\P. (phv:(A->bool)->int->real) P (finite_adele_valuation
       (ring_of_integers k) P (SND a))) =
       (FF:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) a`
  (X_CHOOSE_THEN `FF:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real` (LABEL_TAC "FFdef")) THENL
   [EXISTS_TAC
     `\a:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool). (g:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) a *
       product {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
         {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ~(finite_adele_valuation
       (ring_of_integers k) P (SND a) = &0)}
               (\P. (phv:(A->bool)->int->real) P (finite_adele_valuation
       (ring_of_integers k) P (SND a)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool). (g:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) a *
       product {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
         {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ~(finite_adele_valuation
       (ring_of_integers k) P (SND a) = &0)}
               (\P. (phv:(A->bool)->int->real) P (finite_adele_valuation
       (ring_of_integers k) P (SND a)))) = FF`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN BETA_TAC THEN
    USE_THEN "FFdef" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)). x IN measure_carrier m
          ==> &0 <= (FN:num->((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) N x /\ FN N x <= FN (SUC N) x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "FNdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    SUBGOAL_THEN
     `!N. &0 <= product ((L:num->(A->bool)->bool) N)
                  (\P. (ph:num->(A->bool)->int->real) N P
                    (finite_adele_valuation (ring_of_integers (k:A ring))
       P (SND (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)))))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `x IN unit_ideles_outside (k:A ring)
               (s UNION (L:num->(A->bool)->bool) (SUC N))`
       (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[ARITH_RULE `N <= SUC N`;
          SET_RULE `L1 SUBSET L2 ==> (s:(A->bool)->bool) UNION L1 SUBSET
                                     s UNION L2`];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS
       `product ((L:num->(A->bool)->bool) N)
          (\P. (ph:num->(A->bool)->int->real) (SUC N) P
            (finite_adele_valuation (ring_of_integers (k:A ring))
       P (SND (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_LE THEN REWRITE_TAC[] THEN ASM_SMT_TAC[];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC PRODUCT_SUPERSET THEN CONJ_TAC THENL
         [ASM_SMT_TAC[ARITH_RULE `N <= SUC N`]; ALL_TAC] THEN
        X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `finite_adele_valuation (ring_of_integers (k:A ring))
       Q (SND (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))) = &0` SUBST1_TAC THENL
         [ASM_MESON_TAC[IN_UNION]; ASM_SMT_TAC[]]];
      CONJ_TAC THENL [REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool). x IN measure_carrier m
         ==> ((\N. (FN:num->((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) N x) ---> (FF:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) x)
             sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC
       THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)`] UNIT_IDELES_OUTSIDE_COVER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `T0:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ~(finite_adele_valuation (ring_of_integers
       (k:A ring))
       P (SND (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))) = &0) ==> P IN T0`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`L:num->(A->bool)->bool`; `{P | P IN T0 /\ prime_ideal
      (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool))}`]
      FINITE_SUBSET_INCREASING_SEQUENCE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `T0:(A->bool)->bool` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        ASM_SMT_TAC[LE_REFL]];
      DISCH_THEN(X_CHOOSE_THEN `N1:num`
        (LABEL_TAC "n1" o REWRITE_RULE[SUBSET; IN_ELIM_THM]))] THEN
    MP_TAC(ISPECL [`TN:num->int->bool`;
                   `IMAGE (\P. finite_adele_valuation (ring_of_integers (k:A
                     ring))
       P (SND (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))))
                          {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                            ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ~(finite_adele_valuation (ring_of_integers
       (k:A ring))
       P (SND (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))) = &0)}`]
      FINITE_SUBSET_INCREASING_SEQUENCE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `T0:(A->bool)->bool` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM];
        ASM_MESON_TAC[LE_REFL]];
      DISCH_THEN(X_CHOOSE_THEN `N2:num`
        (LABEL_TAC "n2" o
         REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]))] THEN
    MATCH_MP_TAC REALLIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY]
      THEN
    EXISTS_TAC `N1 + N2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(N1:num) <= n /\ (N2:num) <= n` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(N1:num) + N2 <= n` THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "n1" (LABEL_TAC "n1n" o C MP (ASSUME `(N1:num) <= n`) o
                   SPEC `n:num`) THEN
    USE_THEN "n2" (LABEL_TAC "n2n" o C MP (ASSUME `(N2:num) <= n`) o
                   SPEC `n:num`) THEN
    USE_THEN "FNdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "FFdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    SUBGOAL_THEN
     `x IN unit_ideles_outside (k:A ring)
             (s UNION (L:num->(A->bool)->bool) n)`
     (fun th -> REWRITE_TAC[th]) THENL
     [USE_THEN "umono" MATCH_MP_TAC THEN
      EXISTS_TAC `T0:(A->bool)->bool` THEN
      ASM_REWRITE_TAC[SUBSET; IN_UNION] THEN
      X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(Q:A->bool) IN s` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "n1n" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `product {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
       {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ~(finite_adele_valuation (ring_of_integers
       (k:A ring))
       P (SND (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))) = &0)}
              (\P. (ph:num->(A->bool)->int->real) n P (finite_adele_valuation
                (ring_of_integers (k:A ring))
       P (SND (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
        USE_THEN "n1n" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) Q /\ ~(Q =
        {ring_0 k}) /\
     ~(Q IN (s:(A->bool)->bool))` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `finite_adele_valuation (ring_of_integers (k:A ring))
       Q (SND (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))) = &0` SUBST1_TAC THENL
       [UNDISCH_TAC `~(prime_ideal (ring_of_integers (k:A ring)) Q /\ ~(Q =
         {ring_0 k}) /\
     ~(Q IN (s:(A->bool)->bool)) /\ ~(finite_adele_valuation (ring_of_integers
       (k:A ring))
       Q (SND (x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))) = &0))` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      USE_THEN "n2n" (MP_TAC o SPEC `Q:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. measure_real_integrable m ((FN:num->((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) N) /\
        measure_real_integral m (FN N) =
        measure_real_integral (s_part_measure (k:A ring) s m) f *
        product ((L:num->(A->bool)->bool) N) ((SN:num->(A->bool)->real) N)`
  (LABEL_TAC "int8") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space`; `g:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real`;
                   `(ph:num->(A->bool)->int->real) N`; `s:(A->bool)->bool`]
       UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_PRODUCT_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(L:num->(A->bool)->bool) N`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
        {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool))` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `(TN:num->int->bool) N` THEN
      CONJ_TAC THENL
       [USE_THEN "Tdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
        SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. measure_real_integral m ((FN:num->((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) N) <=
        abs(measure_real_integral (s_part_measure (k:A ring) s m) f) * B`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "int8" (fun th -> REWRITE_TAC[th]) THEN
    TRANS_TAC REAL_LE_TRANS
     `abs(measure_real_integral (s_part_measure (k:A ring) s m) f) *
      product ((L:num->(A->bool)->bool) N) ((SN:num->(A->bool)->real) N)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC PRODUCT_POS_LE THEN
      ASM_SMT_TAC[REAL_ARITH `&1 <= (x:real) ==> &0 <= x`];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      TRANS_TAC REAL_LE_TRANS
       `product ((L:num->(A->bool)->bool) N) (Z:(A->bool)->real)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_LE THEN
        ASM_SMT_TAC[REAL_ARITH `&1 <= (x:real) ==> &0 <= x`];
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\P:A->bool. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
     k}) /\
     ~(P IN (s:(A->bool)->bool))`;
    `L:num->(A->bool)->bool`; `SN:num->(A->bool)->real`;
    `Z:(A->bool)->real`; `B:real`] REALLIM_PRODUCT_EXHAUSTION_SUP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space`; `FN:num->((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real`;
                 `FF:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real`;
                 `abs(measure_real_integral (s_part_measure (k:A ring) s m) f)
                   *
                  B`] MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "int8" (fun th -> MESON_TAC[th]);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lim1")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\N. measure_real_integral m ((FN:num->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->real) N)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  CONJ_TAC THENL [USE_THEN "lim1" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "int8" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC REALLIM_LMUL THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* General: the restriction of a Radon measure to an open set is a Radon     *)
(* measure for the subspace topology (promoted copy of the local HOS_RAD     *)
(* of FLT/haaropensub.ml).                                                   *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_RESTRICT_OPEN_IN = prove
 (`!(top:A topology) (m:A measure_space) (h:A->bool).
     radon_measure top m /\ open_in top h
     ==> radon_measure (subtopology top h) (restrict_measure m h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->bool) IN measure_sets m /\ h SUBSET topspace top`
  STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[OPEN_IN_SUBSET; OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; TOPSPACE_SUBTOPOLOGY; IN_ELIM_THM;
    measure_null; OPEN_IMP_BOREL_IN; BOREL_IN_SUBTOPOLOGY_EQ;
    COMPACT_IN_SUBTOPOLOGY; OPEN_IN_OPEN_SUBTOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
  [ASM SET_TAC[];
   X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
     free_in `measure_null:A measure_space->(A->bool)->bool`
             (concl th))) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `t INTER h:A->bool` THEN
   SUBGOAL_THEN
    `measure_null m ((s DIFF (t INTER h)) UNION
                     ((t INTER h) DIFF s):A->bool) /\
     (s DIFF (t INTER h)) UNION ((t INTER h) DIFF s) SUBSET h`
   MP_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `(s DIFF t) UNION (t DIFF s):A->bool` THEN ASM SET_TAC[];
    ALL_TAC] THEN
   REWRITE_TAC[measure_null] THEN STRIP_TAC THEN
   ASM_REWRITE_TAC[INTER_SUBSET] THEN
   ASM_MESON_TAC[BOREL_IN_INTER; OPEN_IMP_BOREL_IN];
   MAP_EVERY X_GEN_TAC [`s:A->bool`; `e:real`] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`s:A->bool`; `e:real`] o check (fun th ->
     can (find_term ((=) `(+):real->real->real`)) (concl th))) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `u INTER h:A->bool` THEN
   ASM_SIMP_TAC[OPEN_IN_INTER; INTER_SUBSET; MEASURE_FINITE_INTER] THEN
   CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
   TRANS_TAC REAL_LET_TRANS `measure_value m (u:A->bool)` THEN
   ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC MEASURE_VALUE_MONO THEN REWRITE_TAC[INTER_SUBSET] THEN
   ASM_SMT_TAC[MEASURE_FINITE_INTER; MEASURE_FINITE_SUBSET_SETS; SUBSET];
   MAP_EVERY X_GEN_TAC [`u:A->bool`; `b:real`] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`u:A->bool`; `b:real`] o check (fun th ->
     can (find_term ((=) `compact_in:A topology->(A->bool)->bool`))
         (concl th))) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `k:A->bool` THEN
   SUBGOAL_THEN `(k:A->bool) SUBSET h` (fun th -> ASM_REWRITE_TAC[th]) THEN
   ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General: on a locally compact second countable Hausdorff space, the       *)
(* density measure of a Radon measure for a continuous positive density      *)
(* is a Radon measure.                                                       *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_DENSITY_CONTINUOUS_POS = prove
 (`!(top:A topology) (m:A measure_space) (f:A->real).
        radon_measure top m /\ locally_compact_space top /\
        hausdorff_space top /\ second_countable top /\
        continuous_map (top,euclideanreal) f /\
        (!x. x IN topspace top ==> &0 < f x)
        ==> radon_measure top (density_measure m f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = topspace top`
  ASSUME_TAC THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `!s:A->bool. borel_in top s ==> s IN measure_sets m`
  (LABEL_TAC "bor") THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable (m:A measure_space) (lift o f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_measurable] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:real^1->bool` THEN DISCH_TAC THEN
    USE_THEN "bor" MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    ASM_REWRITE_TAC[GSYM OPEN_IN; ETA_AX; GSYM CONTINUOUS_MAP_EQ_LIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:A->bool. s IN measure_sets m
                ==> measure_measurable (restrict_measure m s) (lift o f)`
  (LABEL_TAC "rmeas") THENL
   [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `measure_measurable (m:A measure_space) (lift o f)` THEN
    REWRITE_TAC[measure_measurable] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `w:real^1->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `s SUBSET topspace (top:A topology)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    SUBGOAL_THEN `{x:A | x IN s /\ (lift o f) x IN w} =
                  s INTER {x | x IN topspace top /\ (lift o f) x IN w}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{x:A | x IN topspace top /\ &0 < (f:A->real) x} = topspace top`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (density_measure (m:A measure_space) f) = topspace top /\
    measure_sets (density_measure m f) = measure_sets m /\
    (!s. s IN measure_sets m /\
         measure_real_integrable (restrict_measure m s) f
         ==> s IN measure_finite (density_measure m f)) /\
    (!s. s IN measure_finite (density_measure m f)
         ==> s IN measure_sets m /\
             measure_real_integrable (restrict_measure m s) f) /\
    (!s. s IN measure_finite (density_measure m f)
         ==> measure_value (density_measure m f) s =
             measure_real_integral (restrict_measure m s) f)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`] DENSITY_MEASURE) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `!s:A->bool. s IN measure_sets m ==> s INTER topspace top = s`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER;
                    SET_RULE `(s:A->bool) SUBSET t ==> s INTER t = s`];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; EXTENSION] THEN
    ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER;
                  SET_RULE `(s:A->bool) SUBSET t ==> s INTER t = s`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A->bool. compact_in top c ==> c IN measure_finite (density_measure m f)`
  (LABEL_TAC "cpt") THENL
   [X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:A->bool) IN measure_finite m` ASSUME_TAC THENL
     [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_BOUNDED THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
    MP_TAC(ISPECL [`top:A topology`; `euclideanreal`; `f:A->real`; `c:A->bool`]
      IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEANREAL; MBOUNDED_REAL_EUCLIDEAN_METRIC;
                    real_bounded; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[radon_measure] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:A->bool` o CONJUNCT1 o CONJUNCT2 o
      CONJUNCT2 o GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`;
      `(s DIFF t) UNION (t DIFF s):A->bool`] MEASURE_NULL_DENSITY_POS) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:A->bool`; `e:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!j:num. &0 < &j + &1:real` (LABEL_TAC "pos1") THENL
     [GEN_TAC THEN REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `V = \j:num. {x:A | x IN topspace top /\
                   f x IN real_interval(inv(&j + &1),&j + &1)}` THEN
    SUBGOAL_THEN `!j. open_in top ((V:num->A->bool) j)` (LABEL_TAC "Vo") THENL
     [X_GEN_TAC `j:num` THEN EXPAND_TAC "V" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclideanreal` THEN
      ASM_REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_REAL_INTERVAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. (V:num->A->bool) j IN measure_sets m` (LABEL_TAC "Vm")
      THENL
     [GEN_TAC THEN USE_THEN "bor" MATCH_MP_TAC THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN topspace top ==> ?j. x IN (V:num->A->bool) j`
    (LABEL_TAC "Vcov") THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "V" THEN
      REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < (f:A->real) x` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `(f:A->real) x` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n1:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPEC `(f:A->real) x` REAL_ARCH_LT) THEN
      DISCH_THEN(X_CHOOSE_TAC `n2:num`) THEN
      EXISTS_TAC `n1 + n2:num` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `inv(&n1:real)` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
        REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
        ASM_ARITH_TAC;
        MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&n2:real` THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j a. a IN measure_sets m /\ a SUBSET (V:num->A->bool) j /\
            a IN measure_finite (density_measure (m:A measure_space) f) ==> a
              IN measure_finite m`
    (LABEL_TAC "fin1") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `measure_real_integrable (restrict_measure m a) (f:A->real)`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[measure_real_integrable] THEN
      DISCH_THEN(MP_TAC o SPEC `inv(&j + &1:real)` o CONJUNCT1 o CONJUNCT2)
          THEN
      USE_THEN "pos1" (fun th -> REWRITE_TAC[REAL_LT_INV_EQ; th]) THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
      SUBGOAL_THEN `{x:A | x IN a /\ inv(&j + &1) < abs((f:A->real) x)} = a`
      SUBST1_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      UNDISCH_TAC `(a:A->bool) SUBSET V(j:num)` THEN EXPAND_TAC "V" THEN
      REWRITE_TAC[SUBSET; EXTENSION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      USE_THEN "pos1" (ASSUME_TAC o MATCH_MP REAL_LT_INV o SPEC `j:num`) THEN
      ASM_SMT_TAC[REAL_ARITH `&0 < (i:real) /\ i < y ==> i < abs y`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j a. a IN measure_finite m /\ a SUBSET (V:num->A->bool) j
            ==> a IN measure_finite (density_measure (m:A measure_space) f) /\
                measure_value (density_measure (m:A measure_space) f) a <= (&j
                  + &1) * measure_value m a`
    (LABEL_TAC "fin2") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(a:A->bool) IN measure_sets m` ASSUME_TAC THENL
       [ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
      SUBGOAL_THEN `!x:A. x IN a ==> &0 < (f:A->real) x /\ f x < &j + &1`
          ASSUME_TAC
        THENL
       [UNDISCH_TAC `(a:A->bool) SUBSET V(j:num)` THEN EXPAND_TAC "V" THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
          ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `measure_real_integrable (restrict_measure m a) (f:A->real)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_BOUNDED THEN
        EXISTS_TAC `&j + &1:real` THEN
        ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
        ASM_SMT_TAC[REAL_ARITH `&0 < (y:real) /\ y < b ==> abs y <= b`];
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:A->bool) IN measure_finite (density_measure (m:A
        measure_space) f)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `measure_value (density_measure (m:A measure_space) f) a =
                    measure_real_integral (restrict_measure m a) f`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`restrict_measure m (a:A->bool)`; `(&j + &1):real`]
        MEASURE_REAL_INTEGRAL_CONST) THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ?w. open_in top w /\ s INTER (V:num->A->bool) j SUBSET w /\
              w IN measure_finite m /\
              measure_value m w < measure_value m (s INTER V j) +
                                  e / &4 * inv(&2) pow j * inv(&j + &1)`
    MP_TAC THENL
     [X_GEN_TAC `j:num` THEN
      SUBGOAL_THEN `s INTER (V:num->A->bool) j IN measure_sets m` ASSUME_TAC
      THENL [ASM_SIMP_TAC[MEASURE_SETS_INTER]; ALL_TAC] THEN
      SUBGOAL_THEN `s INTER (V:num->A->bool) j IN measure_finite m` ASSUME_TAC
      THENL
       [USE_THEN "fin1" MATCH_MP_TAC THEN EXISTS_TAC `j:num` THEN
        ASM_REWRITE_TAC[INTER_SUBSET] THEN
        MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
        ASM_REWRITE_TAC[INTER_SUBSET];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL
        [`s INTER (V:num->A->bool) j`;
         `e / &4 * inv(&2) pow j * inv(&j + &1)`] o
        CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [radon_measure]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN
      USE_THEN "pos1" (fun th -> REWRITE_TAC[REAL_LT_INV_EQ; th]) THEN
      MATCH_MP_TAC REAL_POW_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `oo:num->A->bool` (LABEL_TAC "oo")) THEN
    SUBGOAL_THEN
     `!j. (((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s INTER V j))
       IN measure_finite (density_measure (m:A measure_space) f) /\
          measure_value (density_measure (m:A measure_space) f)
            (((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s INTER V
              j)) <= e / &4 * inv(&2) pow j`
    (LABEL_TAC "dj") THENL
     [X_GEN_TAC `j:num` THEN
      USE_THEN "oo" (STRIP_ASSUME_TAC o SPEC `j:num`) THEN
      SUBGOAL_THEN `s INTER (V:num->A->bool) j IN measure_sets m` ASSUME_TAC
      THENL [ASM_SIMP_TAC[MEASURE_SETS_INTER]; ALL_TAC] THEN
      SUBGOAL_THEN `(oo:num->A->bool) j INTER V j IN measure_finite m`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
        EXISTS_TAC `(oo:num->A->bool) j` THEN
        ASM_SIMP_TAC[INTER_SUBSET; MEASURE_SETS_INTER;
                     MEASURE_FINITE_IMP_SETS];
        ALL_TAC] THEN
      SUBGOAL_THEN `(((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s
        INTER V j)) IN measure_finite m` ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
        EXISTS_TAC `(oo:num->A->bool) j INTER V j` THEN
        ASM_SIMP_TAC[SUBSET_DIFF; MEASURE_SETS_DIFF; MEASURE_FINITE_IMP_SETS];
        ALL_TAC] THEN
      SUBGOAL_THEN `(((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s
        INTER V j)) SUBSET V(j:num)` ASSUME_TAC
      THENL [SET_TAC[]; ALL_TAC] THEN
      USE_THEN "fin2" (MP_TAC o SPECL [`j:num`; `(((oo:num->A->bool) j INTER
        (V:num->A->bool) j) DIFF (s INTER V j))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&j + &1) * measure_value m (((oo:num->A->bool) j INTER
        (V:num->A->bool) j) DIFF (s INTER V j))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `s INTER (V:num->A->bool) j`;
        `(oo:num->A->bool) j INTER V j`] MEASURE_VALUE_DIFF_SUBSET) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `(oo:num->A->bool) j INTER V j`;
        `(oo:num->A->bool) j`] MEASURE_VALUE_MONO) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS; INTER_SUBSET]; ALL_TAC] THEN
      USE_THEN "pos1" (ASSUME_TAC o SPEC `j:num`) THEN
      SUBGOAL_THEN `(&j + &1) * e / &4 * inv(&2) pow j * inv(&j + &1) =
                    e / &4 * inv(&2) pow j`
      (fun th -> REWRITE_TAC[GSYM th]) THENL
       [UNDISCH_TAC `&0 < &j + &1:real` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      DISCH_TAC THEN
      REWRITE_TAC[REAL_ARITH `(a:real) * b / c * d * e = a * (b / c * d * e)`]
      THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `real_summable (from 0) (\j. measure_value (density_measure
      (m:A measure_space) f) (((oo:num->A->bool) j INTER (V:num->A->bool) j)
        DIFF (s INTER V j)))`
    (LABEL_TAC "summ") THENL
     [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
      EXISTS_TAC `\j:num. e / &4 * inv(&2) pow j` THEN CONJ_TAC THENL
       [REWRITE_TAC[real_summable] THEN
        EXISTS_TAC `e / &4 * (inv(&2) pow 0 / (&1 - inv(&2)))` THEN
        MATCH_MP_TAC REAL_SERIES_LMUL THEN MATCH_MP_TAC REAL_SUMS_GP THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        EXISTS_TAC `0` THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        USE_THEN "dj" (STRIP_ASSUME_TAC o SPEC `j:num`) THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ x <= y ==> abs x <= y`) THEN
        ASM_REWRITE_TAC[MEASURE_VALUE_POS]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`density_measure (m:A measure_space) f`;
      `\j:num. (((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s INTER V
        j))`; `real_infsum (from 0) (\j. measure_value (density_measure (m:A
          measure_space) f) (((oo:num->A->bool) j INTER (V:num->A->bool) j)
            DIFF (s INTER V j)))`]
      MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_SUMS_INFSUM] THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `real_infsum (from 0) (\j. measure_value (density_measure (m:A
       measure_space) f) (((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF
         (s INTER V j))) <= e / &2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_SERIES_LE THEN
      MAP_EVERY EXISTS_TAC [`\j. measure_value (density_measure (m:A
        measure_space) f) (((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF
          (s INTER V j))`;
        `\j:num. e / &4 * inv(&2) pow j`; `from 0`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[REAL_SUMS_INFSUM];
        SUBGOAL_THEN `e / &2 = e / &4 * (inv(&2) pow 0 / (&1 - inv(&2)))`
        SUBST1_TAC THENL
         [CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_SERIES_LMUL THEN MATCH_MP_TAC REAL_SUMS_GP THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        REWRITE_TAC[] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `UNIONS {(oo:num->A->bool) j INTER V j | j IN (:num)}` THEN
    SUBGOAL_THEN
     `open_in top (UNIONS {(oo:num->A->bool) j INTER V j | j IN (:num)})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV]
       THEN
      GEN_TAC THEN MATCH_MP_TAC OPEN_IN_INTER THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->bool) SUBSET topspace top` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->bool) SUBSET UNIONS {(oo:num->A->bool) j INTER V j | j IN (:num)}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_INTER] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "Vcov" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "oo" (MP_TAC o SPEC `j:num`) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `UNIONS {(oo:num->A->bool) j INTER V j | j IN (:num)} SUBSET
      s UNION UNIONS {(((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s
        INTER V j)) | j IN (:num)}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_UNION;
                  IN_INTER; IN_DIFF] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `UNIONS {(oo:num->A->bool) j INTER V j | j IN (:num)} IN
      measure_sets (density_measure (m:A measure_space) f)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "bor" MATCH_MP_TAC THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `s UNION UNIONS {(((oo:num->A->bool) j INTER (V:num->A->bool)
      j) DIFF (s INTER V j)) | j IN (:num)} IN measure_finite (density_measure
        (m:A measure_space) f)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_UNION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `s UNION UNIONS {(((oo:num->A->bool) j INTER (V:num->A->bool)
        j) DIFF (s INTER V j)) | j IN (:num)}` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `measure_value (density_measure (m:A measure_space) f) (s UNION
      UNIONS {(((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s INTER V
        j)) | j IN (:num)})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `measure_value (density_measure (m:A measure_space) f) s +
                measure_value (density_measure (m:A measure_space) f) (UNIONS
                  {(((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s
                    INTER V j)) | j IN (:num)})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_VALUE_SUBADDITIVE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_ARITH
       `!a l e x:real. a <= l /\ l <= e / &2 /\ &0 < e ==> x + a < x + e`)
      THEN EXISTS_TAC `real_infsum (from 0) (\j. measure_value
        (density_measure (m:A measure_space) f)
                         (((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF
                           (s INTER V j)))` THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`u:A->bool`; `b:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`top:A topology`; `u:A->bool`]
      OPEN_IN_COMPACT_EXHAUSTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `kk:num->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!n. (kk:num->A->bool) n SUBSET u` ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`density_measure (m:A measure_space) f`;
      `kk:num->A->bool`] MEASURE_INCREASING_UNIONS) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
    ASM_CASES_TAC `(u:A->bool) IN measure_finite (density_measure m f)` THEN
    ASM_REWRITE_TAC[] THENL
     [DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN `b < measure_value (density_measure (m:A measure_space) f)
        u`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
      DISCH_THEN(MP_TAC o SPEC
        `measure_value (density_measure (m:A measure_space) f) u - b`) THEN
      ASM_REWRITE_TAC[REAL_SUB_LT] THEN
      DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
      REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
      EXISTS_TAC `(kk:num->A->bool) N` THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN
      SUBGOAL_THEN
       `~(?b. !n. measure_value (density_measure (m:A measure_space) f)
                    ((kk:num->A->bool) n) <= b)`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[NOT_EXISTS_THM; NOT_FORALL_THM; REAL_NOT_LE] THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num` o SPEC `b:real`) THEN
      EXISTS_TAC `(kk:num->A->bool) N` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* General: for a Haar measure m and mutually inverse automorphisms f, g     *)
(* that are homeomorphisms (second countable space), g scales the            *)
(* measure of every subset by inv(haar_modulus f) (promoted copy of the      *)
(* local HU_TF_HMG of FLT/tatelocal_mulhaar.ml; original TF_HMG of           *)
(* FLT/tatelocal_fourier.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_AUTOMORPHISM_INVERSE_IMAGE_SCALE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A) (g:A->A).
      haar_measure G top m /\ second_countable top /\
      group_automorphism G f /\ homeomorphic_map (top,top) f /\
      group_automorphism G g /\ homeomorphic_map (top,top) g /\
      (!x. x IN group_carrier G ==> f(g x) = x /\ g(f x) = x)
      ==> &0 < haar_modulus G top f /\
          topspace top = group_carrier G /\
          measure_carrier m = group_carrier G /\
          (!x. x IN group_carrier G
               ==> f x IN group_carrier G /\ g x IN group_carrier G) /\
          !t. t SUBSET group_carrier G
              ==> (IMAGE g t IN measure_sets m <=> t IN measure_sets m) /\
                  (IMAGE g t IN measure_finite m <=>
                   t IN measure_finite m) /\
                  measure_value m (IMAGE g t) =
                  inv(haar_modulus G top f) * measure_value m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure; topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure; radon_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> f x IN group_carrier G /\
                                   g x IN group_carrier G`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (f:A->A) (topspace top) SUBSET topspace top /\
      IMAGE (g:A->A) (topspace top) SUBSET topspace top`
    MP_TAC THENL
     [ASM_MESON_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP;
                    CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE];
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `f:A->A`] HAAR_MODULUS) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `g:A->A`] HAAR_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = haar_modulus (G:A group) top f` THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->A) (IMAGE g t) = t` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  ASM_CASES_TAC `(t:A->bool) IN measure_sets m` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (g:A->A) t`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun tm -> UNDISCH_TAC tm)
     [`measure_value m (t:A->bool) =
       c * haar_modulus (G:A group) top g * measure_value m t`;
      `&0 < (c:real)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(IMAGE (g:A->A) t IN measure_sets m)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (g:A->A) t`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(IMAGE (g:A->A) t IN measure_finite m) /\ ~(t IN measure_finite m)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE; REAL_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* General: under the same hypotheses the pushforward of m by f is the       *)
(* scaled measure inv(haar_modulus f) m (promoted copy of the local          *)
(* HU_TF_PUSH of FLT/tatelocal_mulhaar.ml; original TF_PUSH of               *)
(* FLT/tatelocal_fourier.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PUSHFORWARD_AUTOMORPHISM_SCALE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A) (g:A->A).
      haar_measure G top m /\ second_countable top /\
      group_automorphism G f /\ homeomorphic_map (top,top) f /\
      group_automorphism G g /\ homeomorphic_map (top,top) g /\
      (!x. x IN group_carrier G ==> f(g x) = x /\ g(f x) = x)
      ==> pushforward_measure f (group_carrier G) m =
          measure_scale (inv(haar_modulus G top f)) m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
      HAAR_MEASURE_AUTOMORPHISM_INVERSE_IMAGE_SCALE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IMP_CONJ]) THEN
  MP_TAC(ISPECL [`f:A->A`; `group_carrier G:A->bool`; `m:A measure_space`]
    PUSHFORWARD_MEASURE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`inv(haar_modulus (G:A group) top f)`; `m:A measure_space`]
    MEASURE_SCALE_COMPONENTS) THEN
  ASM_SIMP_TAC[REAL_LT_INV] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:A->bool. t SUBSET group_carrier G
                ==> {x | x IN group_carrier G /\ f x IN t} = IMAGE g t`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SPACE_EQ THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    REWRITE_TAC[ISPEC `measure_sets (m:A measure_space)` (GSYM IN)] THEN
    X_GEN_TAC `t:A->bool` THEN
    ASM_CASES_TAC `(t:A->bool) SUBSET group_carrier G` THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    REWRITE_TAC[ISPEC `measure_finite (m:A measure_space)` (GSYM IN)] THEN
    X_GEN_TAC `t:A->bool` THEN
    ASM_CASES_TAC `(t:A->bool) SUBSET group_carrier G` THEN
    ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; MEASURE_FINITE_IMP_SETS];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:A->bool` THEN
    ASM_CASES_TAC `(t:A->bool) SUBSET group_carrier G` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~((t:A->bool) IN measure_finite m)`
     (fun th -> SIMP_TAC[th; MEASURE_VALUE_NOT_FINITE; REAL_MUL_RZERO]) THEN
    ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; MEASURE_FINITE_IMP_SETS]]);;

(* ------------------------------------------------------------------------- *)
(* General: scaling a measure by c > 0 keeps measurability and               *)
(* integrability and multiplies real integrals by c (promoted copy of the    *)
(* local HU_SC of FLT/tatelocal_mulhaar.ml; original TF_SC of                *)
(* FLT/tatelocal_fourier.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let MEASURE_SCALE_MEASURABLE_INTEGRAL =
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
    let integral_th = prove
     (`!(m:A measure_space) (f:A->real) (c:real).
      &0 < c
      ==> measure_real_integral (measure_scale c m) f =
          c * measure_real_integral m f`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `measure_real_integrable (m:A measure_space) (f:A->real)`
    THENL [ALL_TAC;
           ASM_SIMP_TAC[measure_real_integral; INT; REAL_MUL_RZERO]] THEN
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
    ASM_SIMP_TAC[REAL_SUB_LDISTRIB; REAL_LE_MAX; REAL_LE_REFL]) in
    prove
     (`!(m:A measure_space) (c:real).
          &0 < c
          ==> (!g:A->real^1.
                 measure_measurable (measure_scale c m) g <=>
                 measure_measurable m g) /\
              (!f:A->real.
                 (measure_real_integrable (measure_scale c m) f <=>
                  measure_real_integrable m f) /\
                 measure_real_integral (measure_scale c m) f =
                 c * measure_real_integral m f)`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[INT; integral_th; measure_measurable;
                   MEASURE_SCALE_COMPONENTS]);;

(* ------------------------------------------------------------------------- *)
(* General: if f pushes m forward to c m and g o f = c g on an invariant     *)
(* measurable set e, the integrals of g times the indicators of              *)
(* {x IN e | f x IN t} and of t agree for t SUBSET e (promoted copy of       *)
(* the local HU_PUSH_KEY of FLT/tatelocal_mulhaar.ml).                       *)
(* ------------------------------------------------------------------------- *)

let PUSHFORWARD_SCALE_INDICATOR_INTEGRAL_INVARIANT = prove
 (`!(m:B measure_space) (f:B->B) (h:B->B) (e:B->bool) (g:B->real) (c:real).
     pushforward_measure f (measure_carrier m) m = measure_scale c m /\
     &0 < c /\
     (!x. x IN measure_carrier m
          ==> f x IN measure_carrier m /\ h x IN measure_carrier m /\
              f(h x) = x /\ h(f x) = x) /\
     e IN measure_sets m /\
     (!x. x IN e ==> f x IN e /\ h x IN e) /\
     (!x. x IN e ==> &0 < g x /\ g(f x) = c * g x)
     ==> !t. t SUBSET e
             ==> ({x | x IN e /\ f x IN t} IN measure_sets m <=>
                  t IN measure_sets m) /\
                 (measure_real_integrable m
                   (\x. if x IN {x | x IN e /\ f x IN t} then g x else &0) <=>
                  measure_real_integrable m
                    (\x. if x IN t then g x else &0)) /\
                 measure_real_integral m
                   (\x. if x IN {x | x IN e /\ f x IN t} then g x else &0) =
                 measure_real_integral m (\x. if x IN t then g x else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET measure_carrier m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ (f:B->B) x IN t} =
    {x | x IN e /\ f x IN t}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN measure_sets m <=>
        s SUBSET measure_carrier m /\
        {x | x IN measure_carrier m /\ (f:B->B) x IN s} IN measure_sets m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:B->B`; `measure_carrier(m:B measure_space)`;
                   `m:B measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN STRIP_TAC THEN GEN_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(t:B->bool) SUBSET measure_carrier m`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[SUBSET_TRANS]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:B->real.
      (measure_real_integrable m (\x. c * k x) <=>
       measure_real_integrable m k) /\
      measure_real_integral m (\x. c * k x) = c * measure_real_integral m k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_CASES_TAC `measure_real_integrable m (k:B->real)` THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN
    SUBGOAL_THEN `~measure_real_integrable m (\x. c * (k:B->real) x)`
    ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `inv c:real` o
        MATCH_MP MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
                   REAL_MUL_LID; ETA_AX];
      ASM_REWRITE_TAC[measure_real_integral; REAL_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B->B`; `measure_carrier(m:B measure_space)`;
                 `m:B measure_space`;
                 `\x:B. if x IN t then (g:B->real) x else &0`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_SCALE_MEASURABLE_INTEGRAL] THEN
  MP_TAC(ISPECL [`m:B measure_space`;
                 `(\x:B. if x IN t then (g:B->real) x else &0) o (f:B->B)`;
                 `\x:B. c * (if x IN {x | x IN e /\ (f:B->B) x IN t}
                             then (g:B->real) x else &0)`]
    MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(f:B->B) x IN t` THEN ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
    SUBGOAL_THEN `(x:B) IN e` (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[REAL_EQ_MUL_LCANCEL; REAL_LT_IMP_NZ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General: under the same hypotheses with g > 0 measurable on e, the        *)
(* density measure of m restricted to e with density g is invariant under    *)
(* f (promoted copy of the local HU_DENS_PUSH of                             *)
(* FLT/tatelocal_mulhaar.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let PUSHFORWARD_DENSITY_RESTRICT_INVARIANT = prove
 (`!(m:B measure_space) (f:B->B) (h:B->B) (e:B->bool) (g:B->real) (c:real).
  pushforward_measure f (measure_carrier m) m = measure_scale c m /\ &0 < c /\
  (!x. x IN measure_carrier m
       ==> f x IN measure_carrier m /\ h x IN measure_carrier m /\
           f(h x) = x /\ h(f x) = x) /\
  e IN measure_sets m /\
  (!x. x IN e ==> f x IN e /\ h x IN e) /\
  (!x. x IN e ==> &0 < g x /\ g(f x) = c * g x) /\
  measure_measurable (restrict_measure m e) (lift o g)
  ==> pushforward_measure f e (density_measure (restrict_measure m e) g) =
      density_measure (restrict_measure m e) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:B measure_space`; `f:B->B`; `h:B->B`; `e:B->bool`;
                 `g:B->real`; `c:real`]
                    PUSHFORWARD_SCALE_INDICATOR_INTEGRAL_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. s IN measure_sets m /\ s SUBSET e
        ==> (measure_real_integrable
              (restrict_measure (restrict_measure m e) s) (g:B->real) <=>
             measure_real_integrable m (\x. if x IN s then g x else &0)) /\
            measure_real_integral
              (restrict_measure (restrict_measure m e) s) g =
            measure_real_integral m (\x. if x IN s then g x else &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:B->bool) IN measure_sets (restrict_measure m e)`
    ASSUME_TAC THENL
    [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    SUBGOAL_THEN
     `(\x:B. if x IN e then (if x IN s then (g:B->real) x else &0) else &0) =
      (\x. if x IN s then g x else &0)`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN s` THEN ASM_REWRITE_TAC[COND_ID] THEN
    SUBGOAL_THEN `(x:B) IN e` (fun th -> REWRITE_TAC[th]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:B measure_space`; `e:B->bool`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`restrict_measure m (e:B->bool)`; `g:B->real`]
    DENSITY_MEASURE_POS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:B->B`; `e:B->bool`;
                 `density_measure (restrict_measure m e) (g:B->real)`]
    PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC MEASURE_SPACE_EQ THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; FUN_EQ_THM; IN_ELIM_THM] THEN
  SUBGOAL_THEN `!t. {x | x IN e /\ (f:B->B) x IN t} SUBSET e` ASSUME_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `t:B->bool` THEN
  ASM_CASES_TAC `(t:B->bool) SUBSET e` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(t:B->bool) SUBSET e`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(t:B->bool) IN measure_sets m` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Helper: an additive Haar measure mi on the infinite adeles gives the      *)
(* Haar measure dz / |z| on the infinite ideles: the density measure of mi   *)
(* restricted to the units with density inv(infinite_idele_norm k z).        *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_INFINITE_IDELE_DENSITY =
  let AUT = prove
   (`!r:A ring a. ring_unit r a
       ==> group_automorphism (ring_additive_group r) (ring_mul r a)`,
    (* Library/ring_groups.ml *)
    ACCEPT_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM) in
  let HOMEO = prove
   (`!(r:A ring) top a.
          topological_ring r top /\ ring_unit r a
          ==> homeomorphic_map (top,top) (ring_mul r a)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN ASM_REWRITE_TAC[]
          THEN
      REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
      ALL_TAC] THEN
    REWRITE_TAC[homeomorphic_maps] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                 RING_MUL_LID]) in
  let INVL = prove
   (`!(k:A ring) (mi:((A->complex)->complex)measure_space).
       number_field k /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi /\
       {z | ring_unit (infinite_adele_ring k) z} IN measure_sets mi /\
       measure_measurable
         (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
         (lift o (\z. inv(infinite_idele_norm k z)))
       ==> left_invariant_measure (unit_group(infinite_adele_ring k))
             (density_measure
               (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
               (\z. inv(infinite_idele_norm k z)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier(restrict_measure mi
        {z:(A->complex)->complex | ring_unit (infinite_adele_ring k) z}) =
      {z:(A->complex)->complex | ring_unit (infinite_adele_ring k) z}`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:(A->complex)->complex.
        ring_unit (infinite_adele_ring k) z
        ==> &0 < inv(infinite_idele_norm k z)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_INV_EQ; INFINITE_IDELE_NORM_POS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_carrier(density_measure
        (restrict_measure mi
          {z:(A->complex)->complex | ring_unit (infinite_adele_ring k) z})
        (\z. inv(infinite_idele_norm k z))) =
      {z:(A->complex)->complex | ring_unit (infinite_adele_ring k) z}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`restrict_measure mi
          {z:(A->complex)->complex | ring_unit (infinite_adele_ring k) z}`;
        `\z:(A->complex)->complex. inv(infinite_idele_norm k z)`]
        DENSITY_MEASURE_POS) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_carrier (mi:((A->complex)->complex)measure_space) =
      ring_carrier (infinite_adele_ring k)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[haar_measure; radon_measure; topological_group;
                    RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[left_invariant_measure; UNIT_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `a:(A->complex)->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a:(A->complex)->complex) IN ring_carrier (infinite_adele_ring k) /\
      ring_inv (infinite_adele_ring k) a IN
      ring_carrier (infinite_adele_ring k) /\
      ring_mul (infinite_adele_ring k) (ring_inv (infinite_adele_ring k) a) a =
      ring_1 (infinite_adele_ring k) /\
      ring_mul (infinite_adele_ring k) a (ring_inv (infinite_adele_ring k) a) =
      ring_1 (infinite_adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_unit; RING_INV; RING_MUL_LINV; RING_MUL_RINV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:(A->complex)->complex.
        x IN ring_carrier (infinite_adele_ring k)
        ==> ring_mul (infinite_adele_ring k) a
             (ring_mul (infinite_adele_ring k)
               (ring_inv (infinite_adele_ring k) a) x) = x /\
            ring_mul (infinite_adele_ring k)
             (ring_inv (infinite_adele_ring k) a)
             (ring_mul (infinite_adele_ring k) a x) = x`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]; ALL_TAC] THEN
    MATCH_MP_TAC PUSHFORWARD_DENSITY_RESTRICT_INVARIANT THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul (infinite_adele_ring k)
        (ring_inv (infinite_adele_ring k) (a:(A->complex)->complex))`;
      `inv(infinite_idele_norm k (a:(A->complex)->complex))`] THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`ring_additive_group(infinite_adele_ring (k:A ring))`;
        `infinite_adele_topology (k:A ring)`;
        `mi:((A->complex)->complex)measure_space`;
        `ring_mul (infinite_adele_ring k) (a:(A->complex)->complex)`;
        `ring_mul (infinite_adele_ring k)
          (ring_inv (infinite_adele_ring k) (a:(A->complex)->complex))`]
        HAAR_MEASURE_PUSHFORWARD_AUTOMORPHISM_SCALE) THEN
      ASM_SIMP_TAC[AUT; HOMEO; RING_UNIT_INV; RING_ADDITIVE_GROUP;
                   TOPOLOGICAL_RING_INFINITE_ADELE_RING;
                   SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                   HAAR_MODULUS_INFINITE_ADELE_MUL];
      ASM_SIMP_TAC[REAL_LT_INV_EQ; INFINITE_IDELE_NORM_POS];
      ASM_SIMP_TAC[RING_MUL];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:(A->complex)->complex` THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_SIMP_TAC[INFINITE_IDELE_NORM_MUL; REAL_INV_MUL]];
      ASM_REWRITE_TAC[]]) in
  prove
   (`!(k:A ring) (mi:((A->complex)->complex)measure_space).
       number_field k /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi
       ==> haar_measure (unit_group(infinite_adele_ring k))
             (infinite_idele_topology k)
             (density_measure
               (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
               (\z. inv(infinite_idele_norm k z)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `U = {z:(A->complex)->complex |
                     ring_unit (infinite_adele_ring k) z}` THEN
    ABBREV_TAC `h = \z:(A->complex)->complex. inv(infinite_idele_norm k z)`
        THEN
    SUBGOAL_THEN `radon_measure (infinite_adele_topology k)
                   (mi:((A->complex)->complex)measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `open_in (infinite_adele_topology k)
                   (U:((A->complex)->complex)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN ASM_SIMP_TAC[OPEN_IN_INFINITE_IDELES]; ALL_TAC] THEN
    SUBGOAL_THEN `(U:((A->complex)->complex)->bool) IN measure_sets mi`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[radon_measure; OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
    SUBGOAL_THEN `topspace (infinite_idele_topology k) =
                  (U:((A->complex)->complex)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY];
      ALL_TAC] THEN
    SUBGOAL_THEN `radon_measure (infinite_idele_topology k)
                   (restrict_measure mi (U:((A->complex)->complex)->bool))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `infinite_idele_topology k =
                    subtopology (infinite_adele_topology k)
                      (U:((A->complex)->complex)->bool)` SUBST1_TAC THENL
       [REWRITE_TAC[infinite_idele_topology] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC RADON_MEASURE_RESTRICT_OPEN_IN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (infinite_idele_topology k,euclideanreal)
        (h:((A->complex)->complex)->real) /\
      (!z. z IN topspace (infinite_idele_topology k) ==> &0 < h z)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY;
                                     IN_ELIM_THM] THEN
      UNDISCH_TAC `number_field (k:A ring)` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_IDELE_NORM; ETA_AX;
                     TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM;
                     INFINITE_IDELE_NORM_POS; REAL_LT_IMP_NZ];
        ASM_SIMP_TAC[REAL_LT_INV_EQ; INFINITE_IDELE_NORM_POS]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_measurable
        (restrict_measure mi (U:((A->complex)->complex)->bool)) (lift o h)`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_measurable] THEN
      SUBGOAL_THEN
       `measure_carrier
          (restrict_measure mi (U:((A->complex)->complex)->bool)) =
        topspace (infinite_idele_topology k)`
      SUBST1_TAC THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
      X_GEN_TAC `w:real^1->bool` THEN DISCH_TAC THEN
      UNDISCH_TAC `radon_measure (infinite_idele_topology k)
                   (restrict_measure mi (U:((A->complex)->complex)->bool))`
                    THEN
      REWRITE_TAC[radon_measure] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclidean:(real^1)topology` THEN
      ASM_REWRITE_TAC[GSYM OPEN_IN; ETA_AX; GSYM CONTINUOUS_MAP_EQ_LIFT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `radon_measure (infinite_idele_topology k)
        (density_measure
          (restrict_measure mi (U:((A->complex)->complex)->bool)) h)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RADON_MEASURE_DENSITY_CONTINUOUS_POS THEN
      ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_INFINITE_IDELE_TOPOLOGY;
                   HAUSDORFF_SPACE_INFINITE_IDELE_TOPOLOGY;
                   SECOND_COUNTABLE_INFINITE_IDELE_TOPOLOGY];
      ALL_TAC] THEN
    REWRITE_TAC[haar_measure; TOPOLOGICAL_GROUP_INFINITE_IDELES] THEN
    ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_INFINITE_IDELE_TOPOLOGY;
                 HAUSDORFF_SPACE_INFINITE_IDELE_TOPOLOGY] THEN
    REWRITE_TAC[UNIT_GROUP] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `{z:(A->complex)->complex |
                    ring_unit (infinite_adele_ring k) z} = U` THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      UNDISCH_TAC `(\z:(A->complex)->complex.
                      inv(infinite_idele_norm k z)) = h` THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      MATCH_MP_TAC INVL THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`restrict_measure mi (U:((A->complex)->complex)->bool)`;
        `h:((A->complex)->complex)->real`;
        `U:((A->complex)->complex)->bool`] MEASURE_NULL_DENSITY_POS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[MEASURE_NULL_RESTRICT; SUBSET_REFL] THEN
      MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
      MAP_EVERY EXISTS_TAC
       [`ring_additive_group(infinite_adele_ring (k:A ring))`;
        `infinite_adele_topology (k:A ring)`] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "U" THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `ring_1 (infinite_adele_ring (k:A ring))` THEN
      REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM;
                  RING_UNIT_1]]);;

(* ------------------------------------------------------------------------- *)
(* General: two measures with the same Borel sets that differ by a factor    *)
(* a > 0 on them give real integrals of nonnegative g with Borel level       *)
(* sets that differ by a (modified copy of                                   *)
(* MEASURE_REAL_INTEGRAL_BOREL_SCALED_MEASURE, FLT/adele_glhaar.ml:          *)
(* Borel level sets instead of a Borel measurable g).                        *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_LEVEL_SCALED_MEASURE_NONNEG =
  let RIC = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
        MATCH_MP REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in
  prove
 (`!(top:A topology) (m:A measure_space) (m':A measure_space) (a:real)
    (g:A->real).
     &0 < a /\ measure_carrier m = topspace top /\
     measure_carrier m' = topspace top /\
     (!s. borel_in top s
          ==> s IN measure_sets m /\ s IN measure_sets m' /\
              (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     (!t. borel_in top {x | x IN topspace top /\ t < g x}) /\
     (!x. x IN topspace top ==> &0 <= g x)
     ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
         measure_real_integral m' g = a * measure_real_integral m g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rel")
    STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. {x | x IN topspace top /\ t < (g:A->real) x} IN measure_sets m /\
        {x | x IN topspace top /\ t < g x} IN measure_sets m' /\
        ({x | x IN topspace top /\ t < g x} IN measure_finite m' <=>
         {x | x IN topspace top /\ t < g x} IN measure_finite m) /\
        measure_value m' {x | x IN topspace top /\ t < g x} =
        a * measure_value m {x | x IN topspace top /\ t < g x}`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "rel" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable m (lift o (g:A->real)) /\
    measure_measurable m' (lift o g) /\
    (!x. x IN measure_carrier m ==> &0 <= g x) /\
    (!x. x IN measure_carrier m' ==> &0 <= g x)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m' (g:A->real) <=> measure_real_integrable m g`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RIC];
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `measure_real_integrable m (g:A->real)` THENL
   [ALL_TAC;
    ONCE_REWRITE_TAC[measure_real_integral] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
  SUBGOAL_THEN `measure_real_integrable m' (g:A->real)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General: the same for any Borel measurable real g (positive and           *)
(* negative parts).                                                          *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_BOREL_SCALED_MEASURE_SIGNED = prove
 (`!(top:A topology) (m:A measure_space) (m':A measure_space) (a:real)
    (g:A->real).
     &0 < a /\ measure_carrier m = topspace top /\
     measure_carrier m' = topspace top /\
     (!s. borel_in top s
          ==> s IN measure_sets m /\ s IN measure_sets m' /\
              (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     borel_measurable_map (top,euclidean) (lift o g)
     ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
         measure_real_integral m' g = a * measure_real_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:real. borel_in top {x:A | x IN topspace top /\ t < (g:A->real) x} /\
             borel_in top {x:A | x IN topspace top /\ g x < t}`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    UNDISCH_TAC `borel_measurable_map (top,euclidean) (lift o (g:A->real))`
        THEN
    REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `{y:real^1 | t < drop y}`) THEN
      REWRITE_TAC[o_THM; IN_ELIM_THM; LIFT_DROP; GSYM OPEN_IN] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      FIRST_X_ASSUM(MP_TAC o SPEC `{y:real^1 | drop y < t}`) THEN
      REWRITE_TAC[o_THM; IN_ELIM_THM; LIFT_DROP; GSYM OPEN_IN] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[drop; OPEN_HALFSPACE_COMPONENT_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real.
      borel_in top {x:A | x IN topspace top /\ t < max ((g:A->real) x) (&0)} /\
      borel_in top {x:A | x IN topspace top /\ t < max (--(g x)) (&0)}`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `(t:real) < &0` THENL
     [SUBGOAL_THEN
       `{x:A | x IN topspace top /\ (t:real) < max ((g:A->real) x) (&0)} =
        topspace top /\
        {x:A | x IN topspace top /\ t < max (--(g x)) (&0)} = topspace top`
       (fun th -> REWRITE_TAC[th; BOREL_IN_TOPSPACE]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      CONJ_TAC THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN topspace top` THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN
       `{x:A | x IN topspace top /\ (t:real) < max ((g:A->real) x) (&0)} =
        {x | x IN topspace top /\ t < g x} /\
        {x:A | x IN topspace top /\ t < max (--(g x)) (&0)} =
        {x | x IN topspace top /\ g x < --t}`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      CONJ_TAC THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN topspace top` THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `m':A measure_space`;
                 `a:real`; `\x:A. max ((g:A->real) x) (&0)`]
    MEASURE_REAL_INTEGRAL_LEVEL_SCALED_MEASURE_NONNEG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `m':A measure_space`;
                 `a:real`; `\x:A. max (--((g:A->real) x)) (&0)`]
    MEASURE_REAL_INTEGRAL_LEVEL_SCALED_MEASURE_NONNEG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!mm:A measure_space.
      measure_real_integrable mm g <=>
      measure_real_integrable mm (\x. max (g x) (&0)) /\
      measure_real_integrable mm (\x. max (--(g x)) (&0))`
  (LABEL_TAC "iff") THENL
   [GEN_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG) THEN
      SIMP_TAC[];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`mm:A measure_space`; `\x:A. max ((g:A->real) x) (&0)`;
                     `\x:A. max (--((g:A->real) x)) (&0)`]
        MEASURE_REAL_INTEGRAL_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(\x:A. max ((g:A->real) x) (&0) - max (--(g x)) (&0)) = g`
       SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!mm:A measure_space.
      measure_real_integral mm g =
      if measure_real_integrable mm g
      then measure_real_integral mm (\x. max (g x) (&0)) -
           measure_real_integral mm (\x. max (--(g x)) (&0))
      else &0`
  (LABEL_TAC "int") THENL
   [GEN_TAC THEN COND_CASES_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG) THEN
      SIMP_TAC[];
      ASM_REWRITE_TAC[measure_real_integral]];
    ALL_TAC] THEN
  USE_THEN "int" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "iff" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* There is C > 0 such that for every Borel g on the infinite ideles, a ->   *)
(* g(infinite part of a) is integrable for the S-part measure at the empty   *)
(* set iff z -> g z / |z| is integrable for the additive Haar measure mi on  *)
(* the infinite adeles, with integral C times that integral (local copy of   *)
(* MEASURE_REAL_INTEGRAL_DENSITY_POS of FLT/archorbsplit.ml).                *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY =
  let UCROSS = prove
   (`!(k:A ring) S.
       unit_ideles_outside k S =
       topspace(infinite_idele_topology k) CROSS
       finite_unit_ideles_outside (ring_of_integers k) S`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; unit_ideles_outside;
                IN_ELIM_THM; TOPSPACE_INFINITE_IDELE_TOPOLOGY; adele_ring;
                RING_UNIT_PROD_RING; FST; SND] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[finite_unit_ideles_outside; IN_ELIM_THM]
        THEN
    CONV_TAC TAUT) in
  let F0NE = prove
   (`!k:A ring.
       number_field k
       ==> ~(finite_unit_ideles_outside (ring_of_integers k) {} = {})`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `{}:(A->bool)->bool`]
      UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; UNIT_GROUP; UCROSS; adele_ring; PROD_RING;
                    IN_CROSS; NOT_IN_EMPTY]) in
  let NZ = prove
   (`!(k:A ring) z.
       number_field k /\ z IN ring_carrier(infinite_adele_ring k) /\
       ~ring_unit (infinite_adele_ring k) z
       ==> infinite_idele_norm k z = &0`,
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; infinite_idele_norm] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[PRODUCT_EQ_0; FINITE_COMPLEX_EMBEDDINGS; COMPLEX_NORM_ZERO]
        THEN
    ASM_MESON_TAC[]) in
  let MUF = prove
   (`!(k:A ring) (mi:((A->complex)->complex)measure_space).
       number_field k /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi
       ==> {z | ring_unit (infinite_adele_ring k) z} IN measure_sets mi /\
           measure_measurable
             (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
             (lift o (\z. inv(infinite_idele_norm k z)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ABBREV_TAC `U = {z:(A->complex)->complex | ring_unit
          (infinite_adele_ring k) z}` THEN
      ABBREV_TAC `h = \z:(A->complex)->complex. inv(infinite_idele_norm k z)`
          THEN
      SUBGOAL_THEN `radon_measure (infinite_adele_topology k)
                     (mi:((A->complex)->complex)measure_space)`
      ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
      SUBGOAL_THEN `open_in (infinite_adele_topology k)
                     (U:((A->complex)->complex)->bool)` ASSUME_TAC THENL
       [EXPAND_TAC "U" THEN ASM_SIMP_TAC[OPEN_IN_INFINITE_IDELES]; ALL_TAC]
           THEN
      SUBGOAL_THEN `(U:((A->complex)->complex)->bool) IN measure_sets mi`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[radon_measure; OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
      SUBGOAL_THEN `topspace (infinite_idele_topology k) =
                    (U:((A->complex)->complex)->bool)` ASSUME_TAC THENL
       [EXPAND_TAC "U" THEN REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY];
        ALL_TAC] THEN
      SUBGOAL_THEN `radon_measure (infinite_idele_topology k)
                     (restrict_measure mi (U:((A->complex)->complex)->bool))`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `infinite_idele_topology k =
                      subtopology (infinite_adele_topology k)
                        (U:((A->complex)->complex)->bool)` SUBST1_TAC THENL
         [REWRITE_TAC[infinite_idele_topology] THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC RADON_MEASURE_RESTRICT_OPEN_IN THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `continuous_map (infinite_idele_topology k,euclideanreal)
          (h:((A->complex)->complex)->real) /\
        (!z. z IN topspace (infinite_idele_topology k) ==> &0 < h z)`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "h" THEN REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY;
                                       IN_ELIM_THM] THEN
        UNDISCH_TAC `number_field (k:A ring)` THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN
          ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_IDELE_NORM; ETA_AX;
                       TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM;
                       INFINITE_IDELE_NORM_POS; REAL_LT_IMP_NZ];
          ASM_SIMP_TAC[REAL_LT_INV_EQ; INFINITE_IDELE_NORM_POS]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_measurable
          (restrict_measure mi (U:((A->complex)->complex)->bool)) (lift o h)`
      ASSUME_TAC THENL
       [REWRITE_TAC[measure_measurable] THEN
        SUBGOAL_THEN
         `measure_carrier
            (restrict_measure mi (U:((A->complex)->complex)->bool)) =
          topspace (infinite_idele_topology k)`
        SUBST1_TAC THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
        X_GEN_TAC `w:real^1->bool` THEN DISCH_TAC THEN
        UNDISCH_TAC `radon_measure (infinite_idele_topology k)
                     (restrict_measure mi (U:((A->complex)->complex)->bool))`
                    THEN
        REWRITE_TAC[radon_measure] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
        MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
        MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `euclidean:(real^1)topology` THEN
        ASM_REWRITE_TAC[GSYM OPEN_IN; ETA_AX; GSYM CONTINUOUS_MAP_EQ_LIFT];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[]) in
  let DENSPOS =
    let ZT_MMUL = prove
     (`!(m:A measure_space) (u:A->real) (g:A->real).
            measure_measurable m (lift o u) /\ measure_measurable m (lift o g)
            ==> measure_measurable m (lift o (\x. u x * g x))`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `lift o (\x:A. (u:A->real) x * (g:A->real) x) =
        (\p:real^(1,1)finite_sum. drop(fstcart p) % sndcart p) o
        (\x. pastecart ((lift o u) x) ((lift o g) x))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART;
                    LIFT_DROP; LIFT_CMUL];
        ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN ASM_REWRITE_TAC[ETA_AX];
        GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MUL THEN
        REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
        SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]]) in
    let ZT_MINV = prove
     (`!(m:A measure_space) (g:A->real).
            measure_measurable m (lift o g) /\
            (!x. x IN measure_carrier m ==> &0 < g x)
            ==> measure_measurable m (lift o (\x. inv(g x)))`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
      X_GEN_TAC `t:real^1->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o
        SPEC `{y:real^1 | y IN {z:real^1 | &0 < drop z} /\ lift(inv(drop y)) IN
          t}` o
        REWRITE_RULE[measure_measurable]) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [SUBGOAL_THEN `(\y:real^1. lift(inv(drop y))) = lift o inv o drop`
          SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
          MATCH_MP_TAC CONTINUOUS_ON_INV THEN
          REWRITE_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_ID; IN_ELIM_THM] THEN
          MESON_TAC[REAL_LT_IMP_NZ];
          REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM; LIFT_DROP] THEN
        ASM_MESON_TAC[]]) in
    let ZT_MEQ = prove
     (`!(m:A measure_space) (g:A->real) (u:A->real).
            measure_measurable m (lift o g) /\
            (!x. x IN measure_carrier m ==> &0 < g x)
            ==> (measure_measurable m (lift o (\x. u x * g x)) <=>
                 measure_measurable m (lift o u))`,
      REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
        EXISTS_TAC `lift o (\x:A. ((u:A->real) x * (g:A->real) x) * inv(g x))`
          THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC ZT_MMUL THEN ASM_SIMP_TAC[ZT_MINV];
          REWRITE_TAC[o_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
          SUBGOAL_THEN `&0 < (g:A->real) x` ASSUME_TAC THENL
           [ASM_MESON_TAC[]; ALL_TAC] THEN
          AP_TERM_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
          ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_RID]];
        MATCH_MP_TAC ZT_MMUL THEN ASM_REWRITE_TAC[]]) in
    prove
     (`!(m:A measure_space) (g:A->real) (u:A->real).
            measure_measurable m (lift o g) /\
            (!x. x IN measure_carrier m ==> &0 < g x)
            ==> (measure_real_integrable (density_measure m g) u <=>
                 measure_real_integrable m (\x. u x * g x)) /\
                measure_real_integral (density_measure m g) u =
                measure_real_integral m (\x. u x * g x)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`] DENSITY_MEASURE_POS)
          THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!v:A->real. measure_measurable (density_measure m (g:A->real)) (lift o
         v) <=>
                    measure_measurable m (lift o v)`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[measure_measurable]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!v:A->real.
          measure_measurable m (lift o v) /\
          (!x. x IN measure_carrier m ==> &0 <= v x)
          ==> (measure_real_integrable (density_measure m (g:A->real)) v <=>
               measure_real_integrable m (\x. v x * g x)) /\
              measure_real_integral (density_measure m g) v =
              measure_real_integral m (\x. v x * g x)`
      (LABEL_TAC "dens") THENL
       [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_DENSITY
         THEN
        ASM_SMT_TAC[REAL_LT_IMP_LE];
        ALL_TAC] THEN
      ASM_CASES_TAC `measure_measurable m (lift o (u:A->real))` THENL
       [ALL_TAC;
        SUBGOAL_THEN
         `~measure_real_integrable (density_measure m (g:A->real))
             (u:A->real) /\
          ~measure_real_integrable m (\x. u x * g x)`
        STRIP_ASSUME_TAC THENL
         [ASM_MESON_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE; ZT_MEQ];
          ASM_REWRITE_TAC[measure_real_integral]]] THEN
      SUBGOAL_THEN
       `measure_real_integrable (density_measure m (g:A->real)) (u:A->real) <=>
        measure_real_integrable m (\x. u x * g x)`
      ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
        ASM_SIMP_TAC[ZT_MEQ] THEN
        USE_THEN "dens" (MP_TAC o SPEC `\x. abs((u:A->real) x)`) THEN
        ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS] THEN
        MP_TAC(ISPECL [`m:A measure_space`;
                       `\x. abs((u:A->real) x) * (g:A->real) x`;
                       `\x. abs((u:A->real) x * (g:A->real) x)`]
               MEASURE_REAL_INTEGRAL_EQ_ON) THEN
        ANTS_TAC THENL
         [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
          SUBGOAL_THEN `&0 < (g:A->real) x` MP_TAC THENL
           [ASM_SMT_TAC[]; ALL_TAC] THEN
          SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < (x:real) ==> abs x = x`];
          SIMP_TAC[]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `measure_real_integrable m (\x. (u:A->real) x * (g:A->real)
        x)`
      THENL [ALL_TAC; ASM_REWRITE_TAC[measure_real_integral]] THEN
      SUBGOAL_THEN `measure_real_integrable (density_measure m (g:A->real))
        (u:A->real)`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG)
          THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "dens" (MP_TAC o SPEC `\x. max ((u:A->real) x) (&0)`) THEN
      USE_THEN "dens" (MP_TAC o SPEC `\x. max (--((u:A->real) x)) (&0)`) THEN
      REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
                   MEASURE_MEASURABLE_REAL_CONST; REAL_LE_MAX; REAL_LE_REFL]
                    THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x. (u:A->real) x * (g:A->real) x`;
                     `\x. max ((u:A->real) x) (&0) * (g:A->real) x`;
                     `\x. max (--((u:A->real) x)) (&0) * (g:A->real) x`]
             MEASURE_REAL_INTEGRAL_DIFF_POS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_MESON_TAC[ZT_MEQ]; ASM_MESON_TAC[]; ASM_SMT_TAC[];
          X_GEN_TAC `x:A` THEN DISCH_TAC THEN
          SUBGOAL_THEN `&0 < (g:A->real) x` ASSUME_TAC THENL
           [ASM_SMT_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; GSYM REAL_SUB_RDISTRIB;
                       REAL_ARITH `&0 <= max (a:real) (&0)`;
                       REAL_ARITH `max (a:real) (&0) - max (--a) (&0) = a`]];
        SIMP_TAC[]]) in
  let FD = prove
   (`!(k:A ring) (m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))measure_space)
      (mi:((A->complex)->complex)measure_space).
       number_field k /\
       haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi
       ==> ?c. &0 < c /\
               !t. borel_in (infinite_idele_topology k) t
                   ==> {x | x IN unit_ideles_outside k {} /\ FST x IN t} IN
                       measure_sets
                         (restrict_measure m (unit_ideles_outside k {})) /\
                       ({x | x IN unit_ideles_outside k {} /\ FST x IN t} IN
                        measure_finite
                          (restrict_measure m (unit_ideles_outside k {})) <=>
                        t IN measure_finite
                          (density_measure
                            (restrict_measure mi
                              {z | ring_unit (infinite_adele_ring k) z})
                            (\z. inv(infinite_idele_norm k z)))) /\
                       measure_value
                         (restrict_measure m (unit_ideles_outside k {}))
                         {x | x IN unit_ideles_outside k {} /\ FST x IN t} =
                       c * measure_value
                             (density_measure
                               (restrict_measure mi
                                 {z | ring_unit (infinite_adele_ring k) z})
                               (\z. inv(infinite_idele_norm k z))) t`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(infinite_places (k:A ring) = {})` ASSUME_TAC THENL
     [REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?n (e:num->A->real).
        (!j. j <= n ==> e j IN infinite_places k) /\
        (!w. w IN infinite_places k ==> ?j. j <= n /\ e j = w) /\
        (!i j. i <= n /\ j <= n /\ e i = e j ==> i = j)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `infinite_places (k:A ring)` FINITE_INDEX_NUMSEG) THEN
      ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
      ABBREV_TAC `N = CARD(infinite_places (k:A ring))` THEN
      SUBGOAL_THEN `1 <= (N:num)` ASSUME_TAC THENL
       [EXPAND_TAC "N" THEN
        ASM_SIMP_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`; CARD_EQ_0;
                     FINITE_INFINITE_PLACES];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:num->A->real` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`(N:num) - 1`; `\j. (f:num->A->real)(j + 1)`] THEN
      ASM_REWRITE_TAC[IN_IMAGE; FORALL_IN_IMAGE; IN_NUMSEG] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXISTS_TAC `(j:num) + 1` THEN
        REWRITE_TAC[] THEN ASM_ARITH_TAC;
        REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`w:A->real`; `i:num`] THEN STRIP_TAC THEN
        EXISTS_TAC `(i:num) - 1` THEN
        ASM_SIMP_TAC[ARITH_RULE `1 <= (i:num) ==> i - 1 + 1 = i`] THEN
        ASM_ARITH_TAC;
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC(ARITH_RULE `(i:num) + 1 = j + 1 ==> i = j`) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_NUMSEG] THEN
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `e:num->A->real`]
      IDELE_LOG_NORMS_KERNEL_COMPACT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))->bool`
            STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `unit_ideles_outside (k:A ring) {} subgroup_of unit_group(adele_ring k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `open_in (idele_topology k) (unit_ideles_outside (k:A ring)
        {})`
    ASSUME_TAC THENL [ASM_SIMP_TAC[OPEN_IN_UNIT_IDELES_OUTSIDE]; ALL_TAC] THEN
    SUBGOAL_THEN `unit_ideles_outside (k:A ring) {} IN measure_sets m`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `radon_measure (idele_topology k)
         (m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))measure_space)`
      MP_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
      ASM_SMT_TAC[radon_measure; OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism (unit_group(adele_ring k),
                          unit_group(infinite_adele_ring k))
                         (FST:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))->(A->complex)->complex)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (idele_topology k,infinite_idele_topology k)
                     (FST:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))->(A->complex)->complex)`
    ASSUME_TAC THENL
     [REWRITE_TAC[idele_topology; CONTINUOUS_MAP_FST]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (unit_group(adele_ring k))
         (unit_ideles_outside (k:A ring) {})`;
      `subtopology (idele_topology k) (unit_ideles_outside (k:A ring) {})`;
      `unit_group(infinite_adele_ring (k:A ring))`;
      `infinite_idele_topology (k:A ring)`;
      `restrict_measure m (unit_ideles_outside (k:A ring) {})`;
      `density_measure
         (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
         (\z:(A->complex)->complex. inv(infinite_idele_norm k z))`;
      `FST:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))->(A->complex)->complex`;
      `{group_id(subgroup_generated (unit_group(adele_ring k))
          (unit_ideles_outside (k:A ring) {}))}`;
      `d:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))->bool`; `unit_ideles_outside (k:A ring) {}`]
     HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF; COUNTABLE_SING; IN_SING] THEN
    ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; ABELIAN_UNIT_GROUP;
                 HAAR_MEASURE_RESTRICT_OPEN_SUBGROUP;
                 HAAR_MEASURE_INFINITE_IDELE_DENSITY;
                 SECOND_COUNTABLE_SUBTOPOLOGY; SECOND_COUNTABLE_IDELE_TOPOLOGY;
                 GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CONTINUOUS_MAP_FROM_SUBTOPOLOGY; COMPACT_IN_SUBTOPOLOGY;
                 GROUP_SETMUL_LID] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[UCROSS; idele_topology; SUBTOPOLOGY_CROSS;
                  SUBTOPOLOGY_TOPSPACE; OPEN_MAP_FST];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; UNIT_GROUP] THEN
      REWRITE_TAC[UCROSS; IMAGE_FST_CROSS; TOPSPACE_INFINITE_IDELE_TOPOLOGY]
          THEN
      ASM_SIMP_TAC[F0NE];
      REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP; adele_ring; PROD_RING];
      MP_TAC(ISPECL
       [`subgroup_generated (unit_group(adele_ring k))
           (unit_ideles_outside (k:A ring) {})`;
        `d:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))->bool`] GROUP_SETMUL_LID) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; UNIT_GROUP] THEN
      X_GEN_TAC `x:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION_EXTENSION; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
      ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING; COMPLEX_NORM_CX; REAL_ABS_NUM;
                   LOG_1];
      REWRITE_TAC[fundamental_domain; IN_SING] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
      CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
      X_GEN_TAC `x:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))` THEN DISCH_TAC THEN
              REWRITE_TAC[UNWIND_THM2] THEN
      MP_TAC(ISPECL
       [`subgroup_generated (unit_group(adele_ring k))
           (unit_ideles_outside (k:A ring) {})`;
        `x:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))`] GROUP_MUL_LID) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]]) in
  prove
 (`!(k:A ring) (m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space)
    (mi:((A->complex)->complex)measure_space).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi
     ==> ?C. &0 < C /\
             !g:((A->complex)->complex)->real.
               borel_measurable_map (infinite_idele_topology k,euclidean)
                                    (lift o g)
               ==> (measure_real_integrable (s_part_measure k {} m)
                      (\a. g(FST a)) <=>
                    measure_real_integrable mi
                      (\z. g z * inv(infinite_idele_norm k z))) /\
                   measure_real_integral (s_part_measure k {} m)
                     (\a. g(FST a)) =
                   C * measure_real_integral mi
                         (\z. g z * inv(infinite_idele_norm k z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))measure_space`;
                 `mi:((A->complex)->complex)measure_space`] FD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fd"))) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:((A->complex)->complex)->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:((A->complex)->complex)measure_space`]
    MUF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `unit_ideles_outside (k:A ring) {} IN measure_sets m`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `radon_measure (idele_topology k)
       (m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
           (num->A->bool)->bool))measure_space)`
    MP_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    ASM_SMT_TAC[radon_measure; OPEN_IMP_BOREL_IN;
                  OPEN_IN_UNIT_IDELES_OUTSIDE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)). x IN unit_ideles_outside k {}
            ==> FST x IN {z | ring_unit (infinite_adele_ring k) z}`
  ASSUME_TAC THENL
   [REWRITE_TAC[UCROSS; FORALL_PAIR_THM; IN_CROSS;
                TOPSPACE_INFINITE_IDELE_TOPOLOGY] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)). FST(idele_part_at k {} x) = FST x` ASSUME_TAC
          THENL
   [REWRITE_TAC[idele_part_at]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(measure_real_integrable (s_part_measure k {} m)
       (\a:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)). g(FST a)) <=>
     measure_real_integrable (pushforward_measure
         (FST:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))->(A->complex)->complex)
        {z | ring_unit (infinite_adele_ring k) z}
        (restrict_measure m (unit_ideles_outside (k:A ring) {}))) g) /\
    measure_real_integral (s_part_measure k {} m)
        (\a:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)). g(FST a)) =
    measure_real_integral (pushforward_measure (FST:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))->(A->complex)->complex)
        {z | ring_unit (infinite_adele_ring k) z}
        (restrict_measure m (unit_ideles_outside (k:A ring) {}))) g`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[S_PART_MEASURE_REAL_INTEGRAL_PART;
                 MEASURE_REAL_INTEGRAL_PUSHFORWARD;
                 MEASURE_REAL_INTEGRAL_RESTRICT; RESTRICT_MEASURE; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (mi:((A->complex)->complex)measure_space) =
    ring_carrier (infinite_adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure; topological_group;
                  RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(measure_real_integrable mi
       (\z. g z * inv(infinite_idele_norm k z)) <=>
     measure_real_integrable (density_measure
        (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
        (\z:(A->complex)->complex. inv(infinite_idele_norm k z))) g) /\
    measure_real_integral mi (\z. g z * inv(infinite_idele_norm k z)) =
    measure_real_integral (density_measure
        (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
        (\z:(A->complex)->complex. inv(infinite_idele_norm k z))) g`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC(ISPECL
     [`restrict_measure mi {z | ring_unit (infinite_adele_ring (k:A ring)) z}`;
      `\z:(A->complex)->complex. inv(infinite_idele_norm k z)`;
      `g:((A->complex)->complex)->real`] DENSPOS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; REAL_LT_INV_EQ;
                   INFINITE_IDELE_NORM_POS];
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:(A->complex)->complex` THEN
    DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NZ; REAL_INV_0; REAL_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`infinite_idele_topology (k:A ring)`; `(density_measure
        (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
        (\z:(A->complex)->complex. inv(infinite_idele_norm k z)))`;
            `(pushforward_measure (FST:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))->(A->complex)->complex)
        {z | ring_unit (infinite_adele_ring k) z}
        (restrict_measure m (unit_ideles_outside (k:A ring) {})))`; `c:real`;
    `g:((A->complex)->complex)->real`]
   MEASURE_REAL_INTEGRAL_BOREL_SCALED_MEASURE_SIGNED) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `haar_measure (unit_group(infinite_adele_ring k))
                 (infinite_idele_topology k) (density_measure
        (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
        (\z:(A->complex)->complex. inv(infinite_idele_norm k z)))`
  MP_TAC THENL [ASM_SIMP_TAC[HAAR_MEASURE_INFINITE_IDELE_DENSITY]; ALL_TAC]
      THEN
  REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`FST:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))->(A->complex)->complex`;
    `{z | ring_unit (infinite_adele_ring (k:A ring)) z}`;
    `restrict_measure m (unit_ideles_outside (k:A ring) {})`]
   PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (restrict_measure m (unit_ideles_outside (k:A ring) {})) =
    unit_ideles_outside k {}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY] THEN
  X_GEN_TAC `s:((A->complex)->complex)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `s SUBSET {z | ring_unit (infinite_adele_ring (k:A ring)) z}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE; TOPSPACE_INFINITE_IDELE_TOPOLOGY];
    ALL_TAC] THEN
  USE_THEN "fd" (MP_TAC o SPEC `s:((A->complex)->complex)->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

the_interface := idelespart3_saved_interface;;
