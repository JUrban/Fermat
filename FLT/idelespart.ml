(* ========================================================================= *)
(* The s-part of an idele and the s-part measure of the ideles.              *)
(*                                                                           *)
(* The definitions idele_part_at and s_part_measure and the two main         *)
(* statements on them: positivity on open sets around an idele that is       *)
(* trivial outside s, and invariance under right multiplication by such an   *)
(* idele.                                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 15 theorems of this file are kept.  *)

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
needs "FLT/measurespace.ml";;
needs "FLT/unit_ideles.ml";;
needs "FLT/cft_descent.ml";;
type_invention_error := true;;

let idelespart_saved_interface = !the_interface;;
prioritize_num();;

(* idele_part_at k s x:                                                      *)
(* keep the infinite part and the finite components at the primes of s,     *)
(* put 1 at every other nonzero prime.                                       *)

let idele_part_at = new_definition
 `idele_part_at (k:A ring) (s:(A->bool)->bool)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
        FST x,
        RESTRICTION {q | prime_ideal (ring_of_integers k) q /\
                         ~(q = {ring_0 (ring_of_integers k)})}
          (\q. if q IN s then SND x q
               else ring_1(fraction_ring
                      (adic_completion_ring (ring_of_integers k) q)))`;;

(* s_part_measure k s m: the pushforward under the s-part map of the idelic *)
(* Haar measure m (a hypothesis of the theorems, as in idelefundomain.ml)   *)
(* restricted to the ideles that are units outside s.                       *)

let s_part_measure = new_definition
 `s_part_measure (k:A ring) (s:(A->bool)->bool)
    (m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space) =
        pushforward_measure (idele_part_at k s)
          {x | ring_unit (adele_ring k) x}
          (restrict_measure m (unit_ideles_outside k s))`;;

(* ------------------------------------------------------------------------- *)
(* General: the s-part of a unit adele is a unit.                            *)
(* ------------------------------------------------------------------------- *)

let IDELE_PART_AT_UNIT = prove
 (`!(k:A ring) (s:(A->bool)->bool) x.
        ring_unit (adele_ring k) x
        ==> ring_unit (adele_ring k) (idele_part_at k s x)`,
  REWRITE_TAC[FORALL_PAIR_THM; idele_part_at; adele_ring;
              RING_UNIT_PROD_RING] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `s:(A->bool)->bool`; `x1:(A->complex)->complex`;
    `x2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; cartesian_product; IN_ELIM_THM;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    FINITE_SUBSET)) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; RESTRICTION] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPEC
   `subring_generated (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (q:A->bool)))
     (IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) q)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) q) a})
        (ring_carrier(adic_completion_ring (ring_of_integers k) q)))`
   RING_UNIT_1) THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General: the s-part map is multiplicative.                                *)
(* ------------------------------------------------------------------------- *)

let IDELE_PART_AT_MUL = prove
 (`!(k:A ring) (s:(A->bool)->bool) x y.
        idele_part_at k s (ring_mul (adele_ring k) x y) =
        ring_mul (adele_ring k) (idele_part_at k s x) (idele_part_at k s y)`,
  REWRITE_TAC[FORALL_PAIR_THM; idele_part_at; adele_ring; PROD_RING;
              FINITE_ADELE_RING] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
  X_GEN_TAC `q:A->bool` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SIMP_TAC[RING_MUL_LID; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* General: an adele whose finite components are 1 at every nonzero          *)
(* prime outside s is its own s-part.                                        *)
(* ------------------------------------------------------------------------- *)

let IDELE_PART_AT_EQ_SELF = prove
 (`!(k:A ring) (s:(A->bool)->bool) t.
        t IN ring_carrier(adele_ring k) /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> SND t q =
                 ring_1(fraction_ring(adic_completion_ring
                   (ring_of_integers k) q)))
        ==> idele_part_at k s t = t`,
  REWRITE_TAC[FORALL_PAIR_THM; idele_part_at; adele_ring; PROD_RING;
              IN_CROSS; FINITE_ADELE_RING; cartesian_product; IN_ELIM_THM;
              EXTENSIONAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[];
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General: a unit adele whose finite components are 1 at every nonzero      *)
(* prime outside s is a unit idele outside s.                                *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_TRIVIAL_OFF = prove
 (`!(k:A ring) (s:(A->bool)->bool) t.
        ring_unit (adele_ring k) t /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> SND t q =
                 ring_1(fraction_ring(adic_completion_ring
                   (ring_of_integers k) q)))
        ==> t IN unit_ideles_outside k s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `s:(A->bool)->bool`; `t1:(A->complex)->complex`;
    `t2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[unit_ideles_outside; finite_unit_ideles_outside;
              IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `~(P = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(P = {ring_0(ring_of_integers(k:A ring))})` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
    ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (finite_adele_ring (ring_of_integers k))
     (t2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
    ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
    DISCH_THEN(MP_TAC o C AP_THM `P:A->bool`) THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC(MESON[]
     `(a:(num->A->bool)#(num->A->bool)->bool) = b ==> a = c ==> b = c`) THEN
    MATCH_MP_TAC RING_MUL_LID THEN
    SUBGOAL_THEN
     `ring_inv (finite_adele_ring (ring_of_integers k))
        (t2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier (finite_adele_ring (ring_of_integers k))`
    MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THEN
  EXISTS_TAC `ring_1(adic_completion_ring (ring_of_integers (k:A ring))
    (P:A->bool))` THEN
  REWRITE_TAC[RING_1] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
  MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
  REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE]);;

(* ------------------------------------------------------------------------- *)
(* General: 1 lies in every group of higher units at P.                      *)
(* ------------------------------------------------------------------------- *)

let RING_1_IN_HIGHER_UNITS_AT = prove
 (`!(r:A ring) (P:A->bool) (n:num).
        ring_1(fraction_ring(adic_completion_ring r P)) IN
        higher_units_at r P n`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `n:num`] HIGHER_UNITS_AT_SUBGROUP)
    THEN
  SIMP_TAC[subgroup_of; UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* General: a box of ideles with level 0 at every nonzero prime outside      *)
(* s lies in the unit ideles outside s.                                      *)
(* ------------------------------------------------------------------------- *)

let IDELE_BOX_SUBSET_UNIT_IDELES_OUTSIDE = prove
 (`!(k:A ring) (s:(A->bool)->bool) (w:((A->complex)->complex)->bool)
    (n:(A->bool)->num).
        number_field k /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s) ==> n P = 0)
        ==> {x | x IN group_carrier(unit_group(adele_ring k)) /\
                 FST x IN w /\
                 !P. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})
                     ==> SND x P IN
                         higher_units_at (ring_of_integers k) P (n P)}
            SUBSET unit_ideles_outside k s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; UNIT_GROUP; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`x1:(A->complex)->complex`;
    `x2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers k))
      (x2:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (adele_ring k)
        (x1:(A->complex)->complex,
         x2:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    SIMP_TAC[adele_ring; RING_UNIT_PROD_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE; SND] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(n:(A->bool)->num) P = 0` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`;
     `x2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]));;

(* ------------------------------------------------------------------------- *)
(* General: 1 lies in every box of ideles whose infinite part contains 1.    *)
(* ------------------------------------------------------------------------- *)

let IDELE_BOX_RING_1 = prove
 (`!(k:A ring) (w:((A->complex)->complex)->bool) (n:(A->bool)->num).
        ring_1(infinite_adele_ring k) IN w
        ==> ring_1(adele_ring k) IN
            {x | x IN group_carrier(unit_group(adele_ring k)) /\
                 FST x IN w /\
                 !P. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})
                     ==> SND x P IN
                         higher_units_at (ring_of_integers k) P (n P)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP; RING_UNIT_1] THEN
  REWRITE_TAC[adele_ring; PROD_RING; FST; SND] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]; ALL_TAC] THEN
  REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[RING_1_IN_HIGHER_UNITS_AT]);;

(* ------------------------------------------------------------------------- *)
(* General: the unit ideles outside s form an open set of ideles.            *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_UNIT_IDELES_OUTSIDE = prove
 (`!(k:A ring) (s:(A->bool)->bool).
        number_field k
        ==> open_in (idele_topology k) (unit_ideles_outside k s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `topspace(infinite_idele_topology(k:A ring))`;
                 `(\P:A->bool. 0)`] IDELE_TOPOLOGY_BOX_OPEN) THEN
  MP_TAC(ISPECL [`k:A ring`; `topspace(infinite_idele_topology(k:A ring))`;
                 `(\P:A->bool. 0)`] IDELE_BOX_RING_1) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
                 `topspace(infinite_idele_topology(k:A ring))`;
                 `(\P:A->bool. 0)`] IDELE_BOX_SUBSET_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[OPEN_IN_TOPSPACE; EMPTY_GSPEC; FINITE_EMPTY] THEN
  REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM; RING_UNIT_1] THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; UNIT_IDELES_OUTSIDE_SUBGROUP;
               UNIT_GROUP] THEN
  EXISTS_TAC
   `{x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool) |
       x IN group_carrier(unit_group(adele_ring k)) /\
       ring_unit (infinite_adele_ring k) (FST x) /\
       !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
           ==> SND x P IN higher_units_at (ring_of_integers k) P 0}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* General: a null set for the s-part measure pulls back under the           *)
(* s-part map to a null set of unit ideles outside s.                        *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_NULL = prove
 (`!(k:A ring) (s:(A->bool)->bool)
    (m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space) u.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        measure_null (s_part_measure k s m) u
        ==> measure_null m {x | x IN unit_ideles_outside k s /\
                                idele_part_at k s x IN u}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `unit_ideles_outside (k:A ring) s IN measure_sets m`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (unit_group(adele_ring(k:A ring))) (idele_topology k)
        (m:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)` THEN
    REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    ASM_SIMP_TAC[OPEN_IN_UNIT_IDELES_OUTSIDE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
                 `unit_ideles_outside (k:A ring) s`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`idele_part_at (k:A ring) s`;
                 `{x | ring_unit (adele_ring(k:A ring)) x}`;
                 `restrict_measure (m:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
                   (unit_ideles_outside (k:A ring) s)`] PUSHFORWARD_MEASURE)
                     THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN
    MESON_TAC[IDELE_PART_AT_UNIT];
    STRIP_TAC] THEN
  UNDISCH_TAC `measure_null (s_part_measure (k:A ring) s m) u` THEN
  ASM_REWRITE_TAC[measure_null; s_part_measure; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General: the s-part of a unit adele b lies in the box of (w,n) when       *)
(* FST b is in w and b is in the higher units of level n P at the primes     *)
(* P of s.                                                                   *)
(* ------------------------------------------------------------------------- *)

let IDELE_PART_AT_IN_BOX = prove
 (`!(k:A ring) (s:(A->bool)->bool) (w:((A->complex)->complex)->bool)
    (n:(A->bool)->num)
    (b:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        ring_unit (adele_ring k) b /\ FST b IN w /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             P IN s
             ==> SND b P IN higher_units_at (ring_of_integers k) P (n P))
        ==> idele_part_at k s b IN
            {x | x IN group_carrier(unit_group(adele_ring k)) /\
                 FST x IN w /\
                 !P. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})
                     ==> SND x P IN
                         higher_units_at (ring_of_integers k) P (n P)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP] THEN
  ASM_SIMP_TAC[IDELE_PART_AT_UNIT] THEN
  REWRITE_TAC[idele_part_at; RESTRICTION; IN_ELIM_THM; FST; SND] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` SUBST1_TAC
  THENL [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_1_IN_HIGHER_UNITS_AT]);;

(* ------------------------------------------------------------------------- *)
(* An open set of ideles containing a unit t0 with components 1 outside s is *)
(* not null for the s-part measure.                                          *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_OPEN_POS = prove
 (`!(k:A ring) (s:(A->bool)->bool) (m:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
       (t0:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) u.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        ring_unit (adele_ring k) t0 /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> SND t0 q =
                 ring_1(fraction_ring(adic_completion_ring
                   (ring_of_integers k) q))) /\
        open_in (idele_topology k) u /\ t0 IN u
        ==> ~measure_null (s_part_measure k s m) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group (unit_group(adele_ring(k:A ring)))
    (idele_topology k)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES]; ALL_TAC] THEN
  SUBGOAL_THEN `(t0:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN group_carrier
        (unit_group(adele_ring(k:A ring)))` ASSUME_TAC
  THENL [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) SUBSET
        group_carrier (unit_group(adele_ring(k:A ring)))` ASSUME_TAC THENL
   [UNDISCH_TAC `topological_group (unit_group(adele_ring(k:A ring)))
     (idele_topology(k:A ring))` THEN
    REWRITE_TAC[topological_group] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    ASM_SIMP_TAC[OPEN_IN_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(unit_group(adele_ring(k:A ring)))`; `idele_topology(k:A
    ring)`;
                 `group_inv (unit_group(adele_ring(k:A ring))) t0`;
                   `u:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
    OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `left_coset (unit_group(adele_ring(k:A ring)))
    (group_inv (unit_group(adele_ring(k:A ring))) t0) u`]
    IDELE_TOPOLOGY_NEIGHBOURHOOD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(unit_group(adele_ring(k:A ring)))`;
      `u:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`; `group_id
          (unit_group(adele_ring(k:A ring)))`; `t0:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      IN_LEFT_COSET_INV) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID] THEN REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`w:((A->complex)->complex)->bool`; `n:(A->bool)->num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((A->complex)->complex)->bool`;
                 `\P:A->bool. if P IN s then (n:(A->bool)->num) P else 0`]
    IDELE_TOPOLOGY_BOX_OPEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((A->complex)->complex)->bool`;
                 `\P:A->bool. if P IN s then (n:(A->bool)->num) P else 0`]
    IDELE_BOX_RING_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
                 `w:((A->complex)->complex)->bool`;
                 `\P:A->bool. if P IN s then (n:(A->bool)->num) P else 0`]
    IDELE_BOX_SUBSET_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [SIMP_TAC[]; DISCH_TAC] THEN
  ABBREV_TAC
   `b = {x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool) | x IN group_carrier
         (unit_group(adele_ring(k:A ring))) /\ FST x IN w /\
                 !P. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})
                     ==> SND x P IN
                         higher_units_at (ring_of_integers k) P
                           (if P IN s then n P else 0)}` THEN
  SUBGOAL_THEN `(b:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) SUBSET
        group_carrier (unit_group(adele_ring(k:A ring)))` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(t0:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
        unit_ideles_outside k s` ASSUME_TAC THENL
   [MATCH_MP_TAC UNIT_IDELES_OUTSIDE_TRIVIAL_OFF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~measure_null m (left_coset (unit_group(adele_ring(k:A
    ring))) t0 b)` MP_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
    MAP_EVERY EXISTS_TAC [`(unit_group(adele_ring(k:A ring)))`;
      `idele_topology(k:A ring)`] THEN
    ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC
      `t0:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL_LINV] THEN
    ASM_REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
  EXISTS_TAC `{x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool) | x IN
        unit_ideles_outside k s /\
                       idele_part_at k s x IN u}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S_PART_MEASURE_NULL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[left_coset; group_setmul; SUBSET; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `y:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` (X_CHOOSE_THEN
        `y2:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y2:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
        unit_ideles_outside k s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`]
      UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[UNIT_GROUP; IDELE_PART_AT_MUL] THEN
  SUBGOAL_THEN `idele_part_at k s (t0:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) = t0` SUBST1_TAC THENL
   [MATCH_MP_TAC IDELE_PART_AT_EQ_SELF THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y2:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN b` MP_TAC
        THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "b" THEN REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
                 `w:((A->complex)->complex)->bool`; `n:(A->bool)->num`;
                 `y2:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
                       IDELE_PART_AT_IN_BOX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `idele_part_at k s (y2:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN left_coset
         (unit_group(adele_ring(k:A ring))) (group_inv
         (unit_group(adele_ring(k:A ring))) t0) u`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    UNDISCH_TAC `idele_part_at k s (y2:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      {x | x IN group_carrier (unit_group(adele_ring(k:A ring))) /\ FST x IN
        w /\
           !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
               ==> SND x P IN higher_units_at (ring_of_integers k) P (n P)}`
                 THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(unit_group(adele_ring(k:A ring)))`;
    `u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`; `idele_part_at
        k s (y2:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
                 `t0:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
                       IN_LEFT_COSET_INV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    MATCH_MP_TAC IDELE_PART_AT_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* General: the unit ideles outside s are measurable for a Haar measure.     *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_IN_MEASURE_SETS = prove
 (`!(k:A ring) (s:(A->bool)->bool)
    (m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m
        ==> unit_ideles_outside k s IN measure_sets m`,
  REWRITE_TAC[haar_measure; radon_measure] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
  ASM_SIMP_TAC[OPEN_IN_UNIT_IDELES_OUTSIDE]);;

(* ------------------------------------------------------------------------- *)
(* Right multiplication by a unit u with components 1 outside s preserves    *)
(* the s-part measure.                                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := idelespart_saved_interface;;
