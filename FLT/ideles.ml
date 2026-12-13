(* ========================================================================= *)
(* Ideles of a number field.                                                 *)
(* Section 1 collects general facts on units, topological groups and         *)
(* continuity: the unit groups of a product ring and of an image subring     *)
(* (UNIT_GROUP_PROD_RING, RING_MONOMORPHISM_UNITS_IMAGE); topological groups *)
(* transferred along group isomorphisms that are the identity map            *)
(* (TOPOLOGICAL_GROUP_ISOMORPHISM_I), products of two topological groups and *)
(* Hausdorff quotients; the units of a topological ring as a topological     *)
(* group (TOPOLOGICAL_GROUP_RING_UNITS); the identity map between restricted *)
(* products and between binary products; closed discrete sets in locally     *)
(* compact Hausdorff spaces (FINITE_IN_COMPACT_IMP_CLOSED_DISCRETE); and the *)
(* continuity of locally constant maps, of the complex inverse and of the    *)
(* norm.                                                                     *)
(*                                                                           *)
(* Section 2 gives the finite ideles of a Dedekind domain r, the unit group  *)
(* of the finite adeles, with Neukirch's restricted product topology         *)
(* finite_idele_topology r of the K_P^* with respect to the O_P^* (Algebraic *)
(* Number Theory, ch. VI, section 1). It is a Hausdorff topological group    *)
(* (TOPOLOGICAL_GROUP_FINITE_IDELES, HAUSDORFF_SPACE_FINITE_IDELE_TOPOLOGY), *)
(* locally compact when the residue fields are finite, with the unit ideles  *)
(* open and then compact, and the identity map to the finite adeles is       *)
(* continuous (CONTINUOUS_MAP_FINITE_IDELE_INCLUSION).                       *)
(*                                                                           *)
(* Section 3 gives the ideles of a number field k: the infinite ideles, the  *)
(* units of the infinite adeles, with the subspace topology                  *)
(* infinite_idele_topology k, and the ideles, the units of the adele ring,   *)
(* with the product idele_topology k of the infinite and the finite idele    *)
(* topologies. Both are locally compact Hausdorff topological groups         *)
(* (TOPOLOGICAL_GROUP_IDELES, LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY), and the *)
(* identity map from the ideles to the adeles is continuous                  *)
(* (CONTINUOUS_MAP_IDELE_INCLUSION). The finite components of an idele are   *)
(* nonzero, and their valuations add under products and change sign under    *)
(* inverses (IDELE_COMPONENT_NONZERO, IDELE_FINITE_VALUATION_MUL_INV).       *)
(*                                                                           *)
(* Section 4 shows that k is closed and discrete in the adeles, and k^* in   *)
(* the ideles (ADELE_MAP_CLOSED_DISCRETE, IDELE_MAP_CLOSED_DISCRETE), from   *)
(* the finiteness of k in compact sets of adeles                             *)
(* (ADELE_MAP_FINITE_IN_COMPACT).                                            *)
(*                                                                           *)
(* Section 5 defines the idele norm idele_norm k, the product of the         *)
(* normalized absolute values of the components (infinite_idele_norm k and   *)
(* finite_idele_norm r). It is multiplicative and positive on the ideles     *)
(* (IDELE_NORM_MUL, IDELE_NORM_POS) and continuous                           *)
(* (CONTINUOUS_MAP_IDELE_NORM), and by the product formula it is 1 on k^*    *)
(* (IDELE_NORM_ADELE_MAP).                                                   *)
(*                                                                           *)
(* Section 6 shows that the ideles of norm one modulo k^* form a compact     *)
(* space (COMPACT_SPACE_NORM_ONE_IDELE_QUOTIENT), by Minkowski's theorem     *)
(* for the ideals of the ring of integers (ANT/minkowski_theory.ml),         *)
(* with no class group and no unit theorem.                                  *)
(*                                                                           *)
(* Section 7 makes the idele norm a homomorphism to the positive reals with  *)
(* kernel the norm-one ideles, gives its value N(P)^-1 at a uniformizer      *)
(* idele (IDELE_NORM_UNIFORMIZER), and shows that A_K/k and the idele class  *)
(* group I_K/k^* are Hausdorff topological groups, the first also compact.   *)
(*                                                                           *)
(* Section 8 proves approximation at the infinite places and finitely many   *)
(* finite ones: for a finite set S of nonzero primes, k is dense in the      *)
(* infinite adeles times the K_P for P in S                                  *)
(* (DENSE_INFINITE_ADELES_PROD_COMPLETIONS).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 62 of the 69 theorems of this file are kept.  *)

needs "FLT/adele_ring.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/minkowski_theory.ml";;

(* ------------------------------------------------------------------------- *)
(* Units and topological groups. The units of a product ring are the pairs   *)
(* of units, and the units of a subring that is the image of a monomorphism  *)
(* are the images of the units; the units of a subring form a subgroup of    *)
(* the units of the ring (UNIT_GROUP_SUBRING_GENERATED of                    *)
(* Library/ring_groups.ml), and the positive reals one of the nonzero reals; *)
(* the image of an ideal under a ring homomorphism is closed under           *)
(* subtraction (RING_SUB_IN_IMAGE_IDEAL). A group isomorphism that is the    *)
(* identity map transfers topological groups                                 *)
(* (TOPOLOGICAL_GROUP_ISOMORPHISM_I), which lets unit groups of products and *)
(* restricted products be replaced by products and restricted products of    *)
(* unit groups; a product of two topological groups is one, as for           *)
(* TOPOLOGICAL_GROUP_PRODUCT_GROUP, and the quotient by a closed normal      *)
(* subgroup is Hausdorff (HAUSDORFF_SPACE_QUOTIENT_GROUP, from               *)
(* HAUSDORFF_SPACE_TOPOLOGICAL_GROUP). The units of a topological ring form  *)
(* a topological group in the subspace topology once inversion is continuous *)
(* there (TOPOLOGICAL_GROUP_RING_UNITS), as it is for a field with an        *)
(* absolute value (CONTINUOUS_MAP_ABSOLUTE_VALUE_INV). The identity map      *)
(* between two restricted product topologies is continuous when it is so     *)
(* factorwise and the open sets are nested                                   *)
(* (CONTINUOUS_MAP_RESTRICTED_PRODUCT_ID), and similarly for two binary      *)
(* products. In a locally compact Hausdorff space a set that meets every     *)
(* compact set in a finite set is closed and discrete                        *)
(* (FINITE_IN_COMPACT_IMP_CLOSED_DISCRETE): each point has an open           *)
(* neighbourhood meeting the set in a finite set, and finite sets are        *)
(* closed. A locally constant map is continuous                              *)
(* (CONTINUOUS_MAP_LOCALLY_CONSTANT). Finally the complex inverse and the    *)
(* norm are continuous, in continuous_map form.                              *)
(* ------------------------------------------------------------------------- *)

let RING_SUB_IN_IMAGE_IDEAL = prove
 (`!R S (f:C->D) J a b.
        ring_homomorphism(R,S) f /\ ring_ideal R J /\
        a IN IMAGE f J /\ b IN IMAGE f J
        ==> ring_sub S a b IN IMAGE f J`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_sub R x x':C` THEN ASM_SIMP_TAC[IN_RING_IDEAL_SUB] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The finite ideles. For a Dedekind domain r the finite ideles are the      *)
(* units of the finite adele ring, by UNIT_GROUP_FINITE_ADELE_RING           *)
(* (FLT/adeles.ml) the restricted product of the K_P^* with respect to the   *)
(* O_P^*. Following Neukirch, ch. VI, section 1 (p. 361), they carry the     *)
(* restricted product topology finite_idele_topology r of the subspace       *)
(* topologies on the K_P^* with respect to the O_P^*, which are open in      *)
(* K_P^* and compact if the residue field is finite                          *)
(* (ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY, from                               *)
(* DEDEKIND_ADIC_COMPLETION_UNITS_TOPOLOGY). This makes the finite ideles a  *)
(* Hausdorff topological group (TOPOLOGICAL_GROUP_FINITE_IDELES, from the    *)
(* restricted product group theorem of adeles_topology.ml), in which the     *)
(* unit ideles (the units of the integral finite adeles) are open, and       *)
(* compact, and the group locally compact, if the residue fields are finite. *)
(* The identity map to the finite adeles is continuous                       *)
(* (CONTINUOUS_MAP_FINITE_IDELE_INCLUSION), but the idele topology is finer  *)
(* than the subspace topology, for which inversion would not be continuous.  *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY = prove
 (`!(r:A ring) P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> topological_group
             (unit_group(fraction_ring(adic_completion_ring r P)))
             (subtopology (adic_completion_field_topology r P)
               {x | ring_unit (fraction_ring(adic_completion_ring r P)) x}) /\
            open_in (adic_completion_field_topology r P)
              {x | ring_unit (fraction_ring(adic_completion_ring r P)) x} /\
            {y | ring_unit
                  (subring_generated (fraction_ring(adic_completion_ring r P))
                    (IMAGE (ring_fractionate (adic_completion_ring r P)
                             {a | ring_regular (adic_completion_ring r P) a})
                           (ring_carrier(adic_completion_ring r P))))
                  y} subgroup_of
            unit_group(fraction_ring(adic_completion_ring r P)) /\
            open_in (adic_completion_field_topology r P)
             {y | ring_unit
                   (subring_generated (fraction_ring(adic_completion_ring r P))
                     (IMAGE (ring_fractionate (adic_completion_ring r P)
                              {a | ring_regular (adic_completion_ring r P) a})
                            (ring_carrier(adic_completion_ring r P))))
                   y} /\
            (FINITE(ring_carrier(quotient_ring r P))
             ==> compact_in (adic_completion_field_topology r P)
                  {y | ring_unit
                        (subring_generated
                          (fraction_ring(adic_completion_ring r P))
                          (IMAGE (ring_fractionate (adic_completion_ring r P)
                                   {a | ring_regular
                                         (adic_completion_ring r P) a})
                                 (ring_carrier(adic_completion_ring r P))))
                        y})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "field_of_fractions"
                     with Failure _ -> false)) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring (r:A ring) P) a}`;
    `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
    `&2:real`;
    `\x. if x = ring_0(fraction_ring(adic_completion_ring (r:A ring) P))
         then &0
         else &2 zpow --(dedekind_valuation
                (adic_completion_ring r P,
                 fraction_ring(adic_completion_ring r P))
                (ring_fractionate (adic_completion_ring r P)
                  {a | ring_regular (adic_completion_ring r P) a})
                (ideal_generated (adic_completion_ring r P)
                  (IMAGE (adic_completion_ring_map r P) P)) x)`]
   DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`;
                  GSYM adic_completion_field_topology] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[adic_completion_field_topology] THEN
    MATCH_MP_TAC TOPOLOGICAL_GROUP_ABSOLUTE_VALUE_UNITS THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    SUBGOAL_THEN
     `{x | ring_unit (fraction_ring(adic_completion_ring r P)) x} =
      topspace(adic_completion_field_topology r P) DIFF
      {ring_0(fraction_ring(adic_completion_ring (r:A ring) P))}`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_SING];
      ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_DIFF THEN REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
    MATCH_MP_TAC CLOSED_IN_HAUSDORFF_SING THEN ASM_REWRITE_TAC[RING_0];
    REWRITE_TAC[UNIT_GROUP_SUBRING_GENERATED];
    ALL_TAC;
    ALL_TAC] THEN
  (SUBGOAL_THEN
    `{y | ring_unit
           (subring_generated (fraction_ring(adic_completion_ring r P))
             (IMAGE (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a})
                    (ring_carrier(adic_completion_ring r P))))
           y} =
     IMAGE (ring_fractionate (adic_completion_ring r P)
             {a | ring_regular (adic_completion_ring r (P:A->bool)) a})
           {u | ring_unit (adic_completion_ring r P) u}`
   SUBST1_TAC THENL
    [MATCH_MP_TAC RING_MONOMORPHISM_UNITS_IMAGE THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   MP_TAC(ISPECL
   [`r:A ring`; `P:A->bool`;
     `fraction_ring(adic_completion_ring (r:A ring) P)`;
     `ring_fractionate (adic_completion_ring r P)
        {a | ring_regular (adic_completion_ring (r:A ring) P) a}`;
     `ideal_generated (adic_completion_ring r P)
        (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
     `&2:real`;
     `\x. if x = ring_0(fraction_ring(adic_completion_ring (r:A ring) P))
          then &0
          else &2 zpow --(dedekind_valuation
                 (adic_completion_ring r P,
                  fraction_ring(adic_completion_ring r P))
                 (ring_fractionate (adic_completion_ring r P)
                   {a | ring_regular (adic_completion_ring r P) a})
                 (ideal_generated (adic_completion_ring r P)
                   (IMAGE (adic_completion_ring_map r P) P)) x)`]
     DEDEKIND_ADIC_COMPLETION_UNITS_TOPOLOGY) THEN
   ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`;
                   GSYM adic_completion_field_topology] THEN
   SIMP_TAC[]));;

let finite_idele_topology = new_definition
 `finite_idele_topology (r:A ring) =
        restricted_product_topology {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (\P. subtopology (adic_completion_field_topology r P)
               {x | ring_unit (fraction_ring(adic_completion_ring r P)) x})
         (\P. {y | ring_unit
                    (subring_generated (fraction_ring(adic_completion_ring r P))
                      (IMAGE (ring_fractionate (adic_completion_ring r P)
                               {a | ring_regular (adic_completion_ring r P) a})
                             (ring_carrier(adic_completion_ring r P))))
                    y})`;;

let ADIC_COMPLETION_INTEGRAL_UNITS = prove
 (`!(r:A ring) P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> open_in (subtopology (adic_completion_field_topology r P)
                      {x | ring_unit (fraction_ring(adic_completion_ring r P))
                                     x})
             {y | ring_unit
                   (subring_generated (fraction_ring(adic_completion_ring r P))
                     (IMAGE (ring_fractionate (adic_completion_ring r P)
                              {a | ring_regular (adic_completion_ring r P) a})
                            (ring_carrier(adic_completion_ring r P))))
                   y} /\
            {y | ring_unit
                  (subring_generated (fraction_ring(adic_completion_ring r P))
                    (IMAGE (ring_fractionate (adic_completion_ring r P)
                             {a | ring_regular (adic_completion_ring r P) a})
                           (ring_carrier(adic_completion_ring r P))))
                  y} SUBSET
            {x | ring_unit (fraction_ring(adic_completion_ring r P)) x} /\
            {y | ring_unit
                  (subring_generated (fraction_ring(adic_completion_ring r P))
                    (IMAGE (ring_fractionate (adic_completion_ring r P)
                             {a | ring_regular (adic_completion_ring r P) a})
                           (ring_carrier(adic_completion_ring r P))))
                  y} SUBSET
            IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ring_carrier(adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[UNIT_GROUP];
    DISCH_TAC THEN MATCH_MP_TAC OPEN_IN_SUBSET_TOPSPACE THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[SUBSET; IN_ELIM_THM; ring_unit;
             CARRIER_SUBRING_GENERATED_SUBRING;
             SUBRING_ADIC_COMPLETION_INTEGERS]]);;

let TOPOLOGICAL_GROUP_FINITE_IDELES = prove
 (`!r:A ring.
        dedekind_domain r
        ==> topological_group (unit_group(finite_adele_ring r))
                              (finite_idele_topology r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` UNIT_GROUP_FINITE_ADELE_RING) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP TOPOLOGICAL_GROUP_ISOMORPHISM_I th]) THEN
  REWRITE_TAC[finite_idele_topology] THEN
  MATCH_MP_TAC TOPOLOGICAL_GROUP_RESTRICTED_PRODUCT_GROUP THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY;
               ADIC_COMPLETION_INTEGRAL_UNITS]);;

let TOPSPACE_FINITE_IDELE_TOPOLOGY = prove
 (`!r:A ring.
        dedekind_domain r
        ==> topspace(finite_idele_topology r) =
            {x | ring_unit (finite_adele_ring r) x}`,
  SIMP_TAC[REWRITE_RULE[topological_group] TOPOLOGICAL_GROUP_FINITE_IDELES;
           UNIT_GROUP]);;

let HAUSDORFF_SPACE_FINITE_IDELE_TOPOLOGY = prove
 (`!r:A ring.
        dedekind_domain r ==> hausdorff_space (finite_idele_topology r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_idele_topology] THEN
  MATCH_MP_TAC HAUSDORFF_SPACE_RESTRICTED_PRODUCT_TOPOLOGY THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS] THEN
  MATCH_MP_TAC HAUSDORFF_SPACE_SUBTOPOLOGY THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY]);;

let OPEN_IN_INTEGRAL_FINITE_IDELES = prove
 (`!r:A ring.
        dedekind_domain r
        ==> open_in (finite_idele_topology r)
             {x | ring_unit (subring_generated (finite_adele_ring r)
                                               (integral_finite_adeles r)) x}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES; SET_RULE
   `!s:B->bool. {x | x IN s} = s`] THEN
  REWRITE_TAC[finite_idele_topology] THEN
  MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
  REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS]);;

let COMPACT_IN_INTEGRAL_FINITE_IDELES = prove
 (`!r:A ring.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P)))
        ==> compact_in (finite_idele_topology r)
             {x | ring_unit (subring_generated (finite_adele_ring r)
                                               (integral_finite_adeles r)) x}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES; SET_RULE
   `!s:B->bool. {x | x IN s} = s`] THEN
  REWRITE_TAC[finite_idele_topology] THEN
  MATCH_MP_TAC COMPACT_IN_RESTRICTED_PRODUCT_TOPOLOGY THEN
  REWRITE_TAC[SUBSET_REFL; EMPTY_GSPEC; FINITE_EMPTY; IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS; COMPACT_IN_SUBTOPOLOGY;
               ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY]);;

let LOCALLY_COMPACT_SPACE_FINITE_IDELE_TOPOLOGY = prove
 (`!r:A ring.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P)))
        ==> locally_compact_space (finite_idele_topology r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_idele_topology] THEN
  MATCH_MP_TAC LOCALLY_COMPACT_SPACE_RESTRICTED_PRODUCT_TOPOLOGY THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS; COMPACT_IN_SUBTOPOLOGY;
               ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY] THEN
  MATCH_MP_TAC LOCALLY_COMPACT_SPACE_OPEN_SUBSET THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY;
               ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY]);;

let CONTINUOUS_MAP_FINITE_IDELE_INCLUSION = prove
 (`!r:A ring.
        dedekind_domain r
        ==> continuous_map (finite_idele_topology r,finite_adele_topology r)
                           (\x. x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_idele_topology; finite_adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_ID THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS; ADIC_COMPLETION_FIELD_TOPOLOGY;
               CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID]);;

(* ------------------------------------------------------------------------- *)
(* The ideles of a number field. The units of the infinite adeles are the    *)
(* families z with every z g nonzero (RING_UNIT_INFINITE_ADELE_RING), with   *)
(* the pointwise inverse (RING_INV_INFINITE_ADELE_RING). They are open in    *)
(* the infinite adeles, as there are finitely many complex embeddings, and   *)
(* with the subspace topology infinite_idele_topology k they form a locally  *)
(* compact Hausdorff topological group (TOPOLOGICAL_GROUP_INFINITE_IDELES,   *)
(* by TOPOLOGICAL_GROUP_RING_UNITS and CONTINUOUS_MAP_COMPLEX_INV). The      *)
(* ideles of k are the units of the adele ring, by UNIT_GROUP_PROD_RING the  *)
(* pairs of infinite and finite ideles, and idele_topology k is the product  *)
(* of the two topologies (Neukirch, ch. VI, section 1, p. 361). It makes     *)
(* them a locally compact Hausdorff topological group                        *)
(* (TOPOLOGICAL_GROUP_IDELES), the residue fields of the ring of integers    *)
(* being finite (RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS), and the identity   *)
(* map from the ideles to the adeles is continuous                           *)
(* (CONTINUOUS_MAP_IDELE_INCLUSION). The finite components of an idele are   *)
(* nonzero elements of the completions (IDELE_COMPONENT_NONZERO), and their  *)
(* valuations add under products and change sign under inverses              *)
(* (IDELE_FINITE_VALUATION_MUL_INV, by FINITE_ADELE_VALUATION_MUL and        *)
(* FINITE_ADELE_VALUATION_INV).                                              *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_INFINITE_ADELE_RING = prove
 (`!(k:A ring) z.
        ring_unit (infinite_adele_ring k) z <=>
        z IN ring_carrier(infinite_adele_ring k) /\
        !g. g IN complex_embeddings k ==> ~(z g = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN
  ASM_CASES_TAC
   `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `g:A->complex`) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    DISCH_TAC THEN
    EXISTS_TAC `RESTRICTION (complex_embeddings k)
                  (\g. inv((z:(A->complex)->complex) g))` THEN
    UNDISCH_TAC
     `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV;
                RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_INV;
                 COMPLEX_MUL_RINV]]);;

let RING_INV_INFINITE_ADELE_RING = prove
 (`!(k:A ring) z.
        ring_unit (infinite_adele_ring k) z
        ==> ring_inv (infinite_adele_ring k) z =
            RESTRICTION (complex_embeddings k) (\g. inv(z g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN
  STRIP_TAC THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV;
              RESTRICTION_EXTENSION] THEN
  ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_INV;
               COMPLEX_MUL_RINV]);;

let OPEN_IN_INFINITE_IDELES = prove
 (`!k:A ring.
        number_field k
        ==> open_in (infinite_adele_topology k)
                    {z | ring_unit (infinite_adele_ring k) z}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{z | ring_unit (infinite_adele_ring (k:A ring)) z} =
    ring_carrier(infinite_adele_ring k) INTER
    cartesian_product (complex_embeddings k) (\g. (:complex) DELETE Cx(&0))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTER; RING_UNIT_INFINITE_ADELE_RING] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                IN_UNIV; IN_DELETE] THEN
    MESON_TAC[];
    REWRITE_TAC[infinite_adele_topology] THEN
    MATCH_MP_TAC OPEN_IN_SUBTOPOLOGY_INTER_OPEN THEN
    REWRITE_TAC[OPEN_IN_CARTESIAN_PRODUCT_GEN; TOPSPACE_EUCLIDEAN] THEN
    DISJ2_TAC THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_COMPLEX_EMBEDDINGS] THEN
    REWRITE_TAC[GSYM OPEN_IN] THEN SIMP_TAC[OPEN_DELETE; OPEN_UNIV]]);;

let infinite_idele_topology = new_definition
 `infinite_idele_topology (k:A ring) =
        subtopology (infinite_adele_topology k)
                    {z | ring_unit (infinite_adele_ring k) z}`;;

let TOPOLOGICAL_GROUP_INFINITE_IDELES = prove
 (`!k:A ring.
        topological_group (unit_group(infinite_adele_ring k))
                          (infinite_idele_topology k)`,
  GEN_TAC THEN REWRITE_TAC[infinite_idele_topology] THEN
  MATCH_MP_TAC TOPOLOGICAL_GROUP_RING_UNITS THEN
  REWRITE_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `\z. RESTRICTION (complex_embeddings k)
                   (\g. inv((z:(A->complex)->complex) g))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM;
             RING_INV_INFINITE_ADELE_RING];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
   [infinite_adele_topology] THEN
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_INV THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[infinite_adele_topology] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MP_TAC(ISPECL [`\g:A->complex. (euclidean:(complex)topology)`;
                     `complex_embeddings (k:A ring)`; `g:A->complex`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM;
               RING_UNIT_INFINITE_ADELE_RING] THEN
      ASM_MESON_TAC[]];
    SIMP_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE; IN_INTER;
             IN_ELIM_THM; GSYM RING_INV_INFINITE_ADELE_RING] THEN
    SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]]);;

let TOPSPACE_INFINITE_IDELE_TOPOLOGY = prove
 (`!k:A ring.
        topspace(infinite_idele_topology k) =
        {z | ring_unit (infinite_adele_ring k) z}`,
  REWRITE_TAC[REWRITE_RULE[topological_group]
               TOPOLOGICAL_GROUP_INFINITE_IDELES; UNIT_GROUP]);;

let HAUSDORFF_SPACE_INFINITE_IDELE_TOPOLOGY = prove
 (`!k:A ring. hausdorff_space (infinite_idele_topology k)`,
  SIMP_TAC[infinite_idele_topology; HAUSDORFF_SPACE_SUBTOPOLOGY;
           HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY]);;

let LOCALLY_COMPACT_SPACE_INFINITE_IDELE_TOPOLOGY = prove
 (`!k:A ring.
        number_field k ==> locally_compact_space (infinite_idele_topology k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[infinite_idele_topology] THEN
  MATCH_MP_TAC LOCALLY_COMPACT_SPACE_OPEN_SUBSET THEN
  ASM_SIMP_TAC[HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
               LOCALLY_COMPACT_SPACE_INFINITE_ADELE_TOPOLOGY;
               OPEN_IN_INFINITE_IDELES]);;

let idele_topology = new_definition
 `idele_topology (k:A ring) =
        prod_topology (infinite_idele_topology k)
                      (finite_idele_topology (ring_of_integers k))`;;

let TOPOLOGICAL_GROUP_IDELES = prove
 (`!k:A ring.
        number_field k
        ==> topological_group (unit_group(adele_ring k)) (idele_topology k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adele_ring; idele_topology] THEN
  REWRITE_TAC[MATCH_MP TOPOLOGICAL_GROUP_ISOMORPHISM_I
               (SPEC_ALL UNIT_GROUP_PROD_RING)] THEN
  MATCH_MP_TAC TOPOLOGICAL_GROUP_PROD_GROUP THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_INFINITE_IDELES;
               TOPOLOGICAL_GROUP_FINITE_IDELES; DEDEKIND_RING_OF_INTEGERS]);;

let TOPSPACE_IDELE_TOPOLOGY = prove
 (`!k:A ring.
        number_field k
        ==> topspace(idele_topology k) = {x | ring_unit (adele_ring k) x}`,
  SIMP_TAC[REWRITE_RULE[topological_group] TOPOLOGICAL_GROUP_IDELES;
           UNIT_GROUP]);;

let HAUSDORFF_SPACE_IDELE_TOPOLOGY = prove
 (`!k:A ring. number_field k ==> hausdorff_space (idele_topology k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[idele_topology; HAUSDORFF_SPACE_PROD_TOPOLOGY] THEN
  DISJ2_TAC THEN
  ASM_SIMP_TAC[HAUSDORFF_SPACE_INFINITE_IDELE_TOPOLOGY;
               HAUSDORFF_SPACE_FINITE_IDELE_TOPOLOGY;
               DEDEKIND_RING_OF_INTEGERS]);;

let LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY = prove
 (`!k:A ring. number_field k ==> locally_compact_space (idele_topology k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[idele_topology; LOCALLY_COMPACT_SPACE_PROD_TOPOLOGY] THEN
  DISJ2_TAC THEN
  ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_INFINITE_IDELE_TOPOLOGY] THEN
  MATCH_MP_TAC LOCALLY_COMPACT_SPACE_FINITE_IDELE_TOPOLOGY THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
               RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]);;

let CONTINUOUS_MAP_IDELE_INCLUSION = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map (idele_topology k,adele_topology k) (\x. x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_topology; adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_PROD_TOPOLOGY_ID THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_FINITE_IDELE_INCLUSION;
               DEDEKIND_RING_OF_INTEGERS] THEN
  REWRITE_TAC[infinite_idele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
  REWRITE_TAC[CONTINUOUS_MAP_ID]);;

let IDELE_COMPONENT_NONZERO = prove
 (`!k:A ring x P.
        number_field k /\ ring_unit (adele_ring k) x /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> SND x P IN ring_carrier(fraction_ring(adic_completion_ring
                                                   (ring_of_integers k) P)) /\
            ~(SND x P = ring_0(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P)))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING;
              RING_UNIT_FINITE_ADELE_RING; cartesian_product;
              IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
               field_of_fractions; FIELD_UNIT]);;

let IDELE_FINITE_VALUATION_MUL_INV = prove
 (`!k:A ring x y P.
        number_field k /\
        ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) P
             (SND(ring_mul (adele_ring k) x y)) =
            finite_adele_valuation (ring_of_integers k) P (SND x) +
            finite_adele_valuation (ring_of_integers k) P (SND y) /\
            finite_adele_valuation (ring_of_integers k) P
             (SND(ring_inv (adele_ring k) y)) =
            --(finite_adele_valuation (ring_of_integers k) P (SND y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                 `P:A->bool`] IDELE_COMPONENT_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `y:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                 `P:A->bool`] IDELE_COMPONENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_unit (adele_ring k) (y:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
  UNDISCH_TAC `ring_unit (adele_ring k) (x:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
  SPEC_TAC(`y:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`,`y:
             ((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  SPEC_TAC(`x:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`,`x:
             ((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p:(A->complex)->complex`;
    `q:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `p':(A->complex)->complex`;
    `q':(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_inv (prod_ring (infinite_adele_ring k)
                        (finite_adele_ring (ring_of_integers k))) (p',q') =
    (ring_inv (infinite_adele_ring k) (p':(A->complex)->complex),
     ring_inv (finite_adele_ring (ring_of_integers k))
      (q':(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN
    REWRITE_TAC[PROD_RING; IN_CROSS; PAIR_EQ] THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  REWRITE_TAC[PROD_RING] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers k:A ring) /\
                ~(P = {ring_0(ring_of_integers k):A})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_ADELE_VALUATION_MUL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC FINITE_ADELE_VALUATION_INV THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* k and k^* are discrete. By FINITE_IN_COMPACT_IMP_CLOSED_DISCRETE,         *)
(* ADELE_MAP_FINITE_IN_COMPACT makes k closed and discrete in the adeles     *)
(* (ADELE_MAP_CLOSED_DISCRETE). The elements of k^* are ideles               *)
(* (RING_UNIT_ADELE_MAP), and compact sets of ideles are compact in the      *)
(* adeles, the identity map being continuous, so they contain only finitely  *)
(* many elements of k^* (IDELE_MAP_FINITE_IN_COMPACT); hence k^* is closed   *)
(* and discrete in the ideles (IDELE_MAP_CLOSED_DISCRETE). Neukirch,         *)
(* ch. VI, (1.5), shows the discreteness directly from the product formula,  *)
(* with the neighbourhood of 1 where |x - 1| < 1 at the infinite places and  *)
(* |x|_P = 1 at the finite ones.                                             *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_ADELE_MAP = prove
 (`!k:A ring x.
        number_field k /\ ring_unit k x
        ==> ring_unit (adele_ring k) (adele_map k x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               RING_MONOMORPHISM_ADELE_MAP]);;

let IDELE_MAP_FINITE_IN_COMPACT = prove
 (`!k:A ring c.
        number_field k /\ compact_in (idele_topology k) c
        ==> FINITE {x | ring_unit k x /\ adele_map k x IN c}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `compact_in (adele_topology (k:A ring)) c` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IDELE_INCLUSION) THEN
    UNDISCH_TAC `compact_in (idele_topology (k:A ring)) c` THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP IMAGE_COMPACT_IN) THEN
    REWRITE_TAC[IMAGE_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{x | x IN ring_carrier k /\ adele_map (k:A ring) x IN c}` THEN
  ASM_SIMP_TAC[ADELE_MAP_FINITE_IN_COMPACT] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[RING_UNIT_IN_CARRIER]);;

let IDELE_MAP_CLOSED_DISCRETE = prove
 (`!k:A ring.
        number_field k
        ==> closed_in (idele_topology k)
                      (IMAGE (adele_map k) {x | ring_unit k x}) /\
            subtopology (idele_topology k)
                        (IMAGE (adele_map k) {x | ring_unit k x}) =
            discrete_topology (IMAGE (adele_map k) {x | ring_unit k x})`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_IN_COMPACT_IMP_CLOSED_DISCRETE THEN
  ASM_SIMP_TAC[HAUSDORFF_SPACE_IDELE_TOPOLOGY;
               LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY;
               TOPSPACE_IDELE_TOPOLOGY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_UNIT_ADELE_MAP];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (adele_map (k:A ring))
                  {x | ring_unit k x /\ adele_map k x IN c}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IDELE_MAP_FINITE_IN_COMPACT] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The idele norm. The normalized absolute value of an idele (z,a) is the    *)
(* product of the |z g| over the complex embeddings g (infinite_idele_norm   *)
(* k, each complex place counted through its two conjugate embeddings, as in *)
(* ANT's NUMBER_FIELD_PRODUCT_FORMULA) times the product of the              *)
(* N(P)^(-v_P(a)) over the finitely many nonzero primes P with v_P(a)        *)
(* nonzero (finite_idele_norm r, v_P being finite_adele_valuation of         *)
(* FLT/adeles.ml); idele_norm k is the product of the two, Neukirch's        *)
(* absolute norm (ch. VI, section 1, p. 361). Both factors are               *)
(* multiplicative and positive on the ideles. For the finite one the         *)
(* products are taken over the union of the two supports, with v_P(ab) =     *)
(* v_P(a) + v_P(b) (FINITE_IDELE_NORM_MUL), and it is 1 on the unit ideles.  *)
(* The infinite factor is continuous as a finite product of norms of         *)
(* projections; the finite one is locally constant, constant on each coset a *)
(* O-hat^* of the open subgroup of unit ideles, so the idele norm is         *)
(* continuous (CONTINUOUS_MAP_IDELE_NORM). It is 1 on the ideles with        *)
(* infinite part 1 and finite part in O-hat^* (IDELE_NORM_INTEGRAL_UNITS),   *)
(* and it has a continuous homomorphic section on the positive reals with    *)
(* finite part 1, r^(1/n) at each of the n complex embeddings                *)
(* (IDELE_NORM_CONTINUOUS_SECTION).                                          *)
(* By the product formula it is 1 on k^* (IDELE_NORM_ADELE_MAP).             *)
(* ------------------------------------------------------------------------- *)

let infinite_idele_norm = new_definition
 `infinite_idele_norm (k:A ring) (z:(A->complex)->complex) =
        product (complex_embeddings k) (\g. norm(z g))`;;

let finite_idele_norm = new_definition
 `finite_idele_norm (r:A ring) a =
        product {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                     ~(finite_adele_valuation r P a = &0)}
                (\P. &(ideal_norm r P) zpow --(finite_adele_valuation r P a))`;;

let idele_norm = new_definition
 `idele_norm (k:A ring) x =
        infinite_idele_norm k (FST x) *
        finite_idele_norm (ring_of_integers k) (SND x)`;;

let FINITE_IDELE_NORM_MUL = prove
 (`!r:A ring a b.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P))) /\
        ring_unit (finite_adele_ring r) a /\ ring_unit (finite_adele_ring r) b
        ==> finite_idele_norm r (ring_mul (finite_adele_ring r) a b) =
            finite_idele_norm r a * finite_idele_norm r b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})
        ==> finite_adele_valuation r P (ring_mul (finite_adele_ring r) a b) =
            finite_adele_valuation r P a + finite_adele_valuation r P b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ADELE_VALUATION_MUL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal r P /\ ~(P = {ring_0 r})
        ==> ~(&(ideal_norm r (P:A->bool)):real = &0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC(ARITH_RULE `1 <= n ==> ~(n = 0)`) THEN
    MATCH_MP_TAC IDEAL_NORM_POS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
             ~(finite_adele_valuation r P a = &0)} UNION
        {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
             ~(finite_adele_valuation r P b = &0)}` THEN
  SUBGOAL_THEN `FINITE(s:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_ADELE_VALUATION_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN s ==> prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
             ~(finite_adele_valuation r P c = &0)} SUBSET s
        ==> finite_idele_norm r c =
            product s (\P. &(ideal_norm r P) zpow
                           --(finite_adele_valuation r P c))`
  (LABEL_TAC "sup") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[finite_idele_norm] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC PRODUCT_SUPERSET THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `finite_adele_valuation (r:A ring) P c = &0`
     (fun th -> REWRITE_TAC[th; INT_NEG_0; REAL_ZPOW_0]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
         ~(finite_adele_valuation r P a = &0)} SUBSET s /\
    {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
         ~(finite_adele_valuation r P b = &0)} SUBSET s /\
    {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
         ~(finite_adele_valuation r P
            (ring_mul (finite_adele_ring r) a b) = &0)} SUBSET s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET_UNION] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "sup" (fun th ->
    MAP_EVERY (fun t -> MP_TAC(SPEC t th))
     [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `ring_mul (finite_adele_ring r) a
                (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[GSYM PRODUCT_MUL] THEN MATCH_MP_TAC PRODUCT_EQ THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_NEG_ADD; REAL_ZPOW_ADD]);;

let FINITE_IDELE_NORM_INTEGRAL_UNITS = prove
 (`!r:A ring u.
        dedekind_domain r /\
        ring_unit (subring_generated (finite_adele_ring r)
                                     (integral_finite_adeles r)) u
        ==> finite_idele_norm r u = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring r)
              (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (subring_generated (finite_adele_ring r)
                  (integral_finite_adeles r))
                (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    SIMP_TAC[RING_UNIT_SUBRING_GENERATED; INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_ADELE_VALUATION_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[finite_idele_norm] THEN
  SUBGOAL_THEN
   `{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r}) /\
         ~(finite_adele_valuation r P u = &0)} = {}`
   (fun th -> REWRITE_TAC[th; PRODUCT_CLAUSES]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]);;

let FINITE_IDELE_NORM_POS = prove
 (`!r:A ring a.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P))) /\
        ring_unit (finite_adele_ring r) a
        ==> &0 < finite_idele_norm r a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_idele_norm] THEN
  MATCH_MP_TAC PRODUCT_POS_LT THEN
  ASM_SIMP_TAC[FINITE_ADELE_VALUATION_FINITE; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_ZPOW_LT THEN
  REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> 1 <= n`] THEN
  MATCH_MP_TAC IDEAL_NORM_POS THEN ASM_SIMP_TAC[]);;

let CONTINUOUS_MAP_FINITE_IDELE_NORM = prove
 (`!r:A ring.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P)))
        ==> continuous_map (finite_idele_topology r,euclideanreal)
                           (finite_idele_norm r)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
  ASM_SIMP_TAC[TOPSPACE_FINITE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
  X_GEN_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | ring_unit (subring_generated (finite_adele_ring r)
                                      (integral_finite_adeles r)) x}
    subgroup_of unit_group(finite_adele_ring (r:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP_SUBRING_GENERATED];
    ALL_TAC] THEN
  EXISTS_TAC
   `left_coset (unit_group(finite_adele_ring (r:A ring)))
      (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      {x | ring_unit (subring_generated (finite_adele_ring r)
                                        (integral_finite_adeles r)) x}` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group(finite_adele_ring (r:A ring))`;
      `finite_idele_topology (r:A ring)`;
      `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `{x | ring_unit (subring_generated (finite_adele_ring r)
                                         (integral_finite_adeles (r:A ring)))
                      x}`]
     OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_FINITE_IDELES;
                 OPEN_IN_INTEGRAL_FINITE_IDELES; UNIT_GROUP; IN_ELIM_THM];
    MATCH_MP_TAC IN_LEFT_COSET_SELF THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    X_GEN_TAC `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (finite_adele_ring r)
                    (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_unit (subring_generated (finite_adele_ring r)
         (integral_finite_adeles r))
         (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      SIMP_TAC[RING_UNIT_SUBRING_GENERATED; INTEGRAL_FINITE_ADELES_SUBRING];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_IDELE_NORM_MUL; FINITE_IDELE_NORM_INTEGRAL_UNITS;
                 REAL_MUL_RID]]);;

let INFINITE_IDELE_NORM_MUL = prove
 (`!k:A ring z w.
        number_field k
        ==> infinite_idele_norm k (ring_mul (infinite_adele_ring k) z w) =
            infinite_idele_norm k z * infinite_idele_norm k w`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[infinite_idele_norm; INFINITE_ADELE_RING; GSYM PRODUCT_MUL;
               FINITE_COMPLEX_EMBEDDINGS] THEN
  MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[RESTRICTION; COMPLEX_NORM_MUL]);;

let INFINITE_IDELE_NORM_POS = prove
 (`!k:A ring z.
        number_field k /\ ring_unit (infinite_adele_ring k) z
        ==> &0 < infinite_idele_norm k z`,
  REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; infinite_idele_norm] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_POS_LT THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; COMPLEX_NORM_NZ]);;

let CONTINUOUS_MAP_INFINITE_IDELE_NORM = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map (infinite_idele_topology k,euclideanreal)
                           (infinite_idele_norm k)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[infinite_idele_norm] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
  REWRITE_TAC[infinite_idele_topology; infinite_adele_topology] THEN
  REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY) THEN
  MP_TAC(ISPECL [`\g:A->complex. (euclidean:(complex)topology)`;
                 `complex_embeddings (k:A ring)`; `g:A->complex`]
    CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[]);;

let IDELE_NORM_MUL = prove
 (`!k:A ring x y.
        number_field k /\
        ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
        ==> idele_norm k (ring_mul (adele_ring k) x y) =
            idele_norm k x * idele_norm k y`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING; PROD_RING] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_norm; FST; SND] THEN
  ASM_SIMP_TAC[INFINITE_IDELE_NORM_MUL; FINITE_IDELE_NORM_MUL;
               DEDEKIND_RING_OF_INTEGERS;
               RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
  REWRITE_TAC[REAL_MUL_AC]);;

let IDELE_NORM_POS = prove
 (`!k:A ring x.
        number_field k /\ ring_unit (adele_ring k) x ==> &0 < idele_norm k x`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_norm; FST; SND] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[INFINITE_IDELE_NORM_POS] THEN
  MATCH_MP_TAC FINITE_IDELE_NORM_POS THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
               RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]);;

let IDELE_NORM_INTEGRAL_UNITS = prove
 (`!k:A ring u.
        number_field k /\
        FST u = ring_1(infinite_adele_ring k) /\
        ring_unit
         (subring_generated (finite_adele_ring(ring_of_integers k))
                            (integral_finite_adeles(ring_of_integers k)))
         (SND u)
        ==> idele_norm k u = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_norm] THEN
  ASM_SIMP_TAC[FINITE_IDELE_NORM_INTEGRAL_UNITS; DEDEKIND_RING_OF_INTEGERS;
               REAL_MUL_RID] THEN
  ASM_SIMP_TAC[infinite_idele_norm; INFINITE_ADELE_RING] THEN
  MATCH_MP_TAC PRODUCT_EQ_1 THEN
  SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX; REAL_ABS_NUM]);;

let CONTINUOUS_MAP_IDELE_NORM = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map (idele_topology k,euclideanreal) (idele_norm k)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[idele_norm; idele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN
  REWRITE_TAC[CONTINUOUS_MAP_OF_FST; CONTINUOUS_MAP_OF_SND; ETA_AX] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_IDELE_NORM] THEN DISJ2_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_FINITE_IDELE_NORM THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
               RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]);;

let IDELE_NORM_CONTINUOUS_SECTION = prove
 (`!k:A ring.
        number_field k
        ==> ?s. group_homomorphism
                 (subgroup_generated (unit_group real_ring) {x | &0 < x},
                  unit_group(adele_ring k)) s /\
                continuous_map
                 (subtopology euclideanreal {x | &0 < x},idele_topology k) s /\
                !r. &0 < r
                    ==> idele_norm k (s r) = r /\
                        SND(s r) =
                        ring_1(finite_adele_ring(ring_of_integers k))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = CARD(complex_embeddings(k:A ring))` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS;
                 COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. &0 < r
        ==> ring_unit (infinite_adele_ring k)
             (RESTRICTION (complex_embeddings k)
                          (\g:A->complex. Cx(r rpow inv(&n))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_CX; CX_INJ;
                 RPOW_POS_LT; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  EXISTS_TAC
   `\r. (RESTRICTION (complex_embeddings k)
                     (\g:A->complex. Cx(r rpow inv(&n))),
         ring_1(finite_adele_ring(ring_of_integers(k:A ring))))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_POSITIVE_REALS] THEN
    REWRITE_TAC[UNIT_GROUP; SUBGROUP_GENERATED; IN_ELIM_THM;
                REAL_RING_CLAUSES] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[adele_ring; PROD_RING; FST; SND; PAIR_EQ] THEN
      SIMP_TAC[RING_MUL_LID; RING_1] THEN
      REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; GSYM CX_MUL; RPOW_MUL]];
    REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC THENL
     [REWRITE_TAC[infinite_idele_topology; infinite_adele_topology;
                  CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEANREAL_SUBTOPOLOGY; SUBSET;
                  FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[ring_unit]] THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:num) = 1 \/ i = 2` (DISJ_CASES_THEN SUBST1_TAC) THENL
       [ASM_ARITH_TAC;
        REWRITE_TAC[GSYM RE_DEF; RE_CX];
        REWRITE_TAC[GSYM IM_DEF; IM_CX; CONTINUOUS_MAP_REAL_CONST]] THEN
      REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_DROP_EQ_GEN;
                  CONTINUOUS_MAP_EUCLIDEAN; GSYM o_ASSOC] THEN
      REWRITE_TAC[GSYM REAL_CONTINUOUS_ON] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
      REWRITE_TAC[IN_ELIM_THM; REAL_LT_REFL];
      ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_FINITE_IDELE_TOPOLOGY;
                   DEDEKIND_RING_OF_INTEGERS; IN_ELIM_THM; RING_UNIT_1]];
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    REWRITE_TAC[idele_norm; FST; SND] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                   `ring_1(finite_adele_ring(ring_of_integers(k:A ring)))`]
                  FINITE_IDELE_NORM_INTEGRAL_UNITS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
      MESON_TAC[RING_UNIT_1; SUBRING_GENERATED];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_RID]] THEN
    REWRITE_TAC[infinite_idele_norm] THEN
    TRANS_TAC EQ_TRANS
     `product (complex_embeddings k) (\g:A->complex. r rpow inv(&n))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX] THEN
      ASM_SIMP_TAC[REAL_ABS_REFL; RPOW_POS_LE; REAL_LT_IMP_LE];
      ASM_SIMP_TAC[PRODUCT_CONST; FINITE_COMPLEX_EMBEDDINGS] THEN
      REWRITE_TAC[GSYM RPOW_POW] THEN
      ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE; REAL_MUL_LINV;
                   REAL_OF_NUM_EQ] THEN
      REWRITE_TAC[RPOW_POW; REAL_POW_1]]]);;

let IDELE_NORM_ADELE_MAP = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> idele_norm k (adele_map k x) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] NUMBER_FIELD_PRODUCT_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[idele_norm; adele_map; FST; SND; infinite_idele_norm;
              finite_idele_norm; RING_OF_INTEGERS] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN BINOP_TAC THENL
   [SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P
                (finite_adele_map (ring_of_integers k,k) I x) =
              dedekind_valuation (ring_of_integers k,k) I P (x:A)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ADELE_VALUATION_MAP THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; RING_OF_INTEGERS];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[PRODUCT_EQ]
     `(s:(A->bool)->bool) = t /\ (!P. P IN t ==> (f:(A->bool)->real) P = g P)
      ==> product s f = product t g`) THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN
      ASM_CASES_TAC
       `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})` THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[infinite_adele_map; RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* Norm-one ideles modulo k^*. The ideles of norm one form a closed set      *)
(* (CLOSED_IN_NORM_ONE_IDELES), and their quotient by the cosets of k^* is   *)
(* compact (COMPACT_SPACE_NORM_ONE_IDELE_QUOTIENT). The route is             *)
(* Minkowski's. Given an idele b of norm one, clear the denominators of its  *)
(* finite part by some d in the ring of integers (FINITE_ADELE_DENOMINATOR): *)
(* d b has an integral finite part, whose ideal j has norm the inverse of    *)
(* the finite norm of d b (INTEGRAL_IDELE_IDEAL, from                        *)
(* IDEAL_NORM_FACTORIZATION). NUMBER_FIELD_IDEAL_MINKOWSKI with the bounds l *)
(* |(d b)_g|, for l = 1 + sqrt|d_K|, gives a nonzero x in j with |g x| <= l  *)
(* |(d b)_g|, and y = d / x moves b to an idele with |(y b)_g| >= 1 / l at   *)
(* every infinite place and all valuations at most 0 (IDELE_MINKOWSKI). With *)
(* norm one this bounds the infinite components and the finite norm above    *)
(* (NORM_ONE_IDELE_BOUNDS, FINITE_IDELE_NORM_FACTOR_LE), so only finitely    *)
(* many patterns of valuations occur (FINITE_NORM_ONE_IDELE_PATTERNS, by     *)
(* NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM). The finite ideles with given    *)
(* valuations form a coset a O-hat^*, which is compact                       *)
(* (FINITE_IDELE_VALUATION_CLASS), and the infinite components lie in a      *)
(* compact annulus (COMPACT_IN_INFINITE_IDELE_ANNULUS). So a compact set of  *)
(* norm-one ideles meets every coset of k^* (NORM_ONE_IDELE_COMPACT_COVER),  *)
(* as for COMPACT_SPACE_ADELE_QUOTIENT in adele_ring.ml, and the quotient is *)
(* its continuous image.                                                     *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELE_VALUATION_CLASS = prove
 (`!r (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a
        ==> {b | ring_unit (finite_adele_ring r) b /\
                 !P. prime_ideal r P /\ ~(P = {ring_0 r})
                     ==> finite_adele_valuation r P b =
                         finite_adele_valuation r P a} =
            left_coset (unit_group(finite_adele_ring r)) a
             {x | ring_unit (subring_generated (finite_adele_ring r)
                                               (integral_finite_adeles r)) x}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; UNIT_GROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC `ring_mul (finite_adele_ring r)
                  (ring_inv (finite_adele_ring r) a)
                  (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
                   RING_MUL_RINV; RING_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `ring_mul (finite_adele_ring r) (ring_inv (finite_adele_ring r) a)
         (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     FINITE_ADELE_VALUATION_EQ_0) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `P:A->bool`;
      `ring_inv (finite_adele_ring r)
         (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     FINITE_ADELE_VALUATION_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_UNIT_INV;
                 FINITE_IDELE_COMPONENT_NONZERO; ETA_AX;
                 FINITE_ADELE_VALUATION_INV] THEN
    INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN
      `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring r)
                (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_unit (subring_generated (finite_adele_ring r)
                    (integral_finite_adeles r))
                  (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      SIMP_TAC[RING_UNIT_SUBRING_GENERATED; INTEGRAL_FINITE_ADELES_SUBRING];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_VALUATION_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `P:A->bool`;
      `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     FINITE_ADELE_VALUATION_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO] THEN
    INT_ARITH_TAC]);;

let COMPACT_IN_FINITE_IDELE_VALUATION_CLASS = prove
 (`!r (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P))) /\
        ring_unit (finite_adele_ring r) a
        ==> compact_in (finite_idele_topology r)
             {b | ring_unit (finite_adele_ring r) b /\
                  !P. prime_ideal r P /\ ~(P = {ring_0 r})
                      ==> finite_adele_valuation r P b =
                          finite_adele_valuation r P a}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FINITE_IDELE_VALUATION_CLASS] THEN
  REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `finite_idele_topology (r:A ring)` THEN
  ASM_SIMP_TAC[COMPACT_IN_INTEGRAL_FINITE_IDELES] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_FINITE_IDELES; CONTINUOUS_MAP_ID;
               CONTINUOUS_MAP_CONST; TOPSPACE_FINITE_IDELE_TOPOLOGY;
               IN_ELIM_THM]);;

(* Square preimages of compact sets of finite ideles are compact (helper for *)
(* COMPACT_IN_IDELE_SQUARE_PREIMAGE).                                        *)
let COMPACT_IN_FINITE_IDELE_SQUARE_PREIMAGE = prove
 (`!r:A ring C.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P))) /\
        compact_in (finite_idele_topology r) C
        ==> compact_in (finite_idele_topology r)
              {x | ring_unit (finite_adele_ring r) x /\
                   ring_mul (finite_adele_ring r) x x IN C}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!c:(A->bool)->(num->A->bool)#(num->A->bool)->bool. c IN C ==>
    ring_unit (finite_adele_ring r) c`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_IDELE_TOPOLOGY] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?fs. FINITE fs /\ fs SUBSET C /\
        !y:(A->bool)->(num->A->bool)#(num->A->bool)->bool. y IN C
               ==> ?c. c IN fs /\
                       !P. prime_ideal r P /\ ~(P = {ring_0 r})
                           ==> finite_adele_valuation r P y =
                               finite_adele_valuation r P c`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[compact_in]) THEN
    DISCH_THEN(MP_TAC o SPEC
     `IMAGE (\c:(A->bool)->(num->A->bool)#(num->A->bool)->bool. {b | ring_unit
       (finite_adele_ring r) b /\
                    !P. prime_ideal r P /\ ~(P = {ring_0 r})
                        ==> finite_adele_valuation r P b =
                            finite_adele_valuation r P c}) C`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC
         `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[FINITE_IDELE_VALUATION_CLASS] THEN
        MP_TAC(ISPECL [`unit_group(finite_adele_ring (r:A ring))`;
                       `finite_idele_topology (r:A ring)`;
                         `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                       `{x:(A->bool)->(num->A->bool)#(num->A->bool)->bool |
                         ring_unit (subring_generated (finite_adele_ring r)
                                 (integral_finite_adeles r)) x}`]
                      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
        ASM_SIMP_TAC[TOPOLOGICAL_GROUP_FINITE_IDELES;
                     OPEN_IN_INTEGRAL_FINITE_IDELES; UNIT_GROUP; IN_ELIM_THM];
        REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
          DISCH_TAC THEN EXISTS_TAC
            `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN
        `V:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)->bool`
          STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`\c:(A->bool)->(num->A->bool)#(num->A->bool)->bool. {b | ring_unit
         (finite_adele_ring r) b /\
                    !P. prime_ideal r P /\ ~(P = {ring_0 r})
                        ==> finite_adele_valuation r P b =
                            finite_adele_valuation r P c}`;
        `C:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
          `V:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)->bool`]
            FINITE_SUBSET_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; UNIONS_IMAGE; IN_ELIM_THM]) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\c:(A->bool)->(num->A->bool)#(num->A->bool)->bool. {b |
     ring_unit (finite_adele_ring r) b /\
                    !P. prime_ideal r P /\ ~(P = {ring_0 r})
                        ==> finite_adele_valuation r P b +
                            finite_adele_valuation r P b =
                            finite_adele_valuation r P c}) fs)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC
      THEN
    ASM_CASES_TAC
     `?x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. ring_unit
       (finite_adele_ring r) x /\
             !P. prime_ideal r P /\ ~(P = {ring_0 r})
                 ==> finite_adele_valuation r P x +
                     finite_adele_valuation r P x =
                     finite_adele_valuation r P c` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN
       `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC)
         THEN
      MP_TAC(ISPECL [`r:A ring`;
        `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
        COMPACT_IN_FINITE_IDELE_VALUATION_CLASS) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC
        `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      ASM_CASES_TAC `ring_unit (finite_adele_ring r)
        (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_SMT_TAC[INT_ARITH `!a b c:int. a = b /\ b + b = c ==> a + a = c`;
                    INT_ARITH `!a b c:int. a + a = c /\ b + b = c ==> a = b`];
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN DISCH_TAC THEN
      MATCH_MP_TAC(MESON[COMPACT_IN_EMPTY]
       `s = {} ==> compact_in
         (top:((A->bool)->(num->A->bool)#(num->A->bool)->bool)topology) s`)
           THEN
      ASM SET_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; UNIONS_IMAGE] THEN
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN STRIP_TAC
      THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (finite_adele_ring r) x
      (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FINITE_ADELE_VALUATION_MUL THEN
    ASM_SIMP_TAC[FINITE_IDELE_COMPONENT_NONZERO; RING_UNIT_IN_CARRIER];
    MP_TAC(ISPECL [`\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. ring_mul
      (finite_adele_ring r) x x`;
                   `finite_idele_topology (r:A ring)`;
                   `finite_idele_topology (r:A ring)`;
                    `C:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
                  CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`unit_group(finite_adele_ring (r:A ring))`;
                     `finite_idele_topology (r:A ring)`;
                     `finite_idele_topology (r:A ring)`;
                     `\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x`;
                       `\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x`]
                         CONTINUOUS_MAP_GROUP_MUL) THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_FINITE_IDELES; CONTINUOUS_MAP_ID;
                   UNIT_GROUP];
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
      ASM_SIMP_TAC[HAUSDORFF_SPACE_FINITE_IDELE_TOPOLOGY]]]);;

let FINITE_IDELE_NORM_FACTOR_LE = prove
 (`!r:A ring a.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P))) /\
        ring_unit (finite_adele_ring r) a /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> finite_adele_valuation r P a <= &0)
        ==> &1 <= finite_idele_norm r a /\
            !P. prime_ideal r P /\ ~(P = {ring_0 r})
                ==> &(ideal_norm r P) zpow --(finite_adele_valuation r P a) <=
                    finite_idele_norm r a`,
  let lemma = prove
   (`!s f:K->real.
          FINITE s /\ (!x. x IN s ==> &1 <= f x)
          ==> &1 <= product s f /\ !a. a IN s ==> f a <= product s f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!t. t SUBSET s ==> &1 <= product t (f:K->real)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS
       `product t (\x:K. &1)` THEN
      CONJ_TAC THENL [REWRITE_TAC[PRODUCT_ONE; REAL_LE_REFL]; ALL_TAC] THEN
      MATCH_MP_TAC PRODUCT_LE THEN
      CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POS] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUBSET_REFL] THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP PRODUCT_DELETE
             (CONJ (ASSUME `FINITE(s:K->bool)`) th))]) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&1 <= x:real ==> &0 <= x`) THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN SET_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q. prime_ideal r Q /\ ~(Q = {ring_0 r})
        ==> &1 <= &(ideal_norm r Q) zpow
                  --(finite_adele_valuation r Q
                      (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&0 <= --(finite_adele_valuation r Q
                (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
    MP_TAC THENL
     [MATCH_MP_TAC(INT_ARITH `x:int <= &0 ==> &0 <= --x`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= &(ideal_norm r (Q:A->bool)):real` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC IDEAL_NORM_POS THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SPEC_TAC(`--(finite_adele_valuation r Q
                (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`,
             `n:int`) THEN
    SPEC_TAC(`&(ideal_norm r (Q:A->bool)):real`, `x:real`) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[REAL_ZPOW_NUM] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~(finite_adele_valuation r P
             (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) = &0)}`;
    `\P. &(ideal_norm r P) zpow
         --(finite_adele_valuation r P
             (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
   lemma) THEN
  ASM_SIMP_TAC[FINITE_ADELE_VALUATION_FINITE; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM finite_idele_norm] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `finite_adele_valuation r P
     (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) = &0` THEN
  ASM_SIMP_TAC[INT_NEG_0; REAL_ZPOW_0]);;

let COMPACT_IN_INFINITE_IDELE_ANNULUS = prove
 (`!k:A ring e R.
        &0 < e
        ==> compact_in (infinite_idele_topology k)
             {z | z IN ring_carrier(infinite_adele_ring k) /\
                  !g. g IN complex_embeddings k
                      ==> e <= norm(z g) /\ norm(z g) <= R}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[infinite_idele_topology; COMPACT_IN_SUBTOPOLOGY] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_UNIT_INFINITE_ADELE_RING] THEN
    X_GEN_TAC `z:(A->complex)->complex` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_CASES_TAC `(z:(A->complex)->complex) g = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier(infinite_adele_ring k) /\
         !g. g IN complex_embeddings k ==> e <= norm(z g) /\ norm(z g) <= R} =
    {z | z IN topspace(infinite_adele_topology (k:A ring)) /\
         RESTRICTION (complex_embeddings k) (\g. norm(z g)) IN
         cartesian_product (complex_embeddings k) (\g. {x | x >= e})} INTER
    {z | z IN ring_carrier(infinite_adele_ring k) /\
         !g. g IN complex_embeddings k ==> norm(z g) <= R}`
  SUBST1_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[topological_ring]
                 TOPOLOGICAL_RING_INFINITE_ADELE_RING] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTER; RESTRICTION_IN_CARTESIAN_PRODUCT;
                real_ge] THEN
    MESON_TAC[];
    MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN
    REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX] THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `product_topology (complex_embeddings (k:A ring))
                                 (\g. euclideanreal)` THEN
    REWRITE_TAC[CLOSED_IN_CARTESIAN_PRODUCT; GSYM REAL_CLOSED_IN;
                REAL_CLOSED_HALFSPACE_GE] THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
    REWRITE_TAC[infinite_adele_topology] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    MP_TAC(ISPECL [`\g:A->complex. (euclidean:(complex)topology)`;
                   `complex_embeddings (k:A ring)`; `g:A->complex`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[]]);;

(* Square preimages of compact sets of infinite ideles are compact (helper   *)
(* for COMPACT_IN_IDELE_SQUARE_PREIMAGE).                                    *)
let COMPACT_IN_INFINITE_IDELE_SQUARE_PREIMAGE = prove
 (`!k:A ring C.
        number_field k /\ compact_in (infinite_idele_topology k) C
        ==> compact_in (infinite_idele_topology k)
              {z | ring_unit (infinite_adele_ring k) z /\
                   ring_mul (infinite_adele_ring k) z z IN C}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `f = \z:(A->complex)->complex.
     sum (complex_embeddings k) (\g. norm(z g) + inv(norm(z g)))` THEN
  SUBGOAL_THEN
   `continuous_map (infinite_idele_topology (k:A ring),euclideanreal) f`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `continuous_map (infinite_idele_topology (k:A ring),euclideanreal)
        (\z:(A->complex)->complex. norm(z g))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
      REWRITE_TAC[infinite_idele_topology] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[infinite_adele_topology] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MP_TAC(ISPECL [`(\g:A->complex. (euclidean:(complex)topology))`;
                     `complex_embeddings (k:A ring)`;
                     `g:A->complex`] CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN
    ASM_REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_UNIT_INFINITE_ADELE_RING; COMPLEX_NORM_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?B. !z. z IN C ==> abs((f:((A->complex)->complex)->real) z) <= B`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`infinite_idele_topology (k:A ring)`; `euclideanreal`;
                   `f:((A->complex)->complex)->real`;
                   `C:((A->complex)->complex)->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEANREAL; MBOUNDED_REAL_EUCLIDEAN_METRIC;
                    real_bounded] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `{z | z IN ring_carrier(infinite_adele_ring k) /\
         !g. g IN complex_embeddings k
             ==> inv(sqrt(abs B + &1)) <= norm(z g) /\
                 norm((z:(A->complex)->complex) g) <= sqrt(abs B + &1)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_INFINITE_IDELE_ANNULUS THEN
    MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC SQRT_POS_LT THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `u:(A->complex)->complex` THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_UNIT_INFINITE_ADELE_RING]; ALL_TAC] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ABBREV_TAC `w = ring_mul (infinite_adele_ring k) u
                              (u:(A->complex)->complex)` THEN
    SUBGOAL_THEN `(w:(A->complex)->complex) g = u g * u g` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm((u:(A->complex)->complex) g)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_INFINITE_ADELE_RING; COMPLEX_NORM_NZ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\g:A->complex. norm((w:(A->complex)->complex) g) +
                                   inv(norm(w g))`;
                   `(f:((A->complex)->complex)->real) w`;
                   `complex_embeddings(k:A ring)`] SUM_POS_BOUND) THEN
    EXPAND_TAC "f" THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; REAL_LE_REFL; NORM_POS_LE;
                 REAL_LE_INV_EQ; REAL_LE_ADD] THEN
    DISCH_THEN(MP_TAC o SPEC `g:A->complex`) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:(A->complex)->complex`) THEN
    EXPAND_TAC "f" THEN ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    ABBREV_TAC `n = norm((u:(A->complex)->complex) g)` THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `n pow 2 <= abs B + &1 /\ inv n pow 2 <= abs B + &1`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_2; GSYM REAL_INV_MUL] THEN
      MP_TAC(SPEC `n * n:real` REAL_LE_INV_EQ) THEN
      MP_TAC(SPEC `n * n:real` REAL_LE_SQUARE) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_LE_RSQRT];
      ASM_SIMP_TAC[REAL_LE_RSQRT]];
    MP_TAC(ISPECL [`\z:(A->complex)->complex.
                      ring_mul (infinite_adele_ring k) z z`;
                   `infinite_idele_topology (k:A ring)`;
                   `infinite_idele_topology (k:A ring)`;
                   `C:((A->complex)->complex)->bool`]
                  CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`unit_group(infinite_adele_ring (k:A ring))`;
                     `infinite_idele_topology (k:A ring)`;
                     `infinite_idele_topology (k:A ring)`;
                     `\z:(A->complex)->complex. z`;
                     `\z:(A->complex)->complex. z`] CONTINUOUS_MAP_GROUP_MUL)
                       THEN
      REWRITE_TAC[TOPOLOGICAL_GROUP_INFINITE_IDELES; CONTINUOUS_MAP_ID;
                  UNIT_GROUP];
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
      ASM_REWRITE_TAC[HAUSDORFF_SPACE_INFINITE_IDELE_TOPOLOGY]]]);;

(* The square preimage {u | u^2 IN C} of a compact set C of ideles is        *)
(* compact.                                                                  *)
let COMPACT_IN_IDELE_SQUARE_PREIMAGE = prove
 (`!k:A ring C.
        number_field k /\ compact_in (idele_topology k) C
        ==> compact_in (idele_topology k)
              {u | ring_unit (adele_ring k) u /\
                   group_pow (unit_group(adele_ring k)) u 2 IN C}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `{x | ring_unit (infinite_adele_ring k) x /\
         ring_mul (infinite_adele_ring k) x x IN
         IMAGE FST (C:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool)}
    CROSS
    {y | ring_unit (finite_adele_ring (ring_of_integers k)) y /\
         ring_mul (finite_adele_ring (ring_of_integers k)) y y IN
         IMAGE SND C}` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[idele_topology; COMPACT_IN_CROSS] THEN
    REPEAT DISJ2_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_INFINITE_IDELE_SQUARE_PREIMAGE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[idele_topology; CONTINUOUS_MAP_FST];
      MATCH_MP_TAC COMPACT_IN_FINITE_IDELE_SQUARE_PREIMAGE THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                   RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[idele_topology; CONTINUOUS_MAP_SND]];
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`x:(A->complex)->complex`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_pow (unit_group(prod_ring (infinite_adele_ring k)
                 (finite_adele_ring (ring_of_integers k)))) (x,y) 2 =
      (ring_mul (infinite_adele_ring k) x x,
       ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) y y)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [ASM_SIMP_TAC[GROUP_POW_2; UNIT_GROUP; IN_ELIM_THM;
                   RING_UNIT_PROD_RING] THEN
      REWRITE_TAC[PROD_RING] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THEN
      EXISTS_TAC `(ring_mul (infinite_adele_ring (k:A ring)) x x,
                   ring_mul (finite_adele_ring (ring_of_integers k)) y y)` THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`\u:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
        group_pow (unit_group(adele_ring k)) u 2`;
      `idele_topology (k:A ring)`; `idele_topology (k:A ring)`;
      `C:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool`]
     CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`unit_group(adele_ring (k:A ring))`;
        `idele_topology (k:A ring)`; `idele_topology (k:A ring)`;
        `\u:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool). u`;
        `\u:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool). u`]
       CONTINUOUS_MAP_GROUP_MUL) THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; CONTINUOUS_MAP_ID] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] CONTINUOUS_MAP_EQ) THEN
      ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM; GROUP_POW_2;
                   UNIT_GROUP];
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
      ASM_SIMP_TAC[HAUSDORFF_SPACE_IDELE_TOPOLOGY]]]);;

let CLOSED_IN_NORM_ONE_IDELES = prove
 (`!k:A ring.
        number_field k
        ==> closed_in (idele_topology k)
             {x | ring_unit (adele_ring k) x /\ idele_norm k x = &1}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`idele_norm (k:A ring)`; `idele_topology (k:A ring)`;
                 `euclideanreal`; `{&1:real}`]
    CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; TOPSPACE_IDELE_TOPOLOGY;
               GSYM REAL_CLOSED_IN; REAL_CLOSED_SING; IN_ELIM_THM;
               IN_SING]);;

let INTEGRAL_IDELE_IDEAL = prove
 (`!k:A ring f.
        number_field k /\
        ring_unit (finite_adele_ring (ring_of_integers k)) f /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> &0 <= finite_adele_valuation (ring_of_integers k) P f)
        ==> ?j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                     ==> &(ideal_valuation (ring_of_integers k) P j) =
                         finite_adele_valuation (ring_of_integers k) P f) /\
                finite_idele_norm (ring_of_integers k) f *
                &(ideal_norm (ring_of_integers k) j) = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> FINITE(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
            ~(&(ideal_norm (ring_of_integers k) P):real = &0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
      DISCH_TAC THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN
      MATCH_MP_TAC(ARITH_RULE `1 <= n ==> ~(n = 0)`) THEN
      MATCH_MP_TAC IDEAL_NORM_POS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `O = ring_of_integers(k:A ring)` THEN
  SUBGOAL_THEN `dedekind_domain(O:A ring) /\ ring_0 O = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {P | prime_ideal O P /\ ~(P = {ring_0 k}) /\
             ~(finite_adele_valuation O P
                (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool) = &0)}` THEN
  SUBGOAL_THEN `FINITE(s:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    UNDISCH_TAC `ring_0 O = ring_0(k:A ring)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[FINITE_ADELE_VALUATION_FINITE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:A ring`;
    `\P. num_of_int(finite_adele_valuation O P
           (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
   IDEAL_OF_VALUATIONS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC
     `~(num_of_int(finite_adele_valuation O P
          (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) = 0)` THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC
   `j = ideal_of_valuations O
          (\P. num_of_int(finite_adele_valuation O P
                (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))` THEN
  STRIP_TAC THEN EXISTS_TAC `j:A->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_norm O j =
    nproduct s (\P. ideal_norm O P EXP ideal_valuation O P (j:A->bool))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`O:A ring`; `j:A->bool`] IDEAL_NORM_FACTORIZATION) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [EXPAND_TAC "O" THEN MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "s" THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[TAUT `(p /\ q /\ r <=> p /\ q /\ s) <=>
                      (p /\ q ==> (r <=> s))`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`O:A ring`; `P:A->bool`; `j:A->bool`]
      IDEAL_VALUATION_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GEN_REWRITE_RULE I
      [TAUT `(a <=> ~b) <=> (b <=> ~a)`] th]) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 <= finite_adele_valuation O P
                   (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`finite_adele_valuation O P
               (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`,
             `v:int`) THEN
    REWRITE_TAC[GSYM INT_FORALL_POS; NUM_OF_INT_OF_NUM; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_NPRODUCT; finite_idele_norm] THEN
  ASM_SIMP_TAC[GSYM PRODUCT_MUL] THEN MATCH_MP_TAC PRODUCT_EQ_1 THEN
  EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&0 <= finite_adele_valuation O P
                 (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&(ideal_norm O (P:A->bool)):real = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_POW; GSYM REAL_ZPOW_NUM; INT_OF_NUM_OF_INT;
               GSYM REAL_ZPOW_ADD; INT_ADD_LINV; REAL_ZPOW_0]);;

let IDELE_MINKOWSKI = prove
 (`!k:A ring.
        number_field k
        ==> ?c. &0 < c /\
                !z f. ring_unit (infinite_adele_ring k) z /\
                      ring_unit (finite_adele_ring (ring_of_integers k)) f /\
                      infinite_idele_norm k z *
                      finite_idele_norm (ring_of_integers k) f = &1
                      ==> ?y. ring_unit k y /\
                              (!g. g IN complex_embeddings k
                                   ==> c <= norm(g y * z g)) /\
                              (!P. prime_ideal (ring_of_integers k) P /\
                                   ~(P = {ring_0 k})
                                   ==> dedekind_valuation
                                        (ring_of_integers k,k) I P y +
                                       finite_adele_valuation
                                        (ring_of_integers k) P f <= &0)`,
  let ineq_lemma = prove
   (`!l A B C D:real.
          &0 < l /\ &0 < C /\ A * C = D /\ C <= l * (D * B)
          ==> inv l <= A * B`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= l * (A * B:real)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `C:real` THEN
      ASM_REWRITE_TAC[REAL_MUL_LID;
                      REAL_ARITH `(l * (A * B)) * C:real = l * ((A * C) * B)`];
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM REAL_MUL_LID] THEN
      REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      REWRITE_TAC[REAL_MUL_AC]])
  and int_lemma = INT_ARITH
   `!a b d f:int. a = d + f /\ a <= b ==> (d - b) + f <= &0` in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `l = &1 + sqrt(abs(real_of_int(number_field_discriminant (k:A ring))))` THEN
  SUBGOAL_THEN `&1 <= l /\
                sqrt(abs(real_of_int(number_field_discriminant (k:A ring))))
                <= l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN
    MP_TAC(SPEC `abs(real_of_int(number_field_discriminant (k:A ring)))`
      SQRT_POS_LE) THEN
    REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `inv l:real` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(A->complex)->complex`;
    `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_ADELE_DENOMINATOR) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; I_THM; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k /\ ring_unit k d` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]];
    ALL_TAC] THEN
  ABBREV_TAC
   `f' = ring_mul (finite_adele_ring (ring_of_integers k))
          (finite_adele_map (ring_of_integers k,k) I (d:A))
          (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers k))
              (finite_adele_map (ring_of_integers k,k) I (d:A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers k))
              (f':(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f'" THEN ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})
        ==> finite_adele_valuation (ring_of_integers k) P f' =
            dedekind_valuation (ring_of_integers k,k) I P d +
            finite_adele_valuation (ring_of_integers k) P f`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                   `finite_adele_map (ring_of_integers k,k) I (d:A)`;
                   `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_VALUATION_MUL) THEN
    ASM_SIMP_TAC[ETA_AX; RING_UNIT_IN_CARRIER;
                 FINITE_IDELE_COMPONENT_NONZERO] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC FINITE_ADELE_VALUATION_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})
        ==> &0 <= finite_adele_valuation (ring_of_integers k) P f'`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    UNDISCH_TAC
     `(f':(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      integral_finite_adeles (ring_of_integers k)` THEN
    REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                   `f':(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_VALUATION_INTEGRAL) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `f':(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    INTEGRAL_IDELE_IDEAL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `z' = ring_mul (infinite_adele_ring k) (infinite_adele_map k (d:A))
                  (z:(A->complex)->complex)` THEN
  SUBGOAL_THEN `ring_unit (infinite_adele_ring k) (z':(A->complex)->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "z'" THEN MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> (z':(A->complex)->complex) g = g(d:A) * z g`
  ASSUME_TAC THENL
   [EXPAND_TAC "z'" THEN
    SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION; infinite_adele_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `infinite_idele_norm k (z':(A->complex)->complex) =
    &(ideal_norm (ring_of_integers k) j)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `infinite_idele_norm k (z':(A->complex)->complex) *
      finite_idele_norm (ring_of_integers k) f' = &1`
    MP_TAC THENL
     [MAP_EVERY EXPAND_TAC ["z'"; "f'"] THEN
      ASM_SIMP_TAC[INFINITE_IDELE_NORM_MUL; FINITE_IDELE_NORM_MUL;
                   RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
      MP_TAC(ISPECL [`k:A ring`; `d:A`] IDELE_NORM_ADELE_MAP) THEN
      ASM_REWRITE_TAC[idele_norm; adele_map; FST; SND] THEN
      UNDISCH_TAC
       `infinite_idele_norm k (z:(A->complex)->complex) *
        finite_idele_norm (ring_of_integers k)
         (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool) = &1` THEN
      CONV_TAC REAL_RING;
      UNDISCH_TAC
       `finite_idele_norm (ring_of_integers (k:A ring))
         (f':(A->bool)->(num->A->bool)#(num->A->bool)->bool) *
        &(ideal_norm (ring_of_integers k) j) = &1` THEN
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `j:A->bool`;
                 `\g. l * norm((z':(A->complex)->complex) g)`]
    NUMBER_FIELD_IDEAL_MINKOWSKI) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LT_MUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_NZ] THEN
      UNDISCH_TAC
       `ring_unit (infinite_adele_ring k) (z':(A->complex)->complex)` THEN
      ASM_SIMP_TAC[RING_UNIT_INFINITE_ADELE_RING];
      MAP_EVERY X_GEN_TAC [`g:A->complex`; `h:A->complex`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `h:A->complex`]
        COMPLEX_EMBEDDINGS_NORM_EQ) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `ring_unit (infinite_adele_ring k) (z':(A->complex)->complex)` THEN
      REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                  IN_ELIM_THM] THEN
      STRIP_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [MATCH_MP th (ASSUME `(g:A->complex) IN complex_embeddings k`)]) THEN
      REWRITE_TAC[COMPLEX_NORM_CNJ];
      SUBGOAL_THEN `FINITE(complex_embeddings(k:A ring))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> SIMP_TAC[PRODUCT_MUL; PRODUCT_CONST; th] THEN
                              ASSUME_TAC th) THEN
      REWRITE_TAC[GSYM infinite_idele_norm] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_POS] THEN
      TRANS_TAC REAL_LE_TRANS `l:real` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`1`; `CARD(complex_embeddings(k:A ring))`; `l:real`]
        REAL_POW_MONO) THEN
      ASM_SIMP_TAC[REAL_POW_1; ARITH_RULE `1 <= n <=> ~(n = 0)`; CARD_EQ_0;
                   COMPLEX_EMBEDDINGS_NONEMPTY]];
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier(ring_of_integers k) /\ x IN ring_carrier k /\
    ring_unit k x`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_div k (d:A) x` THEN ASM_SIMP_TAC[RING_UNIT_DIV] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC ineq_lemma THEN
    EXISTS_TAC `norm((g:A->complex) x)` THEN
    EXISTS_TAC `norm((g:A->complex) d)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NORM_POS; NUMBER_FIELD_IMP_FIELD];
      REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`ring_div k (d:A) x`; `x:A`] o
        REWRITE_RULE[COMPLEX_RING_CLAUSES] o
        MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[RING_DIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                   RING_MUL_RID];
      UNDISCH_TAC
       `!g. g IN complex_embeddings k
            ==> norm((g:A->complex) x) <=
                l * norm((z':(A->complex)->complex) g)` THEN
      DISCH_THEN(MP_TAC o SPEC `g:A->complex`) THEN
      ASM_SIMP_TAC[COMPLEX_NORM_MUL]];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`; `d:A`; `x:A`] DEDEKIND_VALUATION_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`; `x:A`] DEDEKIND_VALUATION_IMAGE) THEN
  ASM_REWRITE_TAC[I_THM; RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC int_lemma THEN
  EXISTS_TAC `&(ideal_valuation (ring_of_integers k) P (j:A->bool)):int` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[INT_OF_NUM_LE]] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                 `ideal_generated (ring_of_integers k) {x:A}`; `j:A->bool`]
    DEDEKIND_IDEAL_SUBSET_VALUATION) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
                  RING_OF_INTEGERS] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM SET_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NORM_ONE_IDELE_BOUNDS = prove
 (`!k:A ring c z f.
        number_field k /\ &0 < c /\ c <= &1 /\
        ring_unit (finite_adele_ring (ring_of_integers k)) f /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> finite_adele_valuation (ring_of_integers k) P f <= &0) /\
        (!g. g IN complex_embeddings k ==> c <= norm(z g)) /\
        infinite_idele_norm k z * finite_idele_norm (ring_of_integers k) f =
        &1
        ==> (!g. g IN complex_embeddings k
                 ==> norm(z g) <= inv(c pow CARD(complex_embeddings k))) /\
            finite_idele_norm (ring_of_integers k) f <=
            inv(c pow CARD(complex_embeddings k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(complex_embeddings(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                 `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_IDELE_NORM_FACTOR_LE) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
               RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `nf = finite_idele_norm (ring_of_integers k)
                   (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  SUBGOAL_THEN `&0 < (c:real) pow CARD(complex_embeddings(k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET complex_embeddings k
        ==> (c:real) pow CARD(complex_embeddings(k:A ring)) <=
            product s (\g. norm((z:(A->complex)->complex) g))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(s:(A->complex)->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(c:real) pow CARD(s:(A->complex)->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[CARD_SUBSET] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[GSYM PRODUCT_CONST] THEN MATCH_MP_TAC PRODUCT_LE THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM SET_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `infinite_idele_norm k (z:(A->complex)->complex) <= &1`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `infinite_idele_norm k (z:(A->complex)->complex) * nf` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[REAL_LE_REFL]] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[infinite_idele_norm] THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `infinite_idele_norm k (z:(A->complex)->complex)`
    THEN ASM_REWRITE_TAC[infinite_idele_norm] THEN
    MP_TAC(ISPECL [`\g. norm((z:(A->complex)->complex) g)`;
                   `complex_embeddings(k:A ring)`; `g:A->complex`]
      PRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN SET_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `complex_embeddings(k:A ring)`) THEN
    REWRITE_TAC[SUBSET_REFL; GSYM infinite_idele_norm] THEN
    DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `nf * infinite_idele_norm k (z:(A->complex)->complex)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[REAL_MUL_SYM; REAL_LE_REFL] THEN
      UNDISCH_TAC
       `infinite_idele_norm k (z:(A->complex)->complex) * nf = &1` THEN
      REAL_ARITH_TAC]]);;

let FINITE_NORM_ONE_IDELE_PATTERNS = prove
 (`!k:A ring R.
        number_field k
        ==> FINITE
             {e | ?f. ring_unit (finite_adele_ring (ring_of_integers k)) f /\
                      (!P. prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k})
                           ==> finite_adele_valuation (ring_of_integers k) P f
                               <= &0) /\
                      finite_idele_norm (ring_of_integers k) f <= R /\
                      e = \P. if prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k})
                              then finite_adele_valuation
                                    (ring_of_integers k) P f
                              else &0}`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `M:num` (SPEC `R:real` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{e:(A->bool)->int |
      (!P. P IN {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ideal_norm (ring_of_integers k) P <= M}
           ==> e P IN IMAGE (\m. --(&m)) (0..M)) /\
      (!P. ~(P IN {P | prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k}) /\
                       ideal_norm (ring_of_integers k) P <= M})
           ==> e P = &0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_FUNSPACE THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                     ideal_norm (ring_of_integers (k:A ring)) j <= M}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `e:(A->bool)->int` THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                 `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_IDELE_NORM_FACTOR_LE) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
               RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `P:A->bool` THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers k) (P:A->bool)` THEN
  ASM_CASES_TAC `P = {ring_0(k:A ring)}` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&0 <= --(finite_adele_valuation (ring_of_integers k) P
              (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  MP_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `x:int <= &0 ==> &0 <= --x`) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM INT_OF_NUM_EXISTS]] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  SUBGOAL_THEN
   `finite_adele_valuation (ring_of_integers k) P
     (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool) = --(&m)`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ideal_norm (ring_of_integers k) (P:A->bool) EXP m <= M`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    TRANS_TAC REAL_LE_TRANS `R:real` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `finite_idele_norm (ring_of_integers k)
       (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `--(finite_adele_valuation (ring_of_integers k) P
          (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) = &m` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_ZPOW_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= ideal_norm (ring_of_integers k) (P:A->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 <= n <=> 1 < n`] THEN
    MATCH_MP_TAC IDEAL_NORM_GT_1 THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS;
                 RING_OF_INTEGERS] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    SIMP_TAC[PROPER_IDEAL_ALT];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_NUMSEG; INT_NEG_EQ_0; INT_OF_NUM_EQ;
              INT_EQ_NEG2; LE_0] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `m:num` THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `m:num` LT_POW2_REFL) THEN
    MP_TAC(SPECL [`2`; `ideal_norm (ring_of_integers k) (P:A->bool)`; `m:num`]
      EXP_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LE] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN
    MP_TAC(SPECL [`ideal_norm (ring_of_integers k) (P:A->bool)`; `1`; `m:num`]
      LE_EXP) THEN
    ASM_SIMP_TAC[EXP_1; ARITH_RULE `2 <= n ==> ~(n = 0) /\ ~(n = 1)`;
                 ARITH_RULE `~(m = 0) ==> 1 <= m`] THEN
    ASM_ARITH_TAC]);;

let NORM_ONE_IDELE_COMPACT_COVER = prove
 (`!k:A ring.
        number_field k
        ==> ?w. compact_in (idele_topology k) w /\
                w SUBSET {x | ring_unit (adele_ring k) x /\
                              idele_norm k x = &1} /\
                !b. ring_unit (adele_ring k) b /\ idele_norm k b = &1
                    ==> ?y. ring_unit k y /\
                            ring_mul (adele_ring k) (adele_map k y) b IN w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c0:real` STRIP_ASSUME_TAC o
    MATCH_MP IDELE_MINKOWSKI) THEN
  ABBREV_TAC `c = min (c0:real) (&1)` THEN
  SUBGOAL_THEN `&0 < (c:real) /\ c <= &1 /\ c <= c0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `R = inv((c:real) pow CARD(complex_embeddings(k:A ring)))` THEN
  ABBREV_TAC
   `pats = {e | ?f. ring_unit (finite_adele_ring (ring_of_integers k)) f /\
                    (!P. prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})
                         ==> finite_adele_valuation (ring_of_integers k) P f
                             <= &0) /\
                    finite_idele_norm (ring_of_integers k) f <= R /\
                    e = \P. if prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 (k:A ring)})
                            then finite_adele_valuation
                                  (ring_of_integers k) P f
                            else &0}` THEN
  SUBGOAL_THEN `FINITE(pats:((A->bool)->int)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "pats" THEN ASM_SIMP_TAC[FINITE_NORM_ONE_IDELE_PATTERNS];
    ALL_TAC] THEN
  EXISTS_TAC
   `{x | ring_unit (adele_ring k) x /\ idele_norm k x = &1} INTER
    ({z | z IN ring_carrier(infinite_adele_ring k) /\
          !g. g IN complex_embeddings k
              ==> c <= norm(z g) /\ norm(z g) <= R} CROSS
     UNIONS (IMAGE (\e. {f | ring_unit (finite_adele_ring (ring_of_integers k))
                                       f /\
                             !P. prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 (k:A ring)})
                                 ==> finite_adele_valuation
                                      (ring_of_integers k) P f = e P})
                   pats))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN
    ASM_SIMP_TAC[CLOSED_IN_NORM_ONE_IDELES] THEN
    REWRITE_TAC[idele_topology; COMPACT_IN_CROSS] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[COMPACT_IN_INFINITE_IDELE_ANNULUS] THEN
    MATCH_MP_TAC COMPACT_IN_UNIONS THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN EXPAND_TAC "pats" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `e:(A->bool)->int` THEN
    DISCH_THEN(X_CHOOSE_THEN
      `f0:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                   `f0:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      COMPACT_IN_FINITE_IDELE_VALUATION_CLASS) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                 RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(A->complex)->complex`;
    `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
  REWRITE_TAC[GSYM adele_ring] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`z:(A->complex)->complex`;
    `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] o
   check (is_forall o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `idele_norm k ((z:(A->complex)->complex),
                    (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
      &1` THEN
    REWRITE_TAC[idele_norm; FST; SND];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k /\ ~(y = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit k (y:A)` THEN
    ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k)
      (ring_mul (adele_ring k) (adele_map k (y:A))
         ((z:(A->complex)->complex),
          (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool))) /\
    idele_norm k (ring_mul (adele_ring k) (adele_map k y) (z,f)) = &1`
  MP_TAC THENL
   [SUBGOAL_THEN
     `ring_unit (adele_ring (k:A ring))
        ((z:(A->complex)->complex),
         (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_ADELE_MAP; IDELE_NORM_MUL;
                 IDELE_NORM_ADELE_MAP; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (adele_map k (y:A))
      ((z:(A->complex)->complex),
       (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
    ring_mul (infinite_adele_ring k) (infinite_adele_map k y) z,
    ring_mul (finite_adele_ring (ring_of_integers k))
      (finite_adele_map (ring_of_integers k,k) I y) f`
  SUBST1_TAC THENL [REWRITE_TAC[adele_ring; adele_map; PROD_RING]; ALL_TAC] THEN
  ABBREV_TAC
   `z1 = ring_mul (infinite_adele_ring k) (infinite_adele_map k (y:A))
                  (z:(A->complex)->complex)` THEN
  ABBREV_TAC
   `f1 = ring_mul (finite_adele_ring (ring_of_integers k))
          (finite_adele_map (ring_of_integers k,k) I (y:A))
          (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
  REWRITE_TAC[GSYM adele_ring; idele_norm; FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> (z1:(A->complex)->complex) g = g(y:A) * z g`
  ASSUME_TAC THENL
   [EXPAND_TAC "z1" THEN
    SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION; infinite_adele_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers k))
              (finite_adele_map (ring_of_integers k,k) I (y:A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})
        ==> finite_adele_valuation (ring_of_integers k) P
             (f1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) <= &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                   `finite_adele_map (ring_of_integers k,k) I (y:A)`;
                   `f:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_VALUATION_MUL) THEN
    ASM_SIMP_TAC[ETA_AX; RING_UNIT_IN_CARRIER;
                 FINITE_IDELE_COMPONENT_NONZERO] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `y:A`] FINITE_ADELE_VALUATION_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `z1:(A->complex)->complex`;
                 `f1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    NORM_ONE_IDELE_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `c0:real` THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_CROSS; FST; SND] THEN
  ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN X_GEN_TAC `g:A->complex` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `c0:real` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    UNDISCH_TAC
     `!g. g IN complex_embeddings k
          ==> c0 <= norm(g(y:A) * (z:(A->complex)->complex) g)` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
  EXISTS_TAC
   `\P. if prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})
        then finite_adele_valuation (ring_of_integers k) P
              (f1:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
        else &0` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "pats" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `f1:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Quotients and the norm homomorphism. The idele norm is a group            *)
(* homomorphism from the ideles to the positive reals                        *)
(* (GROUP_HOMOMORPHISM_IDELE_NORM), whose kernel is the set of norm-one      *)
(* ideles (GROUP_KERNEL_IDELE_NORM). There is a finite idele with valuation  *)
(* 1 at a given prime P and 0 at the others (FINITE_IDELE_UNIFORMIZER, from  *)
(* FINITE_IDELE_PRESCRIBED_VALUATIONS); its finite norm is N(P)^-1           *)
(* (FINITE_IDELE_NORM_UNIFORMIZER), and with infinite part 1 it is an idele  *)
(* of norm N(P)^-1 (IDELE_NORM_UNIFORMIZER). Since k is closed in the adeles *)
(* and k^* in the ideles (section 4), the quotients A_K/k and I_K/k^* are    *)
(* Hausdorff topological groups (TOPOLOGICAL_GROUP_ADELE_QUOTIENT, which     *)
(* also records the compactness of COMPACT_SPACE_ADELE_QUOTIENT, and         *)
(* TOPOLOGICAL_GROUP_IDELE_CLASS_GROUP), by TOPOLOGICAL_GROUP_QUOTIENT_GROUP *)
(* and HAUSDORFF_SPACE_QUOTIENT_GROUP.                                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_IDELE_NORM = prove
 (`!k:A ring.
        number_field k
        ==> group_homomorphism
             (unit_group(adele_ring k),
              subgroup_generated (unit_group real_ring) {x | &0 < x})
             (idele_norm k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_POSITIVE_REALS] THEN
  REWRITE_TAC[UNIT_GROUP; SUBGROUP_GENERATED; IN_ELIM_THM;
              REAL_RING_CLAUSES] THEN
  ASM_SIMP_TAC[IDELE_NORM_POS; IDELE_NORM_MUL]);;

let FINITE_IDELE_NORM_UNIFORMIZER = prove
 (`!r:A ring a P.
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        finite_adele_valuation r P a = &1 /\
        (!Q. prime_ideal r Q /\ ~(Q = {ring_0 r}) /\ ~(Q = P)
             ==> finite_adele_valuation r Q a = &0)
        ==> finite_idele_norm r a = inv(&(ideal_norm r P))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_idele_norm] THEN
  SUBGOAL_THEN
   `{Q | prime_ideal r Q /\ ~(Q = {ring_0 r}) /\
         ~(finite_adele_valuation r Q a = &0)} = {P:A->bool}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `Q:A->bool` THEN EQ_TAC THENL
     [ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_REDUCE_CONV];
    REWRITE_TAC[PRODUCT_SING] THEN
    ASM_REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1]]);;

let FINITE_IDELE_UNIFORMIZER = prove
 (`!r:A ring P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> ?a. ring_unit (finite_adele_ring r) a /\
                finite_adele_valuation r P a = &1 /\
                (!Q. prime_ideal r Q /\ ~(Q = {ring_0 r}) /\ ~(Q = P)
                     ==> finite_adele_valuation r Q a = &0) /\
                finite_idele_norm r a = inv(&(ideal_norm r P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `\Q:A->bool. if Q = P then 1 else 0`]
    FINITE_IDELE_PRESCRIBED_VALUATIONS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN
      `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  SUBGOAL_THEN
   `finite_adele_valuation r P
     (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) = &1 /\
    (!Q. prime_ideal r Q /\ ~(Q = {ring_0 r}) /\ ~(Q = P)
         ==> finite_adele_valuation r Q a = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IDELE_NORM_UNIFORMIZER THEN
    ASM_REWRITE_TAC[]]);;

let SUBGROUP_ADELE_MAP_UNITS = prove
 (`!k:A ring.
        number_field k
        ==> IMAGE (adele_map k) {x | ring_unit k x} subgroup_of
            unit_group(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x | ring_unit k x} = group_carrier(unit_group(k:A ring))`
  SUBST1_TAC THENL [REWRITE_TAC[UNIT_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `unit_group(k:A ring)` THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let TOPOLOGICAL_GROUP_IDELE_CLASS_GROUP = prove
 (`!k:A ring.
        number_field k
        ==> topological_group
             (quotient_group (unit_group(adele_ring k))
                             (IMAGE (adele_map k) {x | ring_unit k x}))
             (quotient_topology
               (idele_topology k,
                right_coset (unit_group(adele_ring k))
                            (IMAGE (adele_map k) {x | ring_unit k x}))) /\
            hausdorff_space
             (quotient_topology
               (idele_topology k,
                right_coset (unit_group(adele_ring k))
                            (IMAGE (adele_map k) {x | ring_unit k x})))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (adele_map k) {x | ring_unit k x} normal_subgroup_of
    unit_group(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
                 SUBGROUP_ADELE_MAP_UNITS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_QUOTIENT_GROUP; TOPOLOGICAL_GROUP_IDELES] THEN
  MATCH_MP_TAC HAUSDORFF_SPACE_QUOTIENT_GROUP THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; IDELE_MAP_CLOSED_DISCRETE]);;

(* ------------------------------------------------------------------------- *)
(* Approximation at the infinite places and finitely many primes. For a      *)
(* finite set S of nonzero primes, k is dense in K_R times the product of    *)
(* the K_P for P in S (DENSE_INFINITE_ADELES_PROD_COMPLETIONS).              *)
(* An open set around (z,a) contains the sets of w with |w g - z g| < e at   *)
(* every embedding (INFINITE_ADELE_TOPOLOGY_NEIGHBOURHOOD) times those       *)
(* congruent to a_P modulo P^n for P in S                                    *)
(* (ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD). First take x0 in k        *)
(* congruent to a_P modulo P^n for P in S (FINITE_ADELE_MAP_DENSE of         *)
(* adeles.ml). An integer N in every P in S (NUMBER_FIELD_INTEGER_IN_PRIMES, *)
(* from N(P) in P, IDEAL_NORM_IN_IDEAL) makes M = N^n P-adically small and q *)
(* = 1 + N m a P-adic unit. The lattice property of the ring of integers in  *)
(* K_R (INFINITE_ADELE_LATTICE of adele_ring.ml) applied to (q/M)(z - x0)    *)
(* gives y in the ring of integers with |g t - (z g - g x0)| <= M R / q < e  *)
(* for t = M y / q (COMPLEX_EMBEDDING_SCALED_APPROXIMATION), while v_P(t) >= *)
(* n (NUMBER_FIELD_ADIC_SMALL_QUOTIENT); so x0 + t lies in both              *)
(* neighbourhoods.                                                           *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_INTEGER_IN_PRIMES = prove
 (`!k:A ring s.
        number_field k /\ FINITE s /\
        (!P. P IN s ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}))
        ==> ?N. 1 <= N /\ !P. P IN s ==> ring_of_num k N IN P`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `nproduct s (ideal_norm (ring_of_integers(k:A ring)))` THEN
  SUBGOAL_THEN
   `!P. P IN s
        ==> ring_ideal (ring_of_integers k) (P:A->bool) /\
            FINITE(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
            1 <= ideal_norm (ring_of_integers k) P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
      REWRITE_TAC[IDEAL_NORM_POS]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN
    ASM_MESON_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`];
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ideal_norm (ring_of_integers(k:A ring))`;
      `s:(A->bool)->bool`;
                   `P:A->bool`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_of_num (k:A ring) = ring_of_num (ring_of_integers k)`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_NUM_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[IDEAL_NORM_IN_IDEAL; RING_OF_NUM]]);;

let NUMBER_FIELD_ADIC_SMALL_QUOTIENT = prove
 (`!k:A ring P N n u y.
        number_field k /\ 1 <= N /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ring_of_num k N IN P /\ y IN ring_carrier(ring_of_integers k)
        ==> ring_div k (ring_mul k (ring_of_num k (N EXP n)) y)
                       (ring_of_num k (1 + N * u)) = ring_0 k \/
            &n <= dedekind_valuation (ring_of_integers k,k) I P
                   (ring_div k (ring_mul k (ring_of_num k (N EXP n)) y)
                               (ring_of_num k (1 + N * u)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(ring_of_integers k) SUBSET ring_carrier(k:A ring) /\
    field k /\
    (!m. ring_of_num k m IN ring_carrier(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INTEGERS_SUBSET; NUMBER_FIELD_IMP_FIELD] THEN
    X_GEN_TAC `m:num` THEN
    SUBGOAL_THEN `ring_of_num k m:A = ring_of_num (ring_of_integers k) m`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; REWRITE_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `y:A = ring_0 k` THENL
   [DISJ1_TAC THEN
    ASM_SIMP_TAC[ring_div; RING_MUL_RZERO; RING_MUL_LZERO; RING_OF_NUM;
                 RING_INV];
    DISJ2_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num k (N EXP n) = ring_0(k:A ring)) /\
    ~(ring_of_num k N = ring_0 k) /\
    ~(ring_of_num k (1 + N * u) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0; EXP_EQ_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul k (ring_of_num k (N EXP n)) y = ring_0(k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_DIV; NUMBER_FIELD_VALUATION_MUL;
               RING_OF_NUM; RING_MUL; RING_OF_NUM_EXP;
               NUMBER_FIELD_VALUATION_POW] THEN
  SUBGOAL_THEN
   `&0 < dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k N) /\
    &0 <= dedekind_valuation (ring_of_integers k,k) I P (y:A) /\
    dedekind_valuation (ring_of_integers k,k) I P
      (ring_of_num k (1 + N * u)) = &0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k N:A`]
        NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `y:A`] NUMBER_FIELD_VALUATION_INTEGRAL) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `ring_of_num k (1 + N * u):A`]
        NUMBER_FIELD_VALUATION_INTEGRAL) THEN
      ASM_SIMP_TAC[RING_OF_NUM] THEN DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k (1 + N * u):A`]
        NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `~p /\ (~q /\ r ==> s) ==> (p <=> q) ==> r ==> s`) THEN
      CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
      REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(P = ring_carrier(ring_of_integers(k:A ring)))` THEN
      ASM_SIMP_TAC[RING_IDEAL_EQ_CARRIER] THEN
      SUBGOAL_THEN
       `ring_1 (ring_of_integers k):A =
        ring_sub (ring_of_integers k)
          (ring_of_num (ring_of_integers k) (1 + N * u))
          (ring_mul (ring_of_integers k) (ring_of_num (ring_of_integers k) N)
                    (ring_of_num (ring_of_integers k) u))`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_1] THEN
        MATCH_MP_TAC(RING_RULE
         `ring_1 (R:C ring) = ring_sub R (ring_add R (ring_1 R) m) m`) THEN
        SIMP_TAC[RING_MUL; RING_OF_NUM];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
        REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
  MATCH_MP_TAC(INT_ARITH
   `&n * &1:int <= &n * a /\ &0 <= b ==> &n <= &n * a + b`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_LE_LMUL THEN
  REWRITE_TAC[INT_POS] THEN ASM_ARITH_TAC);;

let COMPLEX_EMBEDDING_SCALED_APPROXIMATION = prove
 (`!k:A ring g M q y w R e.
        number_field k /\ g IN complex_embeddings k /\ 1 <= M /\ 1 <= q /\
        y IN ring_carrier k /\
        norm(Cx(&q / &M) * w - g y) <= R /\ &M * R / e < &q /\ &0 < e
        ==> norm(g(ring_div k (ring_mul k (ring_of_num k M) y)
                              (ring_of_num k q)) - w) < e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,complex_ring) g` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (ring_of_num k q:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD; RING_OF_NUM;
                 NUMBER_FIELD_RING_OF_NUM_EQ_0;
                 ARITH_RULE `1 <= q ==> ~(q = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->complex)(ring_div k (ring_mul k (ring_of_num k M) y)
                              (ring_of_num k q)) * Cx(&q) =
    Cx(&M) * g y`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (ring_div k (ring_mul k (ring_of_num k M) y)
                             (ring_of_num k q))
                 (ring_of_num k q) =
      ring_mul k (ring_of_num k M) (y:A)`
    MP_TAC THENL
     [ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_MUL; RING_OF_NUM;
                   RING_INV; RING_MUL_LINV; RING_MUL_RID;
                   RING_UNIT_IN_CARRIER];
      DISCH_THEN(MP_TAC o AP_TERM `g:A->complex`)] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_OF_NUM; RING_DIV;
                   RING_MUL; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->complex)(ring_div k (ring_mul k (ring_of_num k M) y)
                              (ring_of_num k q)) - w =
    Cx(&M / &q) * (g y - Cx(&q / &M) * w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV] THEN
    SUBGOAL_THEN `~(Cx(&q) = Cx(&0)) /\ ~(Cx(&M) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  ONCE_REWRITE_TAC[NORM_SUB] THEN
  SUBGOAL_THEN `&0 < &q:real /\ &0 < &M:real` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM] THEN
  TRANS_TAC REAL_LET_TRANS `&M / &q * R` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS];
    REWRITE_TAC[REAL_ARITH `a / b * c:real = (a * c) / b`] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    SUBGOAL_THEN `&M * R = (&M * R / e) * e` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < e:real` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[]]);;

let DENSE_INFINITE_ADELES_PROD_COMPLETIONS = prove
 (`!k:A ring s.
        number_field k /\ FINITE s /\
        (!P. P IN s ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}))
        ==> prod_topology (infinite_adele_topology k)
             (product_topology s
               (adic_completion_field_topology (ring_of_integers k)))
            closure_of
            IMAGE (\x. infinite_adele_map k x,
                       RESTRICTION s
                        (\P. finite_adele_map (ring_of_integers k,k) I x P))
                  (ring_carrier k) =
            ring_carrier(infinite_adele_ring k) CROSS
            cartesian_product s
             (\P. ring_carrier
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th)
  and has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN s
        ==> prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0(ring_of_integers(k:A ring))}) /\
            topspace(adic_completion_field_topology (ring_of_integers k) P) =
            ring_carrier
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    SIMP_TAC[topological_ring];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH lhand CLOSURE_OF_SUBSET_TOPSPACE o lhand o snd) THEN
    MATCH_MP_TAC(SET_RULE
     `!s t u:B->bool. s = t ==> u SUBSET s ==> u SUBSET t`) THEN
    REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY;
                REWRITE_RULE[topological_ring]
                  TOPOLOGICAL_RING_INFINITE_ADELE_RING] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CARTESIAN_PRODUCT_EQ] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(A->complex)->complex`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[IN_CLOSURE_OF] THEN CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS;
                REWRITE_RULE[topological_ring]
                  TOPOLOGICAL_RING_INFINITE_ADELE_RING] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      cartesian_product s
       (\P. ring_carrier
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)))` THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC
   `t:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
  REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL
   [`z:(A->complex)->complex`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`])) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`u:((A->complex)->complex)->bool`;
    `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:((A->complex)->complex)->bool`;
                 `z:(A->complex)->complex`]
    INFINITE_ADELE_TOPOLOGY_NEIGHBOURHOOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC
   `open_in (product_topology s
              (adic_completion_field_topology (ring_of_integers k)))
            (v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` THEN
  REWRITE_TAC[OPEN_IN_PRODUCT_TOPOLOGY_ALT] THEN
  DISCH_THEN(MP_TAC o SPEC
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `w:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?n. !P N b.
          P IN s /\ n <= N /\
          b IN ring_carrier
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
          ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                   ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) b IN
          IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                  {c | ring_regular
                        (adic_completion_ring (ring_of_integers k) P) c})
                (ideal_pow (adic_completion_ring (ring_of_integers k) P)
                  (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                    (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                           P)) N)
          ==> b IN w P`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!P. P IN s
          ==> ?n. !N b.
                n <= N /\
                b IN
                ring_carrier
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
                ring_sub
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) b IN
                IMAGE (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) P)
                        {c | ring_regular
                              (adic_completion_ring (ring_of_integers k) P) c})
                      (ideal_pow (adic_completion_ring (ring_of_integers k) P)
                        (ideal_generated
                          (adic_completion_ring (ring_of_integers k) P)
                          (IMAGE (adic_completion_ring_map
                                   (ring_of_integers k) P) P)) N)
                ==> b IN w P`
    MP_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
      UNDISCH_TAC
       `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        cartesian_product s w` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `np:(A->bool)->num` o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      MP_TAC(ISPECL [`np:(A->bool)->num`; `s:(A->bool)->bool`]
        UPPER_BOUND_FINITE_SET) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      ASM_SMT_TAC[LE_TRANS]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
    `RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0(ring_of_integers k)})}
      (\P. if P IN s
           then (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P
           else ring_0(fraction_ring(adic_completion_ring
                                      (ring_of_integers (k:A ring)) P)))`;
    `s:(A->bool)->bool`; `n:num`] FINITE_ADELE_MAP_DENSE) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
      UNDISCH_TAC
       `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        cartesian_product s
         (\P. ring_carrier
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)))` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_CASES_TAC `(P:A->bool) IN s` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_0 THEN
      REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS]];
    DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`]
    NUMBER_FIELD_INTEGER_IN_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `R:real` o MATCH_MP INFINITE_ADELE_LATTICE) THEN
  X_CHOOSE_TAC `m:num` (SPEC `&(N EXP n) * R / e` REAL_ARCH_SIMPLE) THEN
  ABBREV_TAC `q = 1 + N * m` THEN
  SUBGOAL_THEN `m < q /\ 1 <= q` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `m <= N * m ==> m < 1 + N * m`) THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m = 1 * m`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(N EXP n) * R / e < &q` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `&m:real` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION (complex_embeddings k)
     (\g. Cx(&q / &(N EXP n)) *
          ((z:(A->complex)->complex) g - g(x0:A)))` o
   check (fun th -> is_forall(concl th) && has_var "R" th)) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    STRIP_TAC THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; o_THM; CNJ_MUL;
                 CNJ_CX; CNJ_SUB];
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `tq = ring_div k (ring_mul k (ring_of_num k (N EXP n)) (y:A))
                    (ring_of_num k q)` THEN
  SUBGOAL_THEN `(tq:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "tq" THEN ASM_SIMP_TAC[RING_DIV; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> norm((g:A->complex) tq - (z g - g(x0:A))) < e`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN EXPAND_TAC "tq" THEN
    MATCH_MP_TAC COMPLEX_EMBEDDING_SCALED_APPROXIMATION THEN
    EXISTS_TAC `R:real` THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; EXP_EQ_0] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN s
        ==> tq = ring_0 k \/
            &n <= dedekind_valuation (ring_of_integers k,k) I P (tq:A)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN EXPAND_TAC "tq" THEN
    EXPAND_TAC "q" THEN MATCH_MP_TAC NUMBER_FIELD_ADIC_SMALL_QUOTIENT THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P x. P IN s /\ x IN ring_carrier k
          ==> finite_adele_map (ring_of_integers k,k) I x P =
              fraction_field_map (ring_of_integers k,k) I
               (fraction_ring(adic_completion_ring (ring_of_integers k) P))
               (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) P) a} o
                adic_completion_ring_map (ring_of_integers k) P) (x:A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_map; RESTRICTION] THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC
   `infinite_adele_map k (ring_add k x0 (tq:A)),
    RESTRICTION s
     (\P. finite_adele_map (ring_of_integers k,k) I (ring_add k x0 tq) P)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_add k x0 (tq:A)` THEN
    ASM_SIMP_TAC[RING_ADD];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(u:((A->complex)->complex)->bool) CROSS
    (v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) SUBSET t` THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && has_var "e" th && has_var "u" th)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP; RING_ADD];
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[infinite_adele_map; RESTRICTION] THEN
      SUBGOAL_THEN `(g:A->complex)(ring_add k x0 tq) = g x0 + g tq`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
        REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES];
        FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
          is_forall(concl th) && has_var "tq" th)) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REAL_ARITH `a = b ==> a < e:real ==> b < e`) THEN
        AP_TERM_TAC THEN CONV_TAC COMPLEX_RING]];
    UNDISCH_TAC
     `cartesian_product s
       (w:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) SUBSET v` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && has_var "w" th && has_const "ideal_pow" th)) THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[LE_REFL] THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers k) P /\
      ~(P = {ring_0(ring_of_integers(k:A ring))})`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,finite_adele_ring (ring_of_integers k))
                       (finite_adele_map (ring_of_integers k,k) (I:A->A))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FINITE_ADELE_MAP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier k
            ==> finite_adele_map (ring_of_integers k,k) I x P IN
                ring_carrier
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `finite_adele_ring(ring_of_integers(k:A ring))`;
        `finite_adele_map (ring_of_integers k,k) (I:A->A)`; `x:A`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
                      IN_CARTESIAN_PRODUCT] THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers k,k) I (ring_add k x0 tq) P =
      ring_add (fraction_ring(adic_completion_ring (ring_of_integers k) P))
       (finite_adele_map (ring_of_integers k,k) I x0 P)
       (finite_adele_map (ring_of_integers k,k) I (tq:A) P)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`x0:A`; `tq:A`] o
        MATCH_MP RING_HOMOMORPHISM_ADD o check (fun th ->
          let h,_ = strip_comb(concl th) in
          is_const h && fst(dest_const h) = "ring_homomorphism" &&
          has_const "finite_adele_map" th)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o
      REWRITE_RULE[RESTRICTION; IN_ELIM_THM;
                   ASSUME `prime_ideal (ring_of_integers k) (P:A->bool)`;
                   ASSUME `~(P = {ring_0(ring_of_integers(k:A ring))})`;
                   ASSUME `(P:A->bool) IN s`] o
      C MP (ASSUME `(P:A->bool) IN s`) o SPEC `P:A->bool` o
      check (fun th -> is_forall(concl th) && has_var "x0" th &&
                       has_const "ideal_pow" th)) THEN
    FIRST_ASSUM(ASSUME_TAC o C MP (ASSUME `(P:A->bool) IN s`) o
      SPEC `P:A->bool` o
      check (fun th -> is_forall(concl th) && has_var "tq" th &&
                       has_const "dedekind_valuation" th)) THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `tq:A`; `n:num`]
      DEDEKIND_ADIC_COMPLETION_FIELD_IDEAL_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && has_const "finite_adele_map" th &&
      has_var "tq" th && has_var "x0" th)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_forall(concl th) && has_const "finite_adele_map" th &&
      not (has_var "s" th))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    SUBGOAL_THEN
     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
      ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k) P))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        cartesian_product s
         (\P. ring_carrier
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)))` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_sub (R:C ring) a (ring_add R b c) =
      ring_sub R (ring_sub R a b) c`] THEN
    MATCH_MP_TAC RING_SUB_IN_IMAGE_IDEAL THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers k) (P:A->bool)` THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE]]);;
