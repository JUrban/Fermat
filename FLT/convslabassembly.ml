(* ========================================================================= *)
(* Assembly of the slab measure on adelic GL2: adelic GL2 is GL over the     *)
(* product of the infinite and finite adele rings, framed by its             *)
(* components. The projected measure nu of a right invariant Haar measure    *)
(* restricted to the slab of an open subgroup of the finite part is left     *)
(* and right invariant and preserved by the archimedean anti-involution      *)
(* and by inversion, and the convolution kernels of a cut function and a     *)
(* level-invariant h commute when the nu-kernels of the slices do. General   *)
(* lemmas are top-level theorems.                                            *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority         *)
(* is pinned, and the saved interface is restored at the end.                *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/rational_field.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/archsplitmatch.ml";;
needs "FLT/convantiinvol.ml";;
needs "FLT/convslabhaar.ml";;

let convslabassembly_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A map into GL over a product ring R1 x R2 (product topology) is           *)
(* continuous when its two component maps into GL(R1) and GL(R2) are.        *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR = prove
 (`!(r1:A ring) (r2:B ring) (top1:A topology) (top2:B topology)
    (top:C topology) (f:C->A^N^N) (g:C->B^N^N).
        topspace top1 = ring_carrier r1 /\ topspace top2 = ring_carrier r2 /\
        continuous_map (top,general_linear_topology r1 top1) f /\
        continuous_map (top,general_linear_topology r2 top2) g
        ==> continuous_map
             (top,general_linear_topology (prod_ring r1 r2)
                    (prod_topology top1 top2))
             (\x. (lambda i j. (f x$i$j,g x$i$j)):(A#B)^N^N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `top1:A topology`;
                 `top2:B topology`]
    (INST_TYPE [`:N`,`:N`] HOMEOMORPHIC_MAP_GENERAL_LINEAR_PROD_RING)) THEN
  ASM_REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(A^N^N)#(B^N^N)->(A#B)^N^N`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `(h:(A^N^N)#(B^N^N)->(A#B)^N^N) o
              (\x. (f:C->A^N^N) x,(g:C->B^N^N) x)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
    REWRITE_TAC[RING_MATRIX_MAP_FST_SND_LAMBDA] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f:C->A^N^N) x,(g:C->B^N^N) x`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
      ASM_SMT_TAC[continuous_map];
      REWRITE_TAC[PAIR_EQ]];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (general_linear_topology r1 top1)
                  (general_linear_topology r2 (top2:B topology))
                  :((A^N^N)#(B^N^N))topology` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The component maps of GL(R1 x R2) to GL(R1) and GL(R2) are                *)
(* continuous.                                                               *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_FST_SND = prove
 (`!(r1:A ring) (r2:B ring) (top1:A topology) (top2:B topology).
        topspace top1 = ring_carrier r1 /\ topspace top2 = ring_carrier r2
        ==> continuous_map
             (general_linear_topology (prod_ring r1 r2)
                (prod_topology top1 top2):((A#B)^N^N)topology,
              general_linear_topology r1 top1)
             (ring_matrix_map FST) /\
            continuous_map
             (general_linear_topology (prod_ring r1 r2)
                (prod_topology top1 top2):((A#B)^N^N)topology,
              general_linear_topology r2 top2)
             (ring_matrix_map SND)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `top1:A topology`;
                 `top2:B topology`]
    (INST_TYPE [`:N`,`:N`] HOMEOMORPHIC_MAP_GENERAL_LINEAR_PROD_RING)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP) THEN
  REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* For the frame of GL(R1 x R2) by its components, the lift                  *)
(* x |-> i(theta(p x)) * j((q x)^-1) of a continuous anti-involution         *)
(* theta of GL(R1) is continuous (GL(R1 x R2) a topological group).          *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_GENERAL_LINEAR_PROD_RING_LIFT_CONTINUOUS = prove
 (`!(r1:A ring) (r2:B ring) (top1:A topology) (top2:B topology)
    (i:A^N^N->(A#B)^N^N) (j:B^N^N->(A#B)^N^N) (theta:A^N^N->A^N^N).
        topspace top1 = ring_carrier r1 /\ topspace top2 = ring_carrier r2 /\
        group_frame (general_linear_group(prod_ring r1 r2))
          (general_linear_group r1) (general_linear_group r2)
          (ring_matrix_map FST) (ring_matrix_map SND) i j /\
        topological_group
          (general_linear_group(prod_ring r1 r2):((A#B)^N^N)group)
          (general_linear_topology (prod_ring r1 r2)
             (prod_topology top1 top2)) /\
        continuous_map (general_linear_topology r1 top1,
                        general_linear_topology r1 top1) theta /\
        (!a. a IN group_carrier(general_linear_group r1)
             ==> theta a IN group_carrier(general_linear_group r1)) /\
        (!a b. a IN group_carrier(general_linear_group r1) /\
               b IN group_carrier(general_linear_group r1)
               ==> theta(group_mul (general_linear_group r1) a b) =
                   group_mul (general_linear_group r1) (theta b) (theta a)) /\
        (!a. a IN group_carrier(general_linear_group r1)
             ==> theta(theta a) = a)
        ==> continuous_map
             (general_linear_topology (prod_ring r1 r2)
                (prod_topology top1 top2),
              general_linear_topology (prod_ring r1 r2)
                (prod_topology top1 top2))
             (\x. group_mul (general_linear_group(prod_ring r1 r2))
                    (i(theta(ring_matrix_map FST x)))
                    (j(group_inv (general_linear_group r2)
                         (ring_matrix_map SND x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  MP_TAC(ISPECL [`general_linear_group(prod_ring r1 r2):((A#B)^N^N)group`;
                 `general_linear_group r1:(A^N^N)group`;
                 `general_linear_group r2:(B^N^N)group`;
                 `ring_matrix_map FST:(A#B)^N^N->A^N^N`;
                 `ring_matrix_map SND:(A#B)^N^N->B^N^N`;
                 `i:A^N^N->(A#B)^N^N`; `j:B^N^N->(A#B)^N^N`;
                 `theta:A^N^N->A^N^N`] GROUP_FRAME_ANTI_INVOLUTION_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `top1:A topology`;
                 `top2:B topology`]
    (INST_TYPE [`:N`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_FST_SND))
      THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x. (lambda i j.
          (((theta:A^N^N->A^N^N) o ring_matrix_map FST) x$i$j,
           (ring_matrix_map SND o
            group_inv (general_linear_group(prod_ring r1 r2)))
             (x:(A#B)^N^N)$i$j)):(A#B)^N^N` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM] THEN
    X_GEN_TAC `x:(A#B)^N^N` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
    REWRITE_TAC[RING_MATRIX_MAP_FST_SND_LAMBDA] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THENL
     [EXISTS_TAC `general_linear_topology r1 (top1:A topology)
                    :(A^N^N)topology` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `general_linear_topology (prod_ring r1 r2)
                    (prod_topology top1 top2):((A#B)^N^N)topology` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`general_linear_group(prod_ring r1 r2):((A#B)^N^N)group`;
        `general_linear_topology (prod_ring r1 r2)
           (prod_topology top1 top2):((A#B)^N^N)topology`;
        `general_linear_topology (prod_ring r1 r2)
           (prod_topology top1 top2):((A#B)^N^N)topology`;
        `\x:(A#B)^N^N. x`] CONTINUOUS_MAP_GROUP_INV) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX]]]);;

(* ------------------------------------------------------------------------- *)
(* For a Haar measure on GL(R1 x R2) and u open in GL(R2), the slab of       *)
(* the elements with second component in u is measurable.                    *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_PROD_RING_SLAB_IN_MEASURE_SETS = prove
 (`!(r1:A ring) (r2:B ring) (top1:A topology) (top2:B topology)
    (m:((A#B)^N^N)measure_space) (u:B^N^N->bool).
        topspace top1 = ring_carrier r1 /\ topspace top2 = ring_carrier r2 /\
        haar_measure (general_linear_group(prod_ring r1 r2))
          (general_linear_topology (prod_ring r1 r2)
             (prod_topology top1 top2)) m /\
        open_in (general_linear_topology r2 top2) u
        ==> {y | y IN group_carrier(general_linear_group(prod_ring r1 r2)) /\
                 ring_matrix_map SND y IN u} IN measure_sets m`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[haar_measure]) THEN
  REWRITE_TAC[radon_measure] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
  MP_TAC(ISPECL [`ring_matrix_map SND:(A#B)^N^N->B^N^N`;
                 `general_linear_topology (prod_ring r1 r2)
                    (prod_topology top1 top2):((A#B)^N^N)topology`;
                 `general_linear_topology r2 (top2:B topology)
                    :(B^N^N)topology`; `u:B^N^N->bool`]
    OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_FST_SND;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* The projected measure nu on GL(R1) of a right invariant Haar measure      *)
(* restricted to the slab of an open subgroup u is left and right            *)
(* invariant and preserved by theta and by inversion.                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_GENERAL_LINEAR_PROD_RING_NU_FACTS = prove
 (`!(r1:A ring) (r2:B ring) (top1:A topology) (top2:B topology)
    (i:A^N^N->(A#B)^N^N) (j:B^N^N->(A#B)^N^N) (theta:A^N^N->A^N^N)
    (m:((A#B)^N^N)measure_space) (u:B^N^N->bool).
        topspace top1 = ring_carrier r1 /\ topspace top2 = ring_carrier r2 /\
        group_frame (general_linear_group(prod_ring r1 r2))
          (general_linear_group r1) (general_linear_group r2)
          (ring_matrix_map FST) (ring_matrix_map SND) i j /\
        haar_measure (general_linear_group(prod_ring r1 r2))
          (general_linear_topology (prod_ring r1 r2)
             (prod_topology top1 top2)) m /\
        second_countable
          (general_linear_topology (prod_ring r1 r2)
             (prod_topology top1 top2):((A#B)^N^N)topology) /\
        right_invariant_measure (general_linear_group(prod_ring r1 r2)) m /\
        u subgroup_of (general_linear_group r2) /\
        open_in (general_linear_topology r2 top2) u /\
        continuous_map (general_linear_topology r1 top1,
                        general_linear_topology r1 top1) theta /\
        (!a. a IN group_carrier(general_linear_group r1)
             ==> theta a IN group_carrier(general_linear_group r1)) /\
        (!a b. a IN group_carrier(general_linear_group r1) /\
               b IN group_carrier(general_linear_group r1)
               ==> theta(group_mul (general_linear_group r1) a b) =
                   group_mul (general_linear_group r1) (theta b) (theta a)) /\
        (!a. a IN group_carrier(general_linear_group r1)
             ==> theta(theta a) = a)
        ==> !nu. nu = pushforward_measure (ring_matrix_map FST)
                        (group_carrier(general_linear_group r1))
                        (restrict_measure m
                          {y | y IN group_carrier
                                     (general_linear_group(prod_ring r1 r2)) /\
                               ring_matrix_map SND y IN u})
                 ==> left_invariant_measure (general_linear_group r1) nu /\
                     right_invariant_measure (general_linear_group r1) nu /\
                     pushforward_measure theta
                       (group_carrier(general_linear_group r1)) nu = nu /\
                     pushforward_measure (group_inv(general_linear_group r1))
                       (group_carrier(general_linear_group r1)) nu = nu`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `top1:A topology`;
                 `top2:B topology`; `m:((A#B)^N^N)measure_space`;
                 `u:B^N^N->bool`]
    GENERAL_LINEAR_PROD_RING_SLAB_IN_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN
   `measure_carrier m =
    group_carrier(general_linear_group(prod_ring r1 r2):((A#B)^N^N)group)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `radon_measure (general_linear_topology (prod_ring r1 r2)
                   (prod_topology top1 top2):((A#B)^N^N)topology) m` THEN
    SIMP_TAC[radon_measure; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `pushforward_measure
      (group_inv(general_linear_group(prod_ring r1 r2)))
      (group_carrier(general_linear_group(prod_ring r1 r2))) m =
    (m:((A#B)^N^N)measure_space)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ANTI_INVOLUTION_EQ_SELF THEN
    EXISTS_TAC `general_linear_topology (prod_ring r1 r2)
                  (prod_topology top1 top2):((A#B)^N^N)topology` THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_MUL; GROUP_INV_INV] THEN
    MP_TAC(ISPECL
     [`general_linear_group(prod_ring r1 r2):((A#B)^N^N)group`;
      `general_linear_topology (prod_ring r1 r2)
         (prod_topology top1 top2):((A#B)^N^N)topology`;
      `general_linear_topology (prod_ring r1 r2)
         (prod_topology top1 top2):((A#B)^N^N)topology`;
      `\x:(A#B)^N^N. x`] CONTINUOUS_MAP_GROUP_INV) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group(prod_ring r1 r2):((A#B)^N^N)group`;
      `general_linear_group r1:(A^N^N)group`;
      `general_linear_group r2:(B^N^N)group`;
      `ring_matrix_map FST:(A#B)^N^N->A^N^N`;
      `ring_matrix_map SND:(A#B)^N^N->B^N^N`;
      `i:A^N^N->(A#B)^N^N`; `j:B^N^N->(A#B)^N^N`;
      `u:B^N^N->bool`; `m:((A#B)^N^N)measure_space`]
     GROUP_FRAME_NU_LEFT_INVARIANT) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`general_linear_group(prod_ring r1 r2):((A#B)^N^N)group`;
      `general_linear_group r1:(A^N^N)group`;
      `general_linear_group r2:(B^N^N)group`;
      `ring_matrix_map FST:(A#B)^N^N->A^N^N`;
      `ring_matrix_map SND:(A#B)^N^N->B^N^N`;
      `i:A^N^N->(A#B)^N^N`; `j:B^N^N->(A#B)^N^N`;
      `u:B^N^N->bool`; `m:((A#B)^N^N)measure_space`]
     GROUP_FRAME_NU_RIGHT_INVARIANT) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`general_linear_group(prod_ring r1 r2):((A#B)^N^N)group`;
      `general_linear_topology (prod_ring r1 r2)
         (prod_topology top1 top2):((A#B)^N^N)topology`;
      `general_linear_group r1:(A^N^N)group`;
      `general_linear_group r2:(B^N^N)group`;
      `ring_matrix_map FST:(A#B)^N^N->A^N^N`;
      `ring_matrix_map SND:(A#B)^N^N->B^N^N`;
      `i:A^N^N->(A#B)^N^N`; `j:B^N^N->(A#B)^N^N`;
      `u:B^N^N->bool`; `m:((A#B)^N^N)measure_space`;
      `theta:A^N^N->A^N^N`]
     GROUP_FRAME_NU_ANTI_INVOLUTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_FRAME_GENERAL_LINEAR_PROD_RING_LIFT_CONTINUOUS THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`general_linear_group(prod_ring r1 r2):((A#B)^N^N)group`;
      `general_linear_group r1:(A^N^N)group`;
      `general_linear_group r2:(B^N^N)group`;
      `ring_matrix_map FST:(A#B)^N^N->A^N^N`;
      `ring_matrix_map SND:(A#B)^N^N->B^N^N`;
      `i:A^N^N->(A#B)^N^N`; `j:B^N^N->(A#B)^N^N`;
      `u:B^N^N->bool`; `m:((A#B)^N^N)measure_space`]
     GROUP_FRAME_NU_INV) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The adelic instance: nu on GL2 of the infinite adeles is left and         *)
(* right invariant and preserved by arch_theta and by inversion.             *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_SLAB_NU_FACTS = prove
 (`!(k:A ring)
    (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
    (u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool).
        number_field k /\
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m /\
        right_invariant_measure (general_linear_group(adele_ring k)) m /\
        u subgroup_of
          (general_linear_group(finite_adele_ring(ring_of_integers k))) /\
        open_in (general_linear_topology
                   (finite_adele_ring(ring_of_integers k))
                   (finite_adele_topology(ring_of_integers k))) u
        ==> !nu. nu = pushforward_measure (ring_matrix_map FST)
                        (group_carrier
                          (general_linear_group(infinite_adele_ring k)))
                        (restrict_measure m
                          {y | y IN group_carrier
                                     (general_linear_group(adele_ring k)) /\
                               ring_matrix_map SND y IN u})
                 ==> left_invariant_measure
                       (general_linear_group(infinite_adele_ring k)) nu /\
                     right_invariant_measure
                       (general_linear_group(infinite_adele_ring k)) nu /\
                     pushforward_measure (arch_theta k)
                       (group_carrier
                         (general_linear_group(infinite_adele_ring k))) nu =
                     nu /\
                     pushforward_measure
                       (group_inv(general_linear_group(infinite_adele_ring k)))
                       (group_carrier
                         (general_linear_group(infinite_adele_ring k))) nu =
                     nu`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`]
   (ISPEC `k:A ring` SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[adele_ring; adele_topology]) THEN
  REWRITE_TAC[adele_ring] THEN
  MP_TAC(ISPEC `k:A ring` GROUP_FRAME_GENERAL_LINEAR_ADELE) THEN
  REWRITE_TAC[adele_ring] THEN
  DISCH_THEN(fun th ->
    let j = rand(concl th) and i = rand(rator(concl th)) in
    MP_TAC(ISPECL [`infinite_adele_ring k:((A->complex)->complex)ring`;
                   `finite_adele_ring(ring_of_integers k)
                      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`;
                   `infinite_adele_topology k
                      :((A->complex)->complex)topology`;
                   `finite_adele_topology(ring_of_integers k)
                      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                       topology`; i; j;
                   `arch_theta (k:A ring)`;
                   `m:((((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                      measure_space`;
                   `u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                      ->bool`] (INST_TYPE [`:2`,`:N`]
       GROUP_FRAME_GENERAL_LINEAR_PROD_RING_NU_FACTS)) THEN
    ASM_REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE;
    TOPSPACE_FINITE_ADELE_TOPOLOGY;
               DEDEKIND_RING_OF_INTEGERS; CONTINUOUS_MAP_ARCH_THETA;
               ARCH_THETA_IN_GL; ARCH_THETA_MUL; ARCH_THETA_THETA]);;

(* ------------------------------------------------------------------------- *)
(* In the frame of GL(R1 x R2), i a * j b is the matrix with the             *)
(* component matrices a and b.                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_GENERAL_LINEAR_PROD_RING_MUL_I_J = prove
 (`!(r1:A ring) (r2:B ring) (i:A^N^N->(A#B)^N^N) (j:B^N^N->(A#B)^N^N) a b.
        group_frame (general_linear_group(prod_ring r1 r2))
          (general_linear_group r1) (general_linear_group r2)
          (ring_matrix_map FST) (ring_matrix_map SND) i j /\
        a IN group_carrier(general_linear_group r1) /\
        b IN group_carrier(general_linear_group r2)
        ==> group_mul (general_linear_group(prod_ring r1 r2)) (i a) (j b) =
            lambda i' j'. (a$i'$j',b$i'$j')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  REWRITE_TAC[RING_MATRIX_MAP_FST_SND_LAMBDA] THEN
  MP_TAC(ISPECL [`general_linear_group(prod_ring r1 r2):((A#B)^N^N)group`;
                 `general_linear_group r1:(A^N^N)group`;
                 `general_linear_group r2:(B^N^N)group`;
                 `ring_matrix_map FST:(A#B)^N^N->A^N^N`;
                 `ring_matrix_map SND:(A#B)^N^N->B^N^N`;
                 `i:A^N^N->(A#B)^N^N`; `j:B^N^N->(A#B)^N^N`]
    GROUP_FRAME_MUL_I_J) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* On adelic GL2: the kernels of (cut fa, h) and (h, cut fa) agree when      *)
(* h is invariant on both sides under the level elements and the             *)
(* nu-kernels of fa and of each slice of h commute.                          *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_CUT_CONV_KER_COMM_OF_SLICES = prove
 (`!(k:A ring)
    (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
    (u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool)
    (fa:((A->complex)->complex)^2^2->complex)
    (h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x.
        number_field k /\
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m /\
        u subgroup_of
          (general_linear_group(finite_adele_ring(ring_of_integers k))) /\
        open_in (general_linear_topology
                   (finite_adele_ring(ring_of_integers k))
                   (finite_adele_topology(ring_of_integers k))) u /\
        (!v z. v IN group_carrier(general_linear_group(adele_ring k)) /\
               ring_matrix_map FST v =
               group_id(general_linear_group(infinite_adele_ring k)) /\
               ring_matrix_map SND v IN u /\
               z IN group_carrier(general_linear_group(adele_ring k))
               ==> h(group_mul (general_linear_group(adele_ring k)) v z) =
                   h z) /\
        (!v z. v IN group_carrier(general_linear_group(adele_ring k)) /\
               ring_matrix_map FST v =
               group_id(general_linear_group(infinite_adele_ring k)) /\
               ring_matrix_map SND v IN u /\
               z IN group_carrier(general_linear_group(adele_ring k))
               ==> h(group_mul (general_linear_group(adele_ring k)) z v) =
                   h z) /\
        (!z. z IN group_carrier(general_linear_group(adele_ring k))
             ==> measure_integral
                   (pushforward_measure (ring_matrix_map FST)
                     (group_carrier
                       (general_linear_group(infinite_adele_ring k)))
                     (restrict_measure m
                       {y | y IN group_carrier
                                  (general_linear_group(adele_ring k)) /\
                            ring_matrix_map SND y IN u}))
                   (\a. fa a *
                        h(lambda i j.
                           ((group_mul
                              (general_linear_group(infinite_adele_ring k))
                              (group_inv
                                (general_linear_group(infinite_adele_ring k))
                                a)
                              (ring_matrix_map FST z))$i$j,
                            (ring_matrix_map SND z)$i$j))) =
                 measure_integral
                   (pushforward_measure (ring_matrix_map FST)
                     (group_carrier
                       (general_linear_group(infinite_adele_ring k)))
                     (restrict_measure m
                       {y | y IN group_carrier
                                  (general_linear_group(adele_ring k)) /\
                            ring_matrix_map SND y IN u}))
                   (\a. h(lambda i j. (a$i$j,(ring_matrix_map SND z)$i$j)) *
                        fa(group_mul
                            (general_linear_group(infinite_adele_ring k))
                            (group_inv
                              (general_linear_group(infinite_adele_ring k)) a)
                            (ring_matrix_map FST z)))) /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integral m
              (\y. (if ring_matrix_map SND y IN u
                    then fa(ring_matrix_map FST y) else Cx(&0)) *
                   h(group_mul (general_linear_group(adele_ring k))
                      (group_inv (general_linear_group(adele_ring k)) y) x)) =
            measure_integral m
              (\y. h y *
                   (if ring_matrix_map SND
                         (group_mul (general_linear_group(adele_ring k))
                           (group_inv (general_linear_group(adele_ring k)) y)
                           x) IN u
                    then fa(ring_matrix_map FST
                             (group_mul (general_linear_group(adele_ring k))
                               (group_inv (general_linear_group(adele_ring k))
                                  y) x))
                    else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?(i:((A->complex)->complex)^2^2->
        (((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     (j:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
        (((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       group_frame (general_linear_group(adele_ring k))
         (general_linear_group(infinite_adele_ring k))
         (general_linear_group(finite_adele_ring(ring_of_integers k)))
         (ring_matrix_map FST) (ring_matrix_map SND) i j`
  STRIP_ASSUME_TAC THENL
   [SMT_TAC[GROUP_FRAME_GENERAL_LINEAR_ADELE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring k)
      :((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
    `general_linear_group(infinite_adele_ring k)
      :(((A->complex)->complex)^2^2)group`;
    `general_linear_group(finite_adele_ring(ring_of_integers k))
      :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `ring_matrix_map FST:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
         ((A->complex)->complex)^2^2`;
    `ring_matrix_map SND:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`;
    `i:((A->complex)->complex)^2^2->
        (((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `j:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
        (((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`;
    `m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       measure_space`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   GROUP_FRAME_CONV_KER_CUT_COMM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier(general_linear_group(adele_ring k)) /\
         ring_matrix_map SND y IN u} IN measure_sets
           (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`infinite_adele_ring k:((A->complex)->complex)ring`;
                   `finite_adele_ring(ring_of_integers k)
                      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`;
                   `infinite_adele_topology k
                      :((A->complex)->complex)topology`;
                   `finite_adele_topology(ring_of_integers k)
                      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                       topology`;
                   `m:(((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))measure_space`;
                   `u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                      ->bool`]
      (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_PROD_RING_SLAB_IN_MEASURE_SETS))
        THEN
    REWRITE_TAC[GSYM adele_ring; GSYM adele_topology] THEN
    ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE;
                 TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
                   ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `radon_measure (general_linear_topology (adele_ring k)
                   (adele_topology k):(((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))topology) m`
           THEN
    SIMP_TAC[radon_measure; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
           DISCH_TAC THEN
    MP_TAC(ISPECL [`infinite_adele_ring k:((A->complex)->complex)ring`;
                   `finite_adele_ring(ring_of_integers k)
                      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`;
                   `i:((A->complex)->complex)^2^2->(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                   `j:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
                     (((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
      (INST_TYPE [`:2`,`:N`] GROUP_FRAME_GENERAL_LINEAR_PROD_RING_MUL_I_J)) THEN
    REWRITE_TAC[GSYM adele_ring] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map FST (z:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring k)) /\
      ring_matrix_map SND z IN
      group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
        k)))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_FRAME_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. a IN measure_carrier
             (pushforward_measure (ring_matrix_map FST)
               (group_carrier
                 (general_linear_group(infinite_adele_ring(k:A ring))))
               (restrict_measure (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
                 {y | y IN group_carrier(general_linear_group(adele_ring k)) /\
                      ring_matrix_map SND y IN u}))
          ==> a IN group_carrier(general_linear_group(infinite_adele_ring k))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
        `ring_matrix_map FST:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->
           complex)->complex)^2^2`;
        `group_carrier(general_linear_group(infinite_adele_ring k))
           :(((A->complex)->complex)^2^2)->bool`;
        `{y | y IN group_carrier(general_linear_group(adele_ring k)) /\
              ring_matrix_map SND y IN u}:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`]
       PUSHFORWARD_RESTRICT_MEASURE) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP GROUP_FRAME_CLAUSES)
          THEN
        ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
           ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[] `a:complex = a' /\ b = b' ==> a = b ==> a' = b'`) THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:B->complex) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`) THEN
    X_GEN_TAC `a:((A->complex)->complex)^2^2` THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(fun c -> ASSUME_TAC(MATCH_MP c th))) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]);;

(* ------------------------------------------------------------------------- *)
(* An element with trivial A part whose B part lies in the image of a        *)
(* set U of elements with trivial A parts is in U.                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_LEVEL_IMAGE = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (U:C->bool) v.
        group_frame G A B p q i j /\ U SUBSET group_carrier G /\
        (!w. w IN U ==> p w = group_id A) /\
        v IN group_carrier G /\ p v = group_id A /\ q v IN IMAGE q U
        ==> v IN U`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `v:C = x` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`G:C group`; `A:A group`; `B:B group`; `p:C->A`;
                 `q:C->B`; `i:A->C`; `j:B->C`; `v:C`; `x:C`]
    GROUP_FRAME_SEP) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The finite adelic subgroup consists of the elements of adelic GL          *)
(* with trivial infinite component.                                          *)
(* ------------------------------------------------------------------------- *)

let IN_FINITE_ADELIC_GL_SUBGROUP_FST = prove
 (`!(k:A ring) (x:((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)).
        x IN finite_adelic_gl_subgroup k <=>
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_matrix_map FST x =
        group_id(general_linear_group(infinite_adele_ring k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM; GENERAL_LINEAR_GROUP] THEN
  AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; ring_matrix_1; LAMBDA_BETA] THEN
  MESON_TAC[]);;

the_interface := convslabassembly_saved_interface;;
