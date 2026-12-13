(* ========================================================================= *)
(* The degree 0 divisor classes of a complex curve as a real torus.          *)
(*                                                                           *)
(* For a complex algebraic curve with charts and a basis b of n regular      *)
(* differentials the Abel-Jacobi map induces an isomorphism of the group of  *)
(* degree 0 divisor classes with C^n modulo the period lattice, given on     *)
(* the class of a divisor d by the coset of its Abel-Jacobi image:           *)
(* CURVE_PIC0_PERIOD_ISOMORPHISM. The period lattice has 2 n elements lb k   *)
(* that are a real basis of C^n and whose integer combinations are the       *)
(* lattice (CURVE_PERIOD_LATTICE_REAL_BASIS, a theorem of the file           *)
(* FLT/curveabelperiods.ml). Together: there is a map ee                     *)
(* from the real functions on the numbers below 2 n onto the group of        *)
(* classes that is additive, has the integer valued functions as kernel,     *)
(* and such that the class of a divisor d of degree 0 is ee r exactly when   *)
(* the Abel-Jacobi image of d is sum_k r k * lb k modulo the lattice:        *)
(* CURVE_PIC0_REAL_TORUS.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

let mg_lat_abel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_torus.ml";;
type_invention_error := false;;
needs "FLT/curveabelperiods.ml";;
type_invention_error := true;;

let mg_lat_abel_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The Abel-Jacobi map on divisors: homomorphism, kernel, image.             *)
(* ------------------------------------------------------------------------- *)

(* The Abel-Jacobi map on divisors is a group homomorphism into C^n.         *)
(* (A copy of the local lemma an309_ajhom of CURVE_PIC0_ISOMORPHIC_PERIOD_   *)
(* QUOTIENT, FLT/curveabelthm.ml.)                                           *)
let CURVE_ABEL_JACOBI_DIV_HOMOMORPHISM = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv n b p0 (s:(B->bool)->bool).
     group_homomorphism
      (free_abelian_group s,
       product_group {i:num | i < n} (\i. ring_additive_group complex_ring))
      (curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; FREE_ABELIAN_GROUP; PRODUCT_GROUP;
    RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; curve_abel_jacobi_div;
    RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`\v:B->bool. curve_abel_jacobi_vec (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool) (p0:B->bool) v (i:num)`;
    `\d:(B->bool)frag. vsum (frag_support d)
      (\v. Cx(real_of_int(dest_frag d v)) *
           curve_abel_jacobi_vec (l:B ring) (h:complex->B)
            (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
             cmap:(B->bool)->(B->bool)->complex,
             cinv:(B->bool)->complex->(B->bool))
            n (b:num->(B->B)->bool) (p0:B->bool) v (i:num))`]
   CURVE_ABEL_JACOBI_DIV_LINEAR) THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* The divisors of degree 0 with Abel-Jacobi image in the period lattice     *)
(* are the principal divisors (Abel's theorem and its converse).             *)
(* (A copy of the local lemma an309_ker of CURVE_PIC0_ISOMORPHIC_PERIOD_     *)
(* QUOTIENT, FLT/curveabelthm.ml.)                                           *)
let CURVE_ABEL_JACOBI_DIV_KERNEL = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
   (b:num->(B->B)->bool) (p0:B->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        curve_place (complex_ring,l) h p0
        ==> {d | d IN group_carrier
                       (free_abelian_group {w | curve_place (complex_ring,l) h
                         w}) /\
                 curve_divisor_degree (complex_ring,l) h d = &0 /\
                 curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0 d IN
                 curve_period_lattice l h (tp,src,cmap,cinv) n b} =
            curve_principal_divisors (complex_ring,l) h INTER
            {d | curve_divisor_degree (complex_ring,l) h d = &0}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co can ch man cpt hau con mer inj bas p0" THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `n:num`;
                 `b:num->(B->B)->bool`]
                   CURVE_REGULAR_DIFFERENTIALS_BASIS_ELEMENTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bf") (LABEL_TAC "br"))] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`;
          `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
        `p0:B->bool`; `d:(B->bool)frag`]
      CURVE_DIVISOR_PRINCIPAL_OF_ABEL_JACOBI_DIV_LATTICE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
        CURVE_PIC0_SUBGROUP) THEN
      ANTS_TAC THENL
       [USE_THEN "fe" (fun th -> REWRITE_TAC[REWRITE_RULE[field_extension]
         th]);
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
        `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`;
          `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
        `p0:B->bool`; `d:(B->bool)frag`]
        CURVE_ABEL_JACOBI_DIV_PRINCIPAL) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "bf" (MP_TAC o SPEC `i:num`) THEN ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
        X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
        USE_THEN "br" (MP_TAC o SPECL [`i:num`; `w:B->bool`]) THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]]]]);;

(* Every coset of the period lattice is the image of a divisor of degree 0   *)
(* (Jacobi inversion).                                                       *)
(* (A copy of the local lemma an309_img of CURVE_PIC0_ISOMORPHIC_PERIOD_     *)
(* QUOTIENT, FLT/curveabelthm.ml.)                                           *)
let CURVE_ABEL_JACOBI_DIV_IMAGE = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
   (b:num->(B->B)->bool) (p0:B->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        curve_place (complex_ring,l) h p0
        ==> IMAGE (right_coset (product_group {i | i < n} (\i.
          ring_additive_group complex_ring)) (curve_period_lattice l h
            (tp,src,cmap,cinv) n b) o
                   (curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0))
             {d | d IN group_carrier
                        (free_abelian_group
                          {w | curve_place (complex_ring,l) h w}) /\
                  curve_divisor_degree (complex_ring,l) h d = &0} =
            {right_coset (product_group {i | i < n} (\i. ring_additive_group
              complex_ring)) (curve_period_lattice l h (tp,src,cmap,cinv) n b)
                u | u |
             u IN group_carrier (product_group {i | i < n} (\i.
               ring_additive_group complex_ring))}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co can ch man cpt hau con mer inj bas p0" THEN
  SUBGOAL_THEN `!d. curve_abel_jacobi_div (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
            cmap:(B->bool)->(B->bool)->complex,
            cinv:(B->bool)->complex->(B->bool)) n (b:num->(B->B)->bool)
              (p0:B->bool) d IN
       group_carrier (product_group {i:num | i < n} (\i. ring_additive_group
         complex_ring))` (LABEL_TAC "inG") THENL
   [REWRITE_TAC[curve_abel_jacobi_div; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
      COMPLEX_RING_CLAUSES; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
            cmap:(B->bool)->(B->bool)->complex,
            cinv:(B->bool)->complex->(B->bool)) n (b:num->(B->B)->bool))
              subgroup_of (product_group {i:num | i < n} (\i.
                ring_additive_group complex_ring))` (LABEL_TAC "sgL") THENL
   [REWRITE_TAC[curve_period_lattice; SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; o_THM; FREE_ABELIAN_GROUP] THEN
  X_GEN_TAC `c:(num->complex)->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `curve_abel_jacobi_div (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
            cmap:(B->bool)->(B->bool)->complex,
            cinv:(B->bool)->complex->(B->bool)) n (b:num->(B->B)->bool)
              (p0:B->bool) d` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `u:num->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`;
          `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
        `p0:B->bool`; `u:num->complex`] CURVE_ABEL_JACOBI_DIV_SURJECTIVE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:(B->bool)frag` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`(product_group {i:num | i < n} (\i.
      ring_additive_group complex_ring))`; `(curve_period_lattice (l:B ring)
        (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
            cmap:(B->bool)->(B->bool)->complex,
            cinv:(B->bool)->complex->(B->bool)) n (b:num->(B->B)->bool))`;
      rand(lhs w); `u:num->complex`] RIGHT_COSET_EQ)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC(MESON[]
     `(a:num->complex) = b ==> a IN s ==> b IN s`)) THEN
    REWRITE_TAC[group_div; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
      COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    SIMPLE_COMPLEX_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The isomorphism of the degree 0 divisor classes with C^n modulo the       *)
(* period lattice that the Abel-Jacobi map induces (the proof is the one of  *)
(* the local lemma an309_pic0 of CURVE_PIC0_ISOMORPHIC_PERIOD_QUOTIENT,      *)
(* FLT/curveabelthm.ml, with the explicit isomorphism theorem).              *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_PERIOD_ISOMORPHISM = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
   (b:num->(B->B)->bool) (p0:B->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        curve_place (complex_ring,l) h p0
        ==> ?g. group_isomorphism
                 (curve_pic0 (complex_ring,l) h,
                  quotient_group
                   (product_group {i | i < n}
                     (\i. ring_additive_group complex_ring))
                   (curve_period_lattice l h (tp,src,cmap,cinv) n b)) g /\
                !d. d IN group_carrier
                          (free_abelian_group
                            {w | curve_place (complex_ring,l) h w}) /\
                    curve_divisor_degree (complex_ring,l) h d = &0
                    ==> g (right_coset
                            (free_abelian_group
                              {w | curve_place (complex_ring,l) h w})
                            (curve_principal_divisors (complex_ring,l) h INTER
                             {d | curve_divisor_degree (complex_ring,l) h d =
                                  &0}) d) =
                        right_coset
                         (product_group {i | i < n}
                           (\i. ring_additive_group complex_ring))
                         (curve_period_lattice l h (tp,src,cmap,cinv) n b)
                         (curve_abel_jacobi_div l h (tp,src,cmap,cinv)
                           n b p0 d)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co can ch man cpt hau con mer inj bas p0" THEN
  SUBGOAL_THEN `(curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
       cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
         n (b:num->(B->B)->bool)) subgroup_of (product_group {i:num | i < n}
           (\i. ring_additive_group complex_ring))` (LABEL_TAC "sgL") THENL
   [REWRITE_TAC[curve_period_lattice; SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
       cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
         n (b:num->(B->B)->bool)) normal_subgroup_of (product_group {i:num | i
           < n} (\i. ring_additive_group complex_ring))` (LABEL_TAC "nL")
             THENL
   [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_PRODUCT_GROUP;
      ABELIAN_RING_ADDITIVE_GROUP] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. (curve_abel_jacobi_div (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
       cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
         n (b:num->(B->B)->bool) (p0:B->bool)) d IN group_carrier
           (product_group {i:num | i < n} (\i. ring_additive_group
             complex_ring))` (LABEL_TAC "inG") THENL
   [REWRITE_TAC[curve_abel_jacobi_div; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
      COMPLEX_RING_CLAUSES; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated (free_abelian_group
    {w:B->bool | curve_place (complex_ring,l:B ring) (h:complex->B) w})
       {d:(B->bool)frag | curve_divisor_degree (complex_ring,l:B ring)
         (h:complex->B) d = &0}) =
     {d | d IN group_carrier (free_abelian_group {w:B->bool | curve_place
       (complex_ring,l:B ring) (h:complex->B) w}) /\ curve_divisor_degree
         (complex_ring,l:B ring) (h:complex->B) d = &0}` (LABEL_TAC "D0c")
           THENL
   [ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN
    SUBGOAL_THEN `group_carrier (free_abelian_group {w:B->bool | curve_place
      (complex_ring,l:B ring) (h:complex->B) w}) INTER
       {d:(B->bool)frag | curve_divisor_degree (complex_ring,l:B ring)
         (h:complex->B) d = &0} =
       {d | d IN group_carrier (free_abelian_group {w:B->bool | curve_place
         (complex_ring,l:B ring) (h:complex->B) w}) /\ curve_divisor_degree
           (complex_ring,l:B ring) (h:complex->B) d = &0}` SUBST1_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_ZERO_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(subgroup_generated (free_abelian_group {w:B->bool |
    curve_place (complex_ring,l:B ring) (h:complex->B) w})
       {d:(B->bool)frag | curve_divisor_degree (complex_ring,l:B ring)
         (h:complex->B) d = &0})`; `quotient_group (product_group {i:num | i <
           n} (\i. ring_additive_group complex_ring)) (curve_period_lattice
             (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
       cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
         n (b:num->(B->B)->bool))`;
    `right_coset (product_group {i:num | i < n} (\i. ring_additive_group
      complex_ring)) (curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
       cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
         n (b:num->(B->B)->bool)) o (curve_abel_jacobi_div (l:B ring)
           (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
       cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
         n (b:num->(B->B)->bool) (p0:B->bool))`]
           FIRST_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `(product_group
     {i:num | i < n} (\i. ring_additive_group complex_ring))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      REWRITE_TAC[CURVE_ABEL_JACOBI_DIV_HOMOMORPHISM];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_RIGHT_COSET THEN FIRST_ASSUM
        ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[group_kernel; group_image] THEN
  USE_THEN "nL" (fun th -> REWRITE_TAC[MATCH_MP QUOTIENT_GROUP_ID th]) THEN
  USE_THEN "D0c" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`;
          `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
        `p0:B->bool`] CURVE_ABEL_JACOBI_DIV_IMAGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[o_THM; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`;
          `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
        `p0:B->bool`] CURVE_ABEL_JACOBI_DIV_KERNEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  USE_THEN "nL" (fun th ->
    REWRITE_TAC[GSYM(MATCH_MP (CONJUNCT1 QUOTIENT_GROUP) th)]) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER;
              RIGHT_COSET_SUBGROUP_GENERATED; curve_pic0]);;

(* ------------------------------------------------------------------------- *)
(* The group of degree 0 divisor classes as a real torus: with a lattice     *)
(* basis lb, the class ee r is the one whose divisors have the Abel-Jacobi   *)
(* image sum_k r k * lb k modulo the lattice.                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_REAL_TORUS = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
   (b:num->(B->B)->bool) (p0:B->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        curve_place (complex_ring,l) h p0
        ==> ?(lb:num->num->complex) (ee:(num->real)->(B->bool)frag->bool).
              (!u:num->complex.
                  ?r:num->real.
                      !i. i < n
                          ==> u i = vsum {k | k < 2 * n}
                                     (\k. Cx(r k) * lb k i)) /\
              (!r:num->real.
                  (!i. i < n
                       ==> vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i) =
                           Cx(&0))
                  ==> !k. k < 2 * n ==> r k = &0) /\
              (!u. u IN curve_period_lattice l h (tp,src,cmap,cinv) n b <=>
                   ?m:num->int.
                       u = RESTRICTION {i | i < n}
                            (\i. vsum {k | k < 2 * n}
                                  (\k. Cx(real_of_int(m k)) * lb k i))) /\
              (!r. ee r IN group_carrier (curve_pic0 (complex_ring,l) h)) /\
              (!r r'. ee (\k. r k + r' k) =
                      group_mul (curve_pic0 (complex_ring,l) h)
                       (ee r) (ee r')) /\
              (!r. ee r = group_id (curve_pic0 (complex_ring,l) h) <=>
                   !k. k IN {k | k < 2 * n} ==> integer (r k)) /\
              (!r d. d IN group_carrier
                           (free_abelian_group
                             {w | curve_place (complex_ring,l) h w}) /\
                     curve_divisor_degree (complex_ring,l) h d = &0
                     ==> (right_coset
                           (free_abelian_group
                             {w | curve_place (complex_ring,l) h w})
                           (curve_principal_divisors (complex_ring,l) h INTER
                            {d | curve_divisor_degree (complex_ring,l) h d =
                                 &0}) d = ee r <=>
                          RESTRICTION {i | i < n}
                           (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv)
                                 n b p0 d i -
                                vsum {k | k < 2 * n}
                                 (\k. Cx(r k) * lb k i)) IN
                          curve_period_lattice l h (tp,src,cmap,cinv) n b))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun hyp ->
  let hyp12 = end_itlist CONJ (butlast (CONJUNCTS hyp)) in
  MP_TAC(MATCH_MP CURVE_PERIOD_LATTICE_REAL_BASIS hyp12) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `lb:num->num->complex` THEN
  DISCH_THEN(fun lth ->
  let l1,lt = CONJ_PAIR lth in
  let l2,l3 = CONJ_PAIR lt in
  MP_TAC(MATCH_MP CURVE_PIC0_PERIOD_ISOMORPHISM hyp) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((B->bool)frag->bool)->(num->complex)->bool`
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "gd"))) THEN
  REWRITE_TAC[group_isomorphism; group_isomorphisms;
              LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `gi:((num->complex)->bool)->((B->bool)frag->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ghom") (CONJUNCTS_THEN2
   (LABEL_TAC "gihom") (CONJUNCTS_THEN2 (LABEL_TAC "gig")
     (LABEL_TAC "ggi")))) THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1 hyp) THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool)) subgroup_of
    (product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))`
  (LABEL_TAC "sgL") THENL
   [REWRITE_TAC[curve_period_lattice; SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool)) normal_subgroup_of
    (product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))`
  (LABEL_TAC "nL") THENL
   [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_PRODUCT_GROUP;
             ABELIAN_RING_ADDITIVE_GROUP] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r:num->real.
      (RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r:num->real) k) *
                   (lb:num->num->complex) k i))) IN
      group_carrier
       (product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))`
  (LABEL_TAC "uin") THENL
   [REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(r:num->real) (r':num->real).
      (RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r:num->real) k + (r':num->real) k) *
                   (lb:num->num->complex) k i))) =
      group_mul
       (product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))
       (RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r:num->real) k) *
                   (lb:num->num->complex) k i)))
       (RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r':num->real) k) *
                   (lb:num->num->complex) k i)))`
  (LABEL_TAC "uadd") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    REWRITE_TAC[CX_ADD; COMPLEX_ADD_RDISTRIB] THEN
    MATCH_MP_TAC VSUM_ADD THEN REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier
              (product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))
        ==> (right_coset
       (product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))
       (curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool))
       (u:num->complex)) IN
            group_carrier
             (quotient_group
       (product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))
       (curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool)))`
  (LABEL_TAC "cin") THENL
   [USE_THEN "nL" (fun th ->
      REWRITE_TAC[MATCH_MP (CONJUNCT1 QUOTIENT_GROUP) th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\r:num->real.
      (gi:((num->complex)->bool)->((B->bool)frag->bool))
      (right_coset
       (product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))
       (curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool))
       (RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r:num->real) k) *
                   (lb:num->num->complex) k i))))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ACCEPT_TAC l1;
    ACCEPT_TAC l2;
    ACCEPT_TAC l3;
    GEN_TAC THEN
    USE_THEN "gihom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "cin" MATCH_MP_TAC THEN USE_THEN "uin" MATCH_ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`r:num->real`; `r':num->real`] THEN
    USE_THEN "uadd" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`(product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))`;
      `(curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool))`;
      `(RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r:num->real) k) *
                   (lb:num->num->complex) k i)))`;
      `(RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r':num->real) k) *
                   (lb:num->num->complex) k i)))`]
     QUOTIENT_GROUP_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THEN USE_THEN "uin" MATCH_ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "gihom" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
    USE_THEN "cin" MATCH_MP_TAC THEN USE_THEN "uin" MATCH_ACCEPT_TAC;
    X_GEN_TAC `r:num->real` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    TRANS_TAC EQ_TRANS
     `(RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r:num->real) k) *
                   (lb:num->num->complex) k i))) IN
      (curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`(product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))`;
        `(curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool))`;
        `(RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r:num->real) k) *
                   (lb:num->num->complex) k i)))`]
       RIGHT_COSET_EQ_SUBGROUP) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; USE_THEN "uin" MATCH_ACCEPT_TAC];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      EQ_TAC THEN DISCH_TAC THENL
       [USE_THEN "ggi" (MP_TAC o SPEC
         `(right_coset
       (product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))
       (curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool))
       (RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r:num->real) k) *
                   (lb:num->num->complex) k i))))`) THEN
        ANTS_TAC THENL
         [USE_THEN "cin" MATCH_MP_TAC THEN USE_THEN "uin" MATCH_ACCEPT_TAC;
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "ghom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
          GEN_REWRITE_RULE I [group_homomorphism]) THEN
        USE_THEN "nL" (fun th -> REWRITE_TAC[MATCH_MP QUOTIENT_GROUP_ID th]);
        ASM_REWRITE_TAC[] THEN
        USE_THEN "gihom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
          GEN_REWRITE_RULE I [group_homomorphism]) THEN
        USE_THEN "nL" (fun th -> REWRITE_TAC[MATCH_MP QUOTIENT_GROUP_ID th])];
      REWRITE_TAC[l3] THEN REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_TAC `m:num->int`) THEN
        MP_TAC(SPEC `\k:num. (r:num->real) k - real_of_int((m:num->int) k)`
          l2) THEN
        REWRITE_TAC[CX_SUB; COMPLEX_SUB_RDISTRIB] THEN
        SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT] THEN
        ANTS_TAC THENL
         [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_SUB_REFL];
          ALL_TAC] THEN
        REWRITE_TAC[REAL_SUB_0] THEN DISCH_TAC THEN
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGER_REAL_OF_INT];
        DISCH_TAC THEN
        EXISTS_TAC `\k:num. int_of_real((r:num->real) k)` THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[CONJUNCT2 int_tybij] THEN DISCH_THEN(ACCEPT_TAC o SYM)]];
    MAP_EVERY X_GEN_TAC [`r:num->real`; `d:(B->bool)frag`] THEN
    DISCH_THEN(fun dth ->
      STRIP_ASSUME_TAC dth THEN
      USE_THEN "gd" (fun gd -> LABEL_TAC "gdd" (MATCH_MP gd dth))) THEN
    SUBGOAL_THEN
     `(right_coset
       (free_abelian_group
        {w | curve_place (complex_ring,l:B ring) (h:complex->B) w})
       (curve_principal_divisors (complex_ring,l:B ring) (h:complex->B) INTER
       {d | curve_divisor_degree (complex_ring,l) h d = &0})
       (d:(B->bool)frag)) IN
      group_carrier (curve_pic0 (complex_ring,l:B ring) (h:complex->B))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(right_coset
       (product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))
       (curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool))
       (curve_abel_jacobi_div (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool) (p0:B->bool) (d:(B->bool)frag))) =
      (right_coset
       (product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))
       (curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool))
       (RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r:num->real) k) *
                   (lb:num->num->complex) k i))))` THEN
    CONJ_TAC THENL
     [EQ_TAC THEN DISCH_TAC THENL
       [REMOVE_THEN "gdd" (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "ggi" MATCH_MP_TAC THEN USE_THEN "cin" MATCH_MP_TAC THEN
        USE_THEN "uin" MATCH_ACCEPT_TAC;
        USE_THEN "gig" (fun gig ->
          FIRST_ASSUM(fun cth -> MP_TAC(MATCH_MP gig cth))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
      MP_TAC(ISPECL
       [`(product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring))`;
        `(curve_period_lattice (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool))`;
        `(curve_abel_jacobi_div (l:B ring) (h:complex->B)
       (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
        cmap:(B->bool)->(B->bool)->complex,
        cinv:(B->bool)->complex->(B->bool))
       n (b:num->(B->B)->bool) (p0:B->bool) (d:(B->bool)frag))`;
        `(RESTRICTION {i:num | i < n}
        (\i. vsum {k | k < 2 * n}
              (\k. Cx((r:num->real) k) *
                   (lb:num->num->complex) k i)))`]
       RIGHT_COSET_EQ) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        CONJ_TAC THENL
         [REWRITE_TAC[curve_abel_jacobi_div; PRODUCT_GROUP;
                      RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                      RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
          USE_THEN "uin" MATCH_ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[group_div; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
                  COMPLEX_RING_CLAUSES] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      SIMPLE_COMPLEX_ARITH_TAC]])));;

the_interface := mg_lat_abel_saved_interface;;
type_invention_error := mg_lat_abel_saved_tie;;
