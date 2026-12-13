(* ========================================================================= *)
(* Places of a function field over an algebraically closed field: a place    *)
(* with ord (x - a0) > 0, the residue field, and decomposition = inertia.    *)
(* For k algebraically closed and l a function field over k (field_extension *)
(* (k,l) h): (1) if x is transcendental and l is finite separable over k(x), *)
(* then for every a0 in k some place w has curve_ord l w (x - h a0) > 0; (2) *)
(* for a place w of nonzero degree, the residue field of w is isomorphic to  *)
(* k by the inverse of c |-> coset of h c; (3) an automorphism of l over a   *)
(* subfield containing h k that maps w onto itself lies in the inertia group *)
(* of w (it acts trivially on the residue field).                            *)
(*                                                                           *)
(* Route: (1) the prime (x - a0) of k[x] (SUBRING_GENERATED_ADJOIN_PRIME)    *)
(* and CURVE_PLACE_OVER_VALUATION_SUBRING_PRIME; (2), (3)                    *)
(* CURVE_PLACE_RESIDUE_CONSTANT_ALGCLOSED. No new definitions, overloads or  *)
(* infixes.                                                                  *)
(* Numeral priority: real, pinned after the needs;                           *)
(* prioritize_real at the end, then the interface is restored.               *)
(* ========================================================================= *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/dedekind_extension.ml";;
needs "FLT/curveintmodel.ml";;
needs "FLT/curvelinsys.ml";;

let curveplacealgclosed_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A place with ord (x - a0) > 0 over each constant a0.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_EXISTS_ORD_POS_SUB_CONST = prove
 (`!k l (h:A->B) x a0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     transcendental_over (k,l) h x /\
     finite_extension
      (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
     separable_extension
      (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
     a0 IN ring_carrier k
     ==> ?w. curve_place (k,l) h w /\ &0 < curve_ord l w (ring_sub l x (h a0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `valuation_subring k (ring_carrier (k:A ring))` ASSUME_TAC
  THENL
   [ASM_REWRITE_TAC[valuation_subring; subring_of; SUBSET_REFL] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_carrier (k:A ring)`; `x:B`; `a0:A`]
   (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] SUBRING_GENERATED_ADJOIN_PRIME))
  THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `ring_carrier (k:A ring)`; `x:B`;
    `ring_carrier (subring_generated l (x INSERT IMAGE (h:A->B)
                                         (ring_carrier k)))`;
    `IMAGE (\t. ring_mul l (ring_sub l x ((h:A->B) a0)) t)
      (ring_carrier (subring_generated l (x INSERT IMAGE h (ring_carrier k))))`;
    `a0:A`] CURVE_PLACE_OVER_VALUATION_SUBRING_PRIME) THEN
  ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE];
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `\y:B. y`; `b:B`] INTEGRAL_ELEMENT_IMAGE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
    REWRITE_TAC[GSYM I_DEF];
    X_GEN_TAC `a:A` THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:A->B) (ring_0 k) = ring_0 l` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 (l:B ring)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RZERO THEN
        MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
        SMT_TAC[RING_0; SUBRING_GENERATED]];
      ASM_MESON_TAC[RING_INV]];
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_1 (l:B ring)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RID THEN
      MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
      SMT_TAC[RING_1; SUBRING_GENERATED]]]);;

(* ------------------------------------------------------------------------- *)
(* The residue field of a place of nonzero degree is k.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_RESIDUE_FIELD_ISO_ALGCLOSED = prove
 (`!k l (h:A->B) w m.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_place (k,l) h w /\ ~(curve_place_degree (k,l) h w = 0) /\
     maximal_ideal (subring_generated l w) m
     ==> ?e. ring_isomorphism (quotient_ring (subring_generated l w) m,k) e /\
             !c. c IN ring_carrier k
                 ==> e (ring_coset (subring_generated l w) m (h c)) = c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_ideal (subring_generated l w) (m:B->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated l w) = (w:B->bool)`
  ASSUME_TAC THENL [ASM_MESON_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC]
    THEN
  SUBGOAL_THEN `ring_monomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,subring_generated l w) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[ring_monomorphism];
    ALL_TAC] THEN
  ABBREV_TAC `rsd = ring_coset (subring_generated l w) m o (h:A->B)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,quotient_ring (subring_generated l w) m)
                      (rsd:A->B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "rsd" THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated l (w:B->bool)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_EPIMORPHISM_RING_COSET; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism (k,quotient_ring (subring_generated l w) m)
                     (rsd:A->B->bool)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[RING_ISOMORPHISM] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `z:B->bool` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `(h:A->B) c` THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "rsd" THEN ASM_SIMP_TAC[o_THM];
        DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
          CURVE_PLACE_RESIDUE_CONSTANT_ALGCLOSED) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "rsd" THEN REWRITE_TAC[o_THM] THEN
        ASM_SIMP_TAC[RING_COSET_EQ] THEN
        REWRITE_TAC[ring_sub; SUBRING_GENERATED] THEN
        REWRITE_TAC[GSYM ring_sub] THEN
        ASM_MESON_TAC[CURVE_PLACE_MAXIMAL_IDEAL]];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
      EXPAND_TAC "rsd" THEN REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_sub l ((h:A->B) x) (h y) IN m` MP_TAC THENL
       [UNDISCH_TAC
         `ring_coset (subring_generated l w) m ((h:A->B) x) =
          ring_coset (subring_generated l w) m (h y)` THEN
        ASM_SIMP_TAC[RING_COSET_EQ] THEN
        REWRITE_TAC[ring_sub; SUBRING_GENERATED];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub l ((h:A->B) x) (h y) = h (ring_sub k x y)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; ring_monomorphism];
        ALL_TAC] THEN
      DISCH_TAC THEN SUBGOAL_THEN
       `(h:A->B) (ring_sub k x y) IN
        {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`
      MP_TAC THENL [ASM_MESON_TAC[CURVE_PLACE_MAXIMAL_IDEAL]; ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THENL
       [ASM_SMT_TAC[ring_monomorphism; RING_SUB; RING_0; RING_SUB_EQ_0;
                      RING_HOMOMORPHISM_0];
        UNDISCH_TAC `~(ring_inv l ((h:A->B) (ring_sub k x y)) IN w)` THEN
        ASM_SMT_TAC[FIELD_HOMOMORPHISM_INV; ring_monomorphism; RING_SUB;
                      RING_INV]]];
    REWRITE_TAC[ring_isomorphism] THEN
    DISCH_THEN(X_CHOOSE_TAC `g:(B->bool)->A`) THEN
    EXISTS_TAC `g:(B->bool)->A` THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_isomorphism] THEN EXISTS_TAC `rsd:A->B->bool` THEN
      ASM_SMT_TAC[RING_ISOMORPHISMS_SYM];
      RULE_ASSUM_TAC(REWRITE_RULE[ring_isomorphisms]) THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_coset (subring_generated l w) m ((h:A->B) c) =
                    rsd c` SUBST1_TAC THENL
       [EXPAND_TAC "rsd" THEN REWRITE_TAC[o_THM]; ASM_MESON_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Decomposition = inertia at a place of nonzero degree.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_INERTIA_OF_DECOMPOSITION_ALGCLOSED = prove
 (`!k l (h:A->B) (e:C ring) (g:C->B) w m f.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_place (k,l) h w /\ ~(curve_place_degree (k,l) h w = 0) /\
     maximal_ideal (subring_generated l w) m /\
     field_extension (e,l) g /\
     (!c. c IN ring_carrier k ==> h c IN IMAGE g (ring_carrier e)) /\
     f IN group_carrier (galois_group (e,l) g) /\ IMAGE f w = w
     ==> f IN group_carrier (inertia_group (e,l) g (subring_generated l w) m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_ideal (subring_generated l w) (m:B->bool)` ASSUME_TAC
  THENL [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  UNDISCH_TAC `f IN group_carrier (galois_group (e,l) (g:C->B))` THEN
  GEN_REWRITE_TAC LAND_CONV [IN_GALOIS_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l) (f:B->B) /\
    (!x y. x IN ring_carrier l /\ y IN ring_carrier l /\ f x = f y
           ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM;
                  ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier l ==> (f x IN w <=> x IN w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN SUBGOAL_THEN `(f:B->B) x IN IMAGE f w` MP_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
      DISCH_TAC THEN UNDISCH_TAC `IMAGE (f:B->B) w = w` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`
  SUBST_ALL_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier l
          ==> ((f y IN w /\ (f y = ring_0 l \/ ~(ring_inv l (f y) IN w))) <=>
               (y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_inv l ((f:B->B) y) = f (ring_inv l y)` SUBST1_TAC
    THENL [ASM_SMT_TAC[FIELD_HOMOMORPHISM_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->B) y = ring_0 l <=> y = ring_0 l` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_INV];
    ALL_TAC] THEN
  REWRITE_TAC[inertia_group] THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
  CONJ_TAC THENL [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_GALOIS_GROUP];
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      ASM_SMT_TAC[SUBSET];
      STRIP_TAC THEN UNDISCH_TAC `IMAGE (f:B->B) w = w` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `y:B` THEN ASM_SMT_TAC[SUBSET]];
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_PLACE_RESIDUE_CONSTANT_ALGCLOSED) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(f:B->B) ((h:A->B) c) = h c` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l ((f:B->B) x) x =
      ring_sub l (f (ring_sub l x ((h:A->B) c))) (ring_sub l x (h c))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(f:B->B) (ring_sub l x ((h:A->B) c)) = ring_sub l (f x) (h c)`
      SUBST1_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB]; ALL_TAC] THEN
      SUBGOAL_THEN `(f:B->B) x IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub r (a:A) x = ring_sub r (ring_sub r a b) (ring_sub r x b)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `y = ring_sub l x ((h:A->B) c)` THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_SUB]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (w:B->bool)`;
      `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
      `(f:B->B) y`; `y:B`] IN_RING_IDEAL_SUB) THEN
    REWRITE_TAC[ring_sub; SUBRING_GENERATED] THEN
    REWRITE_TAC[GSYM ring_sub; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
    ASM_SMT_TAC[]]);;

prioritize_real();;

the_interface := curveplacealgclosed_saved_interface;;
