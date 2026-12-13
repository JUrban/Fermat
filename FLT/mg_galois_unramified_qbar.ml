(* ========================================================================= *)
(* MINKOWSKI'S THEOREM IN GALOIS FORM: the Galois group of a Galois          *)
(* extension of the rationals has no proper open normal subgroup that        *)
(* contains the inertia groups of all valuations over all primes.            *)
(*                                                                           *)
(* Setting: k a field of characteristic 0 that is Galois over its prime      *)
(* field subfield_generated k {} (for instance an algebraic closure of the   *)
(* rationals), G = galois_group (subfield_generated k {},k) I with the Krull *)
(* topology of FLT/infgalois.ml, and for a valuation subring v of k          *)
(* with maximal ideal m over a prime p (valuation_lies_over k (v,m) p of     *)
(* FLT/galrep.ml) its inertia group                                          *)
(* inertia_group (subfield_generated k {},k) I (subring_generated k v) m.    *)
(*                                                                           *)
(* THE THEOREMS.                                                             *)
(*  NUMBER_FIELD_GALOIS_INERTIA_TRIVIAL_RATIONAL: a number                   *)
(*     field k, Galois over its prime field, in which every rational prime   *)
(*     p lies in SOME prime of the ring of integers whose inertia group is   *)
(*     trivial, has degree 1 over its prime field.                           *)
(*  MAXIMAL_UNRAMIFIED_OUTSIDE_EMPTY_RATIONAL: over a                        *)
(*     field of degree 1 over the rationals the maximal extension unramified *)
(*     at all primes (maximal_unramified_outside .. {}) is the field itself. *)
(*  QBAR_INERTIA_GROUP_VALUATION_RESTRICTION: restriction to a finite Galois *)
(*     subfield e maps the inertia group of (v,m) ONTO the inertia group of  *)
(*     the prime m INTER O_e of the number field subfield_generated k e.     *)
(*  QBAR_FINITE_GALOIS_SUBFIELD_UNRAMIFIED: a finite Galois subfield of k on *)
(*     which every element of every inertia group acts as the identity is    *)
(*     the prime field.                                                      *)
(*  QBAR_OPEN_NORMAL_SUBGROUP_INERTIA: an open normal subgroup of G that     *)
(*     contains the inertia group of every valuation over every prime is G.  *)
(*  QBAR_HOMOMORPHISM_UNRAMIFIED_TRIVIAL: a homomorphism of G into any group *)
(*     that is trivial on the pointwise stabilizer of a finite subset of k   *)
(*     (continuity) and on every inertia group is trivial.                   *)
(*  QBAR_ALGEBRAIC_CLOSURE_HOMOMORPHISM_UNRAMIFIED_TRIVIAL: the same for an  *)
(*     algebraically closed k (an algebraic closure of the rationals).       *)
(*                                                                           *)
(* The proofs: Minkowski's theorem itself is NUMBER_FIELD_UNRAMIFIED_        *)
(* RATIONAL of ANT/inertia_generators.ml (a number field in which no prime   *)
(* ramifies has degree 1; from the discriminant bound of ANT/minkowski_      *)
(* theory.ml), and for a Galois extension a prime p is unramified as soon as *)
(* ONE prime over it has trivial inertia group (NUMBER_FIELD_GALOIS_         *)
(* SPLITTING_TYPES of ANT/decomposition_field.ml). The inertia group of the  *)
(* prime m INTER O_e is the image of the inertia group of (v,m) by QBAR_     *)
(* INERTIA_GROUP_RESTRICTION of FLT/qbar.ml, read in the typing of           *)
(* valuation_lies_over through ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_    *)
(* INERTIA; every prime has a valuation over it (VALUATION_SUBRING_OVER_     *)
(* PRIME). The fixed field of an open normal subgroup N is a finite Galois   *)
(* subfield with Galois group N over it (GALOIS_GROUP_OPEN_NORMAL_LEVEL of   *)
(* FLT/infgalois.ml); a subgroup is open exactly when it contains the        *)
(* pointwise stabilizer of a finite set (OPEN_IN_KRULL_TOPOLOGY_SUBGROUP),   *)
(* and the kernel of a homomorphism is normal.                               *)
(*                                                                           *)
(* The numeral priorities are pinned between the needs lines, so that every  *)
(* file is read under an order that it has in other loads. The text is       *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

let mg_galois_unramified_qbar_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/galrep.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "ANT/minkowski_theory.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "ANT/inertia_generators.ml";;
type_invention_error := true;;

let mg_galois_unramified_qbar_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A number field, Galois over its prime field, in which every rational      *)
(* prime lies in some prime of the ring of integers with trivial inertia     *)
(* group, has degree 1.                                                      *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_GALOIS_INERTIA_TRIVIAL_RATIONAL = prove
 (`!k:A ring.
        number_field k /\ galois_extension(subfield_generated k {},k) I /\
        (!p. prime p
             ==> ?Q. prime_ideal (ring_of_integers k) Q /\
                     ring_of_num k p IN Q /\
                     group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (ring_of_integers k) Q) = {I})
        ==> extension_degree(subfield_generated k {},k) I = 1`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "triv"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  SUBGOAL_THEN `ring_0(subfield_generated (k:A ring) {}) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  MATCH_MP_TAC NUMBER_FIELD_UNRAMIFIED_RATIONAL THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
               PRIME_SUBFIELD_SUBFIELD_GENERATED; EXTENSION_DEGREE_REFL] THEN
  X_GEN_TAC `p0:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p0:A->bool`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  REMOVE_THEN "triv" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:A->bool` o last o CONJUNCTS) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `ideal_generated
                   (ring_of_integers(subfield_generated (k:A ring) {}))
                   {ring_of_num k p}`; `Q:A->bool`]
    NUMBER_FIELD_GALOIS_SPLITTING_TYPES) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The image of the inertia group of a valuation of k in the Galois group of *)
(* a finite Galois subfield e is the inertia group of the prime m INTER O_e. *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_GROUP_VALUATION_RESTRICTION = prove
 (`!(k:A ring) p v m e.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> IMAGE (\f x. if x IN e then f x else x)
                  (group_carrier
                    (inertia_group(subfield_generated k {},k) I
                       (subring_generated k v) m)) =
            group_carrier
             (inertia_group(subfield_generated k {},
                            subfield_generated k e) I
               (ring_of_integers(subfield_generated k e))
               (m INTER
                ring_carrier(ring_of_integers(subfield_generated k e))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC QBAR_INERTIA_GROUP_RESTRICTION THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A finite Galois subfield on which all inertia groups act trivially is the *)
(* prime field: no rational prime ramifies in it.                            *)
(* ------------------------------------------------------------------------- *)

let QBAR_FINITE_GALOIS_SUBFIELD_UNRAMIFIED = prove
 (`!(k:A ring) e.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        (!p v m f x.
             prime p /\ valuation_lies_over k (v,m) p /\
             f IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m) /\
             x IN e
             ==> f x = x)
        ==> e = ring_carrier(subfield_generated k {})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "triv")))) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `subfield_generated (k:A ring) e`
    NUMBER_FIELD_GALOIS_INERTIA_TRIVIAL_RATIONAL) THEN
  ASM_REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED;
                  RING_OF_NUM_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_SUBRING_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) p` ASSUME_TAC THENL
     [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
    EXISTS_TAC
     `m INTER
      ring_carrier(ring_of_integers(subfield_generated (k:A ring) e))` THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `e:A->bool`] QBAR_PRIME_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `&p:int`) THEN
        REWRITE_TAC[RING_OF_INT_OF_NUM; INT_DIVIDES_REFL];
        MP_TAC(ISPECL [`ring_of_integers(subfield_generated (k:A ring) e)`;
                       `p:num`] RING_OF_NUM) THEN
        REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `e:A->bool`] QBAR_INERTIA_GROUP_VALUATION_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(SET_RULE
     `~((s:A->bool) = {}) /\ (!x. x IN s ==> (f:A->B) x = a)
      ==> IMAGE f s = {a}`) THEN
    REWRITE_TAC[GROUP_CARRIER_NONEMPTY] THEN
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    REMOVE_THEN "triv" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `subfield_generated (k:A ring) e`] EXTENSION_DEGREE_EQ_1) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Minkowski's theorem in Galois form: an open normal subgroup that contains *)
(* all inertia groups is the whole Galois group.                             *)
(* ------------------------------------------------------------------------- *)

let QBAR_OPEN_NORMAL_SUBGROUP_INERTIA = prove
 (`!(k:A ring) N.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        N normal_subgroup_of galois_group(subfield_generated k {},k) I /\
        open_in (krull_topology(subfield_generated k {},k) I) N /\
        (!p v m. prime p /\ valuation_lies_over k (v,m) p
                 ==> group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) SUBSET N)
        ==> N = group_carrier(galois_group(subfield_generated k {},k) I)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "inert"))))) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `N:(A->A)->bool`] GALOIS_GROUP_OPEN_NORMAL_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fixed_field (k:A ring) (N:(A->A)->bool)`]
    QBAR_FINITE_GALOIS_SUBFIELD_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_FIXED_FIELD] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REMOVE_THEN "inert" (MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`])
    THEN ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)))) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* A continuous homomorphism of the Galois group that is trivial on all      *)
(* inertia groups is trivial: its kernel is an open normal subgroup.         *)
(* ------------------------------------------------------------------------- *)

let QBAR_HOMOMORPHISM_UNRAMIFIED_TRIVIAL = prove
 (`!(k:A ring) (U:B group) c.
        ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        group_homomorphism (galois_group (subfield_generated k {},k) I,U) c /\
        (?s. FINITE s /\ s SUBSET ring_carrier k /\
             !a. a IN group_carrier
                       (galois_group (subfield_generated k {},k) I) /\
                 (!y. y IN s ==> a y = y)
                 ==> c a = group_id U) /\
        (!r v mm a.
             prime r /\ valuation_lies_over k (v,mm) r /\
             a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> c a = group_id U)
        ==> !a. a IN group_carrier
                      (galois_group (subfield_generated k {},k) I)
                ==> c a = group_id U`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `s:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cont"))))
      (LABEL_TAC "inert"))))) THEN
  ABBREV_TAC
   `N = group_kernel
         (galois_group (subfield_generated (k:A ring) {},k) I,(U:B group))
         c` THEN
  SUBGOAL_THEN
   `!a:A->A. a IN N <=>
             a IN group_carrier
                   (galois_group (subfield_generated k {},k) I) /\
             c a = group_id (U:B group)`
  (LABEL_TAC "N") THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[group_kernel; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(N:(A->A)->bool) normal_subgroup_of
    galois_group (subfield_generated k {},k) I`
  ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:(A->A)->bool`]
    QBAR_OPEN_NORMAL_SUBGROUP_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                     `k:A ring`; `N:(A->A)->bool`]
        OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "cont" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`r:num`; `v:A->bool`; `mm:A->bool`] THEN
      STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
      X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [POP_ASSUM MP_TAC THEN REWRITE_TAC[inertia_group] THEN
        MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
        REMOVE_THEN "inert" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`r:num`; `v:A->bool`; `mm:A->bool`] THEN
        ASM_REWRITE_TAC[]]];
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same for an algebraically closed field of characteristic 0, Galois    *)
(* over its prime field (an algebraic closure of the rationals).             *)
(* ------------------------------------------------------------------------- *)

let QBAR_ALGEBRAIC_CLOSURE_HOMOMORPHISM_UNRAMIFIED_TRIVIAL = prove
 (`!(k:D ring) (U:B group) c.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        group_homomorphism (galois_group (subfield_generated k {},k) I,U) c /\
        (?s. FINITE s /\ s SUBSET ring_carrier k /\
             !a. a IN group_carrier
                       (galois_group (subfield_generated k {},k) I) /\
                 (!y. y IN s ==> a y = y)
                 ==> c a = group_id U) /\
        (!r v mm a.
             prime r /\ valuation_lies_over k (v,mm) r /\
             a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> c a = group_id U)
        ==> !a. a IN group_carrier
                      (galois_group (subfield_generated k {},k) I)
                ==> c a = group_id U`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_ACCEPT_TAC QBAR_HOMOMORPHISM_UNRAMIFIED_TRIVIAL);;

the_interface := mg_galois_unramified_qbar_saved_interface;;
type_invention_error := mg_galois_unramified_qbar_saved_tie;;
