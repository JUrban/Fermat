(* ========================================================================= *)
(* The finite layers of the local field inside an algebraic closure of Q:    *)
(* the groups.                                                               *)
(*                                                                           *)
(* Setting and notation of FLT/mg_loc_defs.ml: k an algebraic closure        *)
(* of Q, (v,m) a place of k over the prime p, D and I its decomposition and  *)
(* inertia groups, G_f = local_layer_group k m p f for f >= 1, q = p^f, and  *)
(* I1 = local_layer_inertia k v m p. This file has:                          *)
(*                                                                           *)
(*   the layer groups and I1 in explicit form                                *)
(*       (LOCAL_LAYER_GROUP_CARRIER, LOCAL_LAYER_GROUP_DECOMPOSITION,        *)
(*        LOCAL_LAYER_INERTIA_CARRIER)                                       *)
(*   every element of D keeps v and m, and I acts trivially modulo m         *)
(*       (QBAR_DECOMPOSITION_GROUP_STABLE, QBAR_DECOMPOSITION_GROUP_FORMS,   *)
(*        QBAR_INERTIA_GROUP_RESIDUE)                                        *)
(*   for z of order p, z - 1 lies in m and p is a unit of v times            *)
(*   (z - 1)^(p - 1)            (QBAR_PRIME_UNIT_LAMBDA_POW); the unit is    *)
(*   -1 modulo m: p / (z - 1)^(p - 1) + 1 lies in m, by the binomial         *)
(*   expansion of (1 + (z - 1))^p = 1                                        *)
(*       (RING_POW_ONE_ADD_PRIME, QBAR_PRIME_LAMBDA_POW_RESIDUE,             *)
(*        QBAR_PRIME_LAMBDA_POW_RESIDUE_MAP for any residue map)             *)
(*   the roots of 1 of order prime to p and 0 represent the residue field:   *)
(*   the w with w^q = w are q elements of v, distinct modulo m, and their    *)
(*   classes are the solutions of X^q = X in the residue field               *)
(*                               (QBAR_TEICHMULLER_LAYER)                    *)
(*   G_(n f) is normal in G_f, I1 is normal in G_f                           *)
(*       (LOCAL_LAYER_GROUP_NORMAL, LOCAL_LAYER_INERTIA_NORMAL)              *)
(*   some ph in G_f has ph(x) == x^q modulo m on v                           *)
(*                               (LOCAL_LAYER_FROBENIUS_EXISTS), with        *)
(*   ph^i(x) == x^(q^i)          (LOCAL_LAYER_FROBENIUS_POW) and ph^n in     *)
(*   G_(n f)                     (LOCAL_LAYER_FROBENIUS_POW_IN)              *)
(*   G_f is the disjoint union of the cosets ph^i G_(n f), i < n             *)
(*                               (LOCAL_LAYER_GROUP_COSETS)                  *)
(*                                                                           *)
(* Routes. The decomposition and inertia groups over a base field are the    *)
(* elements of those over Q that fix the base (IN_GALOIS_GROUP_SUBFIELD_     *)
(* GENERATED of Library/galois.ml). The residue map of the decomposition     *)
(* group (DECOMPOSITION_GROUP_RESIDUE_AUTOMORPHISM, ANT/decomposition.ml)    *)
(* sends an element of G_f to an automorphism of the residue field that      *)
(* fixes the solutions of X^q = X, so on the solutions of X^(q^n) = X it is  *)
(* a power i < n of the q-th power map (GALOIS_GROUP_FINITE_FIELD_EXPONENT,  *)
(* Library/finite_fields.ml); roots of 1 of order prime to p that agree      *)
(* modulo m are equal (QBAR_ROOTS_OF_UNITY_EQ_MOD, FLT/qbar.ml). The         *)
(* Frobenius element is a power of the one of IS_FROBENIUS_AT_EXISTS         *)
(* (FLT/galrep.ml) times an element of I that moves z back                   *)
(* (QBAR_CYCLOTOMIC_INERTIA_EPIMORPHISM_PRIME_POWER, FLT/                    *)
(* cycloinertia.ml).                                                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 39 theorems of this file are kept.  *)

needs "FLT/cycloinertia.ml";;
needs "FLT/qbarclosure.ml";;
needs "FLT/mg_loc_defs.ml";;

let mg_loc_groups_saved_interface = !the_interface;;
let mg_loc_groups_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Powers in a group of maps under composition.                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_FUNCTION_GROUP = prove
 (`!(G:(A->A)group) x n.
        group_id G = I /\ group_mul G = (o)
        ==> group_pow G x n = ITER n (\h. x o h) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ITER]);;

(* ------------------------------------------------------------------------- *)
(* The elementary facts on a valuation subring v of a field k with its       *)
(* maximal ideal m, in the operations of k.                                  *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_PLACE = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> field k /\ v subring_of k /\ v SUBSET ring_carrier k /\
            ring_carrier(subring_generated k v) = v /\
            ring_ideal (subring_generated k v) m /\ m SUBSET v /\
            ring_0 k IN m /\ ~(ring_1 k IN m) /\ ring_1 k IN v /\
            (!x. x IN v
                 ==> (ring_unit (subring_generated k v) x <=> ~(x IN m))) /\
            (!x. x IN ring_carrier k /\ ~(x IN v) ==> ring_inv k x IN m) /\
            (!x y. x IN v /\ y IN v /\ ring_mul k x y IN m
                   ==> x IN m \/ y IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated k v) (m:A->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 k:A IN v /\ ring_0 k:A IN v` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_1; IN_SUBRING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN m
           ==> x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))) /\
    (!x:A. x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v)) ==> x IN m)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[FIELD_NONTRIVIAL; RING_INV_1];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
    ASM_MESON_TAC[SUBSET; RING_INV_0];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (ring_inv k x):A = x` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT];
      ASM_MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [prime_ideal] o
      MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]]);;

(* The residue map of v in the operations of k.                              *)

let VALUATION_SUBRING_RESIDUE_MAP = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> field(quotient_ring (subring_generated k v) m) /\
            ring_homomorphism
             (subring_generated k v,quotient_ring (subring_generated k v) m)
             (ring_coset (subring_generated k v) m) /\
            (!x. x IN v
                 ==> ring_coset (subring_generated k v) m x IN
                     ring_carrier
                      (quotient_ring (subring_generated k v) m)) /\
            (!c. c IN ring_carrier(quotient_ring (subring_generated k v) m)
                 ==> ?x. x IN v /\
                         ring_coset (subring_generated k v) m x = c) /\
            (!x y. x IN v /\ y IN v
                   ==> (ring_coset (subring_generated k v) m x =
                        ring_coset (subring_generated k v) m y <=>
                        ring_sub k x y IN m)) /\
            (!x. x IN v
                 ==> (ring_coset (subring_generated k v) m x =
                      ring_0(quotient_ring (subring_generated k v) m) <=>
                      x IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; RING_HOMOMORPHISM_RING_COSET] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_0] THEN
  REPEAT CONJ_TAC THENL
   [SET_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `x:A`; `y:A`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_COSET_EQ_IDEAL THEN
    ASM_REWRITE_TAC[]]);;

let VALUATION_SUBRING_RESIDUE_MAP_OPS = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> ring_coset (subring_generated k v) m (ring_0 k) =
            ring_0(quotient_ring (subring_generated k v) m) /\
            ring_coset (subring_generated k v) m (ring_1 k) =
            ring_1(quotient_ring (subring_generated k v) m) /\
            (!x y. x IN v /\ y IN v
                   ==> ring_coset (subring_generated k v) m
                         (ring_add k x y) =
                       ring_add (quotient_ring (subring_generated k v) m)
                         (ring_coset (subring_generated k v) m x)
                         (ring_coset (subring_generated k v) m y)) /\
            (!x y. x IN v /\ y IN v
                   ==> ring_coset (subring_generated k v) m
                         (ring_mul k x y) =
                       ring_mul (quotient_ring (subring_generated k v) m)
                         (ring_coset (subring_generated k v) m x)
                         (ring_coset (subring_generated k v) m y)) /\
            (!x y. x IN v /\ y IN v
                   ==> ring_coset (subring_generated k v) m
                         (ring_sub k x y) =
                       ring_sub (quotient_ring (subring_generated k v) m)
                         (ring_coset (subring_generated k v) m x)
                         (ring_coset (subring_generated k v) m y)) /\
            (!x n. x IN v
                   ==> ring_coset (subring_generated k v) m
                         (ring_pow k x n) =
                       ring_pow (quotient_ring (subring_generated k v) m)
                         (ring_coset (subring_generated k v) m x) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW th) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB th) THEN
    MP_TAC(GEN_REWRITE_RULE I [ring_homomorphism] th)) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The setting: an algebraic closure of Q with a place over p.               *)
(* ------------------------------------------------------------------------- *)

let LOCAL_PLACE_SETTING = prove
 (`!(k:A ring) v m p.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p
        ==> algebraically_closed_field k /\ ring_char k = 0 /\
            galois_extension(subfield_generated k {},k) I /\
            valuation_subring k v /\
            maximal_ideal (subring_generated k v) m /\
            (!n. ring_of_int k n IN m <=> &p divides n) /\
            algebraic_extension(subfield_generated k {},k) I /\
            normal_extension(subfield_generated k {},k) I /\
            integral_domain k /\
            ring_of_num k p IN m /\ ~(p = 0) /\ 2 <= p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION];
    ASM_MESON_TAC[GALOIS_IMP_NORMAL_EXTENSION];
    ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    FIRST_X_ASSUM(MP_TAC o SPEC `&p:int`) THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; INT_DIVIDES_REFL];
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ASM_MESON_TAC[PRIME_GE_2]]);;

(* The opening of the proofs below: the facts of the setting, for the        *)
(* variables k, v, m, p of the goal.                                         *)

let LOCAL_PLACE_TAC =
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    LOCAL_PLACE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The inertia group of a valuation subring over any base, in the form of    *)
(* QBAR_INERTIA_GROUP_VALUATION.                                             *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_INERTIA_GROUP = prove
 (`!(h:B->A) b k v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> group_carrier(inertia_group(b,k) h (subring_generated k v) m) =
            {f | f IN group_carrier(galois_group(b,k) h) /\
                 IMAGE f v = v /\
                 !x. x IN v ==> ring_sub k (f x) x IN m}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:B->A`; `b:B ring`; `k:A ring`; `v:A->bool`;
                 `m:A->bool`] VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[DECOMPOSITION_GROUP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:B->A`; `b:B ring`; `k:A ring`;
                 `subring_generated k (v:A->bool)`; `m:A->bool`]
    (CONJUNCT1 INERTIA_GROUP)) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER] THEN ANTS_TAC THENL
   [X_GEN_TAC `f:A->A` THEN REWRITE_TAC[DECOMPOSITION_GROUP] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[SUBSET_REFL];
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The layer groups and the group I1 in explicit form.                       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_GROUP_CARRIER = prove
 (`!(k:A ring) v m p f t.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p
        ==> (t IN group_carrier(local_layer_group k m p f) <=>
             t IN group_carrier(galois_group(subfield_generated k {},k) I) /\
             IMAGE t v = v /\
             (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                  ==> t z = z) /\
             (!z. z IN ring_carrier k /\
                  ring_pow k z (p EXP f - 1) = ring_1 k
                  ==> t z = z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  REWRITE_TAC[local_layer_group] THEN
  MP_TAC(ISPECL
   [`I:A->A`;
    `subfield_generated k
      {z:A | z IN ring_carrier k /\
             (ring_pow k z p = ring_1 k \/
              ring_pow k z (p EXP f - 1) = ring_1 k)}`;
    `k:A ring`; `v:A->bool`; `m:A->bool`]
   VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN SMT_TAC[]);;

let LOCAL_LAYER_GROUP_DECOMPOSITION = prove
 (`!(k:A ring) v m p f t.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p
        ==> (t IN group_carrier(local_layer_group k m p f) <=>
             t IN group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                      (m INTER ring_carrier(ring_of_integers k))) /\
             (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                  ==> t z = z) /\
             (!z. z IN ring_carrier k /\
                  ring_pow k z (p EXP f - 1) = ring_1 k
                  ==> t z = z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `t:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC TAUT);;

let LOCAL_LAYER_INERTIA_CARRIER = prove
 (`!(k:A ring) v m p t.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p
        ==> (t IN group_carrier(local_layer_inertia k v m p) <=>
             t IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (ring_of_integers k)
                      (m INTER ring_carrier(ring_of_integers k))) /\
             !z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                 ==> t z = z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  REWRITE_TAC[local_layer_inertia] THEN
  MP_TAC(ISPECL
   [`I:A->A`;
    `subfield_generated k
      {z:A | z IN ring_carrier k /\ ring_pow k z p = ring_1 k}`;
    `k:A ring`; `v:A->bool`; `m:A->bool`]
   VALUATION_SUBRING_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two forms of the decomposition and inertia groups over Q agree; every *)
(* element of the decomposition group keeps v and m; the inertia group acts  *)
(* trivially modulo m.                                                       *)
(* ------------------------------------------------------------------------- *)

let QBAR_DECOMPOSITION_GROUP_FORMS = prove
 (`!(k:A ring) v m p.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p
        ==> group_carrier
             (decomposition_group(subfield_generated k {},k) I m) =
            group_carrier
             (decomposition_group(subfield_generated k {},k) I
                (m INTER ring_carrier(ring_of_integers k))) /\
            group_carrier
             (inertia_group(subfield_generated k {},k) I
                (subring_generated k v) m) =
            group_carrier
             (inertia_group(subfield_generated k {},k) I
                (ring_of_integers k)
                (m INTER ring_carrier(ring_of_integers k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let QBAR_DECOMPOSITION_GROUP_STABLE = prove
 (`!(k:A ring) v m p t.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        t IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> IMAGE t v = v /\ IMAGE t m = m /\
            (!x. x IN ring_carrier k ==> (t x IN v <=> x IN v)) /\
            (!x. x IN ring_carrier k ==> (t x IN m <=> x IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  SUBGOAL_THEN
   `(!x y:A. t x = t y <=> x = y) /\ IMAGE (t:A->A) v = v /\ IMAGE t m = m`
  MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    QBAR_DECOMPOSITION_GROUP_FORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [th])) THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[PERMUTES_INJECTIVE; GALOIS_GROUP_PERMUTES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[DECOMPOSITION_GROUP] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `t:A->A`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The element lam = z - 1 for z of order p: it lies in m, and p is a unit   *)
(* of v times lam^(p - 1) (from CYCLOTOMIC_FIELD_P_ASSOCIATES_LAMBDA_POW in  *)
(* the field generated by z).                                                *)
(* ------------------------------------------------------------------------- *)

let QBAR_PRIME_UNIT_LAMBDA_POW = prove
 (`!(k:A ring) v m p z.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        z IN ring_carrier k /\ ring_order k z = p
        ==> ring_sub k z (ring_1 k) IN m /\
            ~(ring_sub k z (ring_1 k) = ring_0 k) /\
            ?u. ring_unit (subring_generated k v) u /\
                ring_of_num k p =
                ring_mul k (ring_pow k (ring_sub k z (ring_1 k)) (p - 1)) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_ROOT_OF_UNITY THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k z (ring_1 k):A IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `p:num`;
                   `1`; `z:A`] PRIME_IDEAL_ROOT_OF_UNITY_PRIME_POWER) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; EXP_1; RING_POW_SUBRING_GENERATED;
                 RING_SUB_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
                 CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub k z (ring_1 k):A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] QBAR_CYCLOTOMIC_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k {z:A}`; `z:A`; `p:num`]
    CYCLOTOMIC_FIELD_P_ASSOCIATES_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                  RING_OF_NUM_SUBFIELD_GENERATED;
                  CONJUNCT2 SUBFIELD_GENERATED;
                  RING_OF_INTEGERS_SUBFIELD_GENERATED; IN_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)))))) THEN
  SUBGOAL_THEN `(s:A) IN v /\ (t:A) IN v` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[VALUATION_SUBRING_RING_OF_INTEGERS; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:A) IN ring_carrier k /\ (s:A) IN ring_carrier k /\
    (t:A) IN ring_carrier k /\ ring_1 k:A IN ring_carrier k /\
    ring_of_num k p:A IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; RING_1; RING_OF_NUM]; ALL_TAC] THEN
  ABBREV_TAC `c:A = ring_pow k (ring_neg k (ring_1 k)) (p - 1)` THEN
  ABBREV_TAC `l:A = ring_pow k (ring_sub k z (ring_1 k)) (p - 1)` THEN
  ABBREV_TAC `l':A = ring_pow k (ring_sub k (ring_1 k) z) (p - 1)` THEN
  SUBGOAL_THEN
   `(c:A) IN v /\ c IN ring_carrier k /\ (l:A) IN ring_carrier k /\
    (l':A) IN ring_carrier k /\ ring_mul k c c:A = ring_1 k /\
    ring_mul k c l:A = l'`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c"; "l"; "l'"] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_POW; IN_SUBRING_NEG; IN_SUBRING_1];
      ASM_SIMP_TAC[RING_NEG; RING_1; RING_POW];
      ASM_SIMP_TAC[RING_SUB; RING_1; RING_POW];
      ASM_SIMP_TAC[RING_SUB; RING_1; RING_POW];
      ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_NEG; RING_1] THEN
      SUBGOAL_THEN
       `ring_mul k (ring_neg k (ring_1 k)) (ring_neg k (ring_1 k)):A =
        ring_1 k`
      SUBST1_TAC THENL
       [MATCH_ACCEPT_TAC(RING_RULE
         `ring_mul r (ring_neg r (ring_1 r)) (ring_neg r (ring_1 r)):A =
          ring_1 r`);
        REWRITE_TAC[RING_POW_ONE]];
      ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_NEG; RING_1; RING_SUB] THEN
      EXPAND_TAC "l'" THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `z IN ring_carrier r
        ==> ring_mul r (ring_neg r (ring_1 r)) (ring_sub r z (ring_1 r)):A =
            ring_sub r (ring_1 r) z`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k t s:A = ring_1 k` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k p:A`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_1; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    MATCH_MP_TAC(RING_RULE
     `a IN ring_carrier r /\ l' IN ring_carrier r /\
      s IN ring_carrier r /\ t IN ring_carrier r /\
      ring_mul r l' s = a /\ ring_mul r a t = l'
      ==> ring_mul r a (ring_mul r t s):A = ring_mul r a (ring_1 r)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul k c s:A` THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul k c t:A` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `c IN ring_carrier r /\ s IN ring_carrier r /\ t IN ring_carrier r /\
      ring_mul r c c = ring_1 r /\ ring_mul r t s = ring_1 r
      ==> ring_mul r (ring_mul r c s) (ring_mul r c t):A = ring_1 r`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(RING_RULE
     `a IN ring_carrier r /\
      c IN ring_carrier r /\ s IN ring_carrier r /\ l IN ring_carrier r /\
      l' IN ring_carrier r /\ ring_mul r l' s = a /\ ring_mul r c l = l'
      ==> a:A = ring_mul r l (ring_mul r c s)`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* (1 + x)^p = 1 + p x + p x^2 w + x^p in a commutative ring, p prime (the   *)
(* binomial theorem; p divides the middle coefficients).                     *)
(* ------------------------------------------------------------------------- *)

let RING_POW_ONE_ADD_PRIME = prove
 (`!(r:A ring) p x.
      prime p /\ x IN ring_carrier r
      ==> ?w. w IN ring_carrier r /\
              ring_pow r (ring_add r (ring_1 r) x) p =
              ring_add r
               (ring_add r (ring_add r (ring_1 r)
                                       (ring_mul r (ring_of_num r p) x))
                           (ring_mul r (ring_mul r (ring_of_num r p)
                                                   (ring_pow r x 2)) w))
               (ring_pow r x p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ABBREV_TAC `d:A = ring_mul r (ring_of_num r p) (ring_pow r x 2)` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r (2..p-1)
      (\i. ring_mul r (ring_of_num r (binom(p,i)))
            (ring_mul r (ring_pow r x i) (ring_pow r (ring_1 r) (p - i)))):A
    IN ideal_generated r {d}`
  MP_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
    MP_TAC(SPECL [`i:num`; `p:num`] DIVIDES_PRIME_BINOM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST1_TAC) THEN
    SUBGOAL_THEN `i = 2 + (i - 2)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_OF_NUM_MUL; RING_POW_ONE; RING_MUL_RID;
                 RING_MUL; RING_POW] THEN
    REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW] THEN
    EXISTS_TAC `ring_mul r (ring_of_num r c) (ring_pow r x (i - 2)):A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW] THEN EXPAND_TAC "d" THEN
    MATCH_MP_TAC(RING_RULE
     `a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
      e IN ring_carrier r
      ==> ring_mul r (ring_mul r a c) (ring_mul r b e):A =
          ring_mul r (ring_mul r a b) (ring_mul r c e)`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_add r (ring_1 r) x:A = ring_add r x (ring_1 r)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_ADD_SYM; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_BINOMIAL_THEOREM; RING_1] THEN
  ABBREV_TAC
   `tk = \i. ring_mul r (ring_of_num r (binom(p,i)))
              (ring_mul r (ring_pow r x i)
                          (ring_pow r (ring_1 r) (p - i))):A` THEN
  SUBGOAL_THEN `!i. (tk:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "tk" THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_LEFT; LE_0] THEN
  REWRITE_TAC[ARITH_RULE `0 + 1 = 1`] THEN
  SUBGOAL_THEN `1 <= p /\ 0 < p` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[ARITH_RULE `1 + 1 = 2`] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_RIGHT] THEN
  SUBGOAL_THEN
   `(tk:num->A) 0 = ring_1 r /\ tk 1 = ring_mul r (ring_of_num r p) x /\
    tk p = ring_pow r x p`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "tk" THEN
    REWRITE_TAC[CONJUNCT1 binom; BINOM_1; BINOM_REFL; SUB_0; SUB_REFL;
                CONJUNCT1 ring_pow; RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[RING_POW_ONE; RING_POW_1; RING_MUL_LID; RING_MUL_RID;
                 RING_1; RING_MUL; RING_OF_NUM; RING_POW];
    MATCH_MP_TAC(RING_RULE
     `a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
      ==> ring_add r (ring_1 r) (ring_add r a (ring_add r b c)):A =
          ring_add r (ring_add r (ring_add r (ring_1 r) a) b) c`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The residue of p / lam^(p - 1) is -1: from z^p = (1 + lam)^p = 1.         *)
(* ------------------------------------------------------------------------- *)

let QBAR_PRIME_LAMBDA_POW_RESIDUE = prove
 (`!(k:A ring) v m p z.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        z IN ring_carrier k /\ ring_order k z = p
        ==> ring_div k (ring_of_num k p)
                       (ring_pow k (ring_sub k z (ring_1 k)) (p - 1)) IN v /\
            ring_add k
              (ring_div k (ring_of_num k p)
                          (ring_pow k (ring_sub k z (ring_1 k)) (p - 1)))
              (ring_1 k) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `z:A`]
    QBAR_PRIME_UNIT_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o SYM))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `p:num`;
                 `ring_sub k z (ring_1 k):A`] RING_POW_ONE_ADD_PRIME) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                  RING_OF_NUM_SUBRING_GENERATED] THEN
  ABBREV_TAC `l:A = ring_sub k z (ring_1 k)` THEN
  ABBREV_TAC `ll:A = ring_pow k l (p - 1)` THEN
  SUBGOAL_THEN
   `(l:A) IN v /\ (u:A) IN v /\ ~(u IN m) /\ (ll:A) IN v /\
    ~(ll:A = ring_0 k) /\ ring_add k (ring_1 k) l:A = z /\
    ring_pow k l p:A = ring_mul k l ll`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `a /\ b /\ (a ==> d /\ e /\ j /\ h) /\ (b ==> c)
      ==> a /\ b /\ c /\ d /\ e /\ j /\ h`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
        check (fun th -> is_comb(concl th) &&
               rator(rator(concl th)) = `ring_unit:A ring->A->bool`)) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `(l:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      EXPAND_TAC "ll" THEN ASM_SIMP_TAC[FIELD_POW_EQ_0] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[IN_SUBRING_POW];
        EXPAND_TAC "l" THEN MATCH_MP_TAC(RING_RULE
         `z IN ring_carrier r
          ==> ring_add r (ring_1 r) (ring_sub r z (ring_1 r)):A = z`) THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN `p = SUC(p - 1)`
         (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
        THENL [UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
               REWRITE_TAC[ring_pow]]];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o SYM))) THEN
  ABBREV_TAC `pe:A = ring_of_num k p` THEN
  SUBGOAL_THEN
   `(l:A) IN ring_carrier k /\ (u:A) IN ring_carrier k /\
    (ll:A) IN ring_carrier k /\ (w:A) IN ring_carrier k /\
    (pe:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pe" THEN REWRITE_TAC[RING_OF_NUM] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_div k pe ll:A = u` SUBST1_TAC THENL
   [SUBGOAL_THEN `pe:A = ring_mul k ll u`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    MATCH_MP_TAC(RING_RULE
     `a IN ring_carrier r /\ u IN ring_carrier r /\ i IN ring_carrier r /\
      ring_mul r a i = ring_1 r
      ==> ring_mul r (ring_mul r a u) i:A = u`) THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_add k u (ring_1 k):A = ring_neg k (ring_mul k u (ring_mul k l w))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_mul k ll l:A`] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; RING_ADD; RING_NEG;
                 RING_1] THEN
    MATCH_MP_TAC(RING_RULE
     `ll IN ring_carrier r /\ l IN ring_carrier r /\ u IN ring_carrier r /\
      w IN ring_carrier r /\ pe IN ring_carrier r /\
      ring_mul r ll u = pe /\
      ring_add r
       (ring_add r (ring_add r (ring_1 r) (ring_mul r pe l))
                   (ring_mul r (ring_mul r pe (ring_pow r l 2)) w))
       (ring_mul r l ll) = ring_1 r
      ==> ring_mul r (ring_mul r ll l) (ring_add r u (ring_1 r)):A =
          ring_mul r (ring_mul r ll l)
                     (ring_neg r (ring_mul r u (ring_mul r l w)))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k l w:A IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `l:A`;
                   `w:A`] IN_RING_IDEAL_RMUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k u (ring_mul k l w):A IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `u:A`;
                   `ring_mul k l w:A`] IN_RING_IDEAL_LMUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                 `ring_mul k u (ring_mul k l w):A`] IN_RING_IDEAL_NEG) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]);;

(* The same for any residue map: a ring homomorphism s of the valuation      *)
(* ring into a ring fb that vanishes on m.                                   *)

let QBAR_PRIME_LAMBDA_POW_RESIDUE_MAP = prove
 (`!(k:A ring) v m p z (fb:C ring) (s:A->C).
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        z IN ring_carrier k /\ ring_order k z = p /\
        ring_homomorphism (subring_generated k v,fb) s /\
        (!x. x IN m ==> s x = ring_0 fb)
        ==> s (ring_div k (ring_of_num k p)
                          (ring_pow k (ring_sub k z (ring_1 k)) (p - 1))) =
            ring_neg fb (ring_1 fb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `z:A`]
    QBAR_PRIME_LAMBDA_POW_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u:A = ring_div k (ring_of_num k p)
                     (ring_pow k (ring_sub k z (ring_1 k)) (p - 1))` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `ring_1 k:A`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_add (k:A ring)`)) (concl th))) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `a IN ring_carrier r
    ==> ring_0 r = ring_add r a (ring_1 r) ==> a:C = ring_neg r (ring_1 r)`)
  THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The solutions of w^q = w in k, q = p^n: 0 and the roots of 1 of order     *)
(* dividing q - 1. They lie in v, are distinct modulo m, and their classes   *)
(* are the solutions of X^q = X in the residue field, a subfield with q      *)
(* elements.                                                                 *)
(* ------------------------------------------------------------------------- *)

let LOCAL_PLACE_PRIME_POWER = prove
 (`!p n. 2 <= p /\ 1 <= n
         ==> 2 <= p EXP n /\ ~(p EXP n - 1 = 0) /\
             ~(p divides (p EXP n - 1)) /\
             SUC(p EXP n - 1) = p EXP n /\ p divides p EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p EXP 1 <= p EXP n` MP_TAC THENL
   [ASM_CASES_TAC `p = 0` THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[LE_EXP]];
    REWRITE_TAC[EXP_1]] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `p divides p EXP n` ASSUME_TAC THENL
   [SUBGOAL_THEN `p EXP n = p * p EXP (n - 1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `p divides 1` MP_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!a b. p divides a /\ p divides b /\ b = a + 1 ==> p divides 1`) THEN
      MAP_EVERY EXISTS_TAC [`p EXP n - 1`; `p EXP n`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[DIVIDES_ONE] THEN ASM_ARITH_TAC];
    ASM_ARITH_TAC]);;

let QBAR_TEICHMULLER_LAYER = prove
 (`!(k:A ring) v m p n.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= n
        ==> {w | w IN ring_carrier k /\ ring_pow k w (p EXP n) = w}
            HAS_SIZE p EXP n /\
            {w | w IN ring_carrier k /\ ring_pow k w (p EXP n) = w}
            SUBSET v /\
            (!w w'. w IN ring_carrier k /\ ring_pow k w (p EXP n) = w /\
                    w' IN ring_carrier k /\ ring_pow k w' (p EXP n) = w' /\
                    ring_sub k w w' IN m
                    ==> w = w') /\
            {x | x IN ring_carrier
                       (quotient_ring (subring_generated k v) m) /\
                 ring_pow (quotient_ring (subring_generated k v) m) x
                          (p EXP n) = x}
            subfield_of quotient_ring (subring_generated k v) m /\
            {x | x IN ring_carrier
                       (quotient_ring (subring_generated k v) m) /\
                 ring_pow (quotient_ring (subring_generated k v) m) x
                          (p EXP n) = x} HAS_SIZE p EXP n /\
            IMAGE (ring_coset (subring_generated k v) m)
                  {w | w IN ring_carrier k /\ ring_pow k w (p EXP n) = w} =
            {x | x IN ring_carrier
                       (quotient_ring (subring_generated k v) m) /\
                 ring_pow (quotient_ring (subring_generated k v) m) x
                          (p EXP n) = x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(SPECL [`p:num`; `n:num`] LOCAL_PLACE_PRIME_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `q = p EXP n` THEN
  (* the roots of 1 of order dividing q - 1 *)
  MP_TAC(ISPECL [`k:A ring`; `q - 1`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!w:A. w IN ring_carrier k /\ ring_pow k w q = w <=>
          w IN ring_0 k INSERT
               {w | w IN ring_carrier k /\ ring_pow k w (q - 1) = ring_1 k}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN X_GEN_TAC `w:A` THEN
    ASM_CASES_TAC `(w:A) IN ring_carrier k` THENL
     [ALL_TAC; ASM_SMT_TAC[RING_0]] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `q = SUC(q - 1)` (fun th -> GEN_REWRITE_TAC
      (LAND_CONV o LAND_CONV o RAND_CONV) [th])
    THENL [UNDISCH_TAC `2 <= q` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ring_pow] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A`; `ring_sub k (ring_pow k w (q - 1))
      (ring_1 k):A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1; RING_SUB_EQ_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE
     `w IN ring_carrier r /\ y IN ring_carrier r
      ==> (ring_mul r w y = w <=>
           ring_mul r w (ring_sub r y (ring_1 r)) = ring_0 r:A)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A. w IN ring_carrier k /\ ring_pow k w (q - 1) = ring_1 k
          ==> w IN v /\ ~(w IN m) /\ ~(w = ring_0 k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC VALUATION_SUBRING_ROOT_OF_UNITY THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `q - 1`] THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[]] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_pow k w (q - 1):A IN m` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `q - 1 = SUC(q - 2)` SUBST1_TAC THENL
     [UNDISCH_TAC `2 <= q` THEN ARITH_TAC; REWRITE_TAC[ring_pow]] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `w:A`;
                   `ring_pow k w (q - 2):A`] IN_RING_IDEAL_RMUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  ABBREV_TAC
   `w1 = {w:A | w IN ring_carrier k /\ ring_pow k w (q - 1) = ring_1 k}` THEN
  SUBGOAL_THEN
   `!w:A. w IN w1 ==> w IN ring_carrier k /\ w IN v /\ ~(w IN m) /\
                      ring_pow k w (q - 1) = ring_1 k`
  ASSUME_TAC THENL
   [EXPAND_TAC "w1" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_0 k:A IN w1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_0 k:A INSERT w1) HAS_SIZE q` ASSUME_TAC THENL
   [SUBGOAL_THEN `q = SUC(q - 1)`
     (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
    THENL [UNDISCH_TAC `2 <= q` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[HAS_SIZE_CLAUSES] THEN
    MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `w1:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_0 k:A INSERT w1) SUBSET v` ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; SUBSET] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w w':A. w IN ring_0 k INSERT w1 /\ w' IN ring_0 k INSERT w1 /\
             ring_sub k w w' IN m
             ==> w = w'`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(!w:A. w IN ring_carrier k /\ ring_sub k (ring_0 k) w IN m
             ==> w IN m) /\
      (!w:A. w IN ring_carrier k /\ ring_sub k w (ring_0 k) IN m
             ==> w IN m) /\
      (!w w':A. w IN w1 /\ w' IN w1 /\ ring_sub k w w' IN m ==> w = w')`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `w:A` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                       `ring_neg k w:A`] IN_RING_IDEAL_NEG) THEN
        UNDISCH_TAC `ring_sub k (ring_0 k) w:A IN m` THEN
        ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED; RING_NEG_NEG;
                     RING_SUB_LZERO] THEN
        MESON_TAC[];
        X_GEN_TAC `w:A` THEN STRIP_TAC THEN
        UNDISCH_TAC `ring_sub k w (ring_0 k):A IN m` THEN
        ASM_SIMP_TAC[RING_SUB_RZERO];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC QBAR_ROOTS_OF_UNITY_EQ_MOD THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `q - 1`] THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
      REWRITE_TAC[IN_INSERT] THEN ASM_SMT_TAC[RING_0]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SET_RULE `{x:A | x IN s} = s`] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_MAP_OPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebraically_closed_field
     (quotient_ring (subring_generated k (v:A->bool)) m) /\
    ring_char(quotient_ring (subring_generated k (v:A->bool)) m) = p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED;
      MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_CHAR] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `kv = quotient_ring (subring_generated k (v:A->bool)) m` THEN
  ABBREV_TAC `red = ring_coset (subring_generated k (v:A->bool)) m` THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(subfield_generated (kv:(A->bool)ring) {})) /\
    CARD(ring_carrier(subfield_generated (kv:(A->bool)ring) {})) = p`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM HAS_SIZE] THEN
    MP_TAC(ISPEC `kv:(A->bool)ring` PRIME_SUBFIELD_EQ_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPEC `kv:(A->bool)ring` HAS_SIZE_PRIME_SUBRING) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:(A->bool)->(A->bool)`; `subfield_generated (kv:(A->bool)ring) {}`;
    `kv:(A->bool)ring`; `n:num`] FINITE_FIELD_ALGEBRAIC_CLOSURE_LAYER) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; LE_1] THEN
  STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN
  SUBGOAL_THEN
   `FINITE {x:A->bool | x IN ring_carrier kv /\ ring_pow kv x q = x} /\
    CARD {x:A->bool | x IN ring_carrier kv /\ ring_pow kv x q = x} = q`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM HAS_SIZE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `w:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:A) IN v /\ ring_pow k w q = w` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    MP_TAC(ISPECL [`red:A->A->bool`; `ring_0 k:A INSERT w1`]
      CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[HAS_SIZE]] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[SUBSET];
      DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[HAS_SIZE]]]);;

(* ------------------------------------------------------------------------- *)
(* The operations of the layer groups; conjugation by an element of the      *)
(* decomposition group; G_(n f) and I1 are normal in G_f.                    *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_GROUP = prove
 (`(!(k:A ring) m p f. group_id(local_layer_group k m p f) = I) /\
   (!(k:A ring) m p f. group_inv(local_layer_group k m p f) = inverse) /\
   (!(k:A ring) m p f. group_mul(local_layer_group k m p f) = (o)) /\
   (!(k:A ring) v m p. group_id(local_layer_inertia k v m p) = I) /\
   (!(k:A ring) v m p. group_inv(local_layer_inertia k v m p) = inverse) /\
   (!(k:A ring) v m p. group_mul(local_layer_inertia k v m p) = (o))`,
  REWRITE_TAC[local_layer_group; local_layer_inertia; DECOMPOSITION_GROUP;
              INERTIA_GROUP]);;

let GALOIS_GROUP_ROOT_OF_UNITY = prove
 (`!(h:B->A) b k t z n.
        t IN group_carrier(galois_group(b,k) h) /\
        z IN ring_carrier k /\ ring_pow k z n = ring_1 k
        ==> t z IN ring_carrier k /\ ring_pow k (t z) n = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `t:A->A`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z:A`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_1]);;

let LOCAL_PLACE_CONJUGATE = prove
 (`!(k:A ring) v m u s.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        u IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        IMAGE u v = v /\
        s IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        IMAGE s v = v
        ==> u o s o inverse u IN
            group_carrier(galois_group(subfield_generated k {},k) I) /\
            IMAGE (u o s o inverse u) v = v /\
            (!n. (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
                      ==> s z = z)
                 ==> (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
                          ==> (u o s o inverse u) z = z)) /\
            ((!x. x IN v ==> ring_sub k (s x) x IN m)
             ==> (!x. x IN v ==> ring_sub k ((u o s o inverse u) x) x IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `inverse u IN group_carrier(galois_group(subfield_generated k {},k) I) /\
    IMAGE (inverse(u:A->A)) v = v /\
    (!x:A. u(inverse u x) = x) /\
    (!x. x IN v ==> inverse(u:A->A) x IN v) /\
    (!x. x IN v ==> (u:A->A) x IN v) /\
    (!x. x IN v ==> (s:A->A) x IN v) /\
    (!x. x IN m ==> (u:A->A) x IN m) /\
    ring_homomorphism(k,k) (u:A->A)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(a /\ b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_INVERSE; GALOIS_GROUP_IMAGE_INVERSE];
      STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES];
      ASM SET_TAC[];
      ASM SET_TAC[];
      ASM SET_TAC[];
      MATCH_MP_TAC QBAR_STABILIZER_MAXIMAL_IDEAL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`] THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_COMPOSE];
    ASM_REWRITE_TAC[IMAGE_o];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                   `inverse(u:A->A)`; `z:A`; `n:num`]
      GALOIS_GROUP_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `ring_sub k ((u:A->A) (s (inverse u x))) x =
      u(ring_sub k (s(inverse u x)) (inverse u x))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `u:A->A`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`(s:A->A) (inverse u (x:A))`; `inverse (u:A->A) x`]) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[SUBSET]; DISCH_THEN SUBST1_TAC THEN REFL_TAC];
      ASM_MESON_TAC[]]]);;

let LOCAL_LAYER_ROOTS_MONO = prove
 (`!(k:A ring) p f n z.
        z IN ring_carrier k /\ ring_pow k z (p EXP f - 1) = ring_1 k
        ==> ring_pow k z (p EXP (n * f) - 1) = ring_1 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `p EXP f`] DIVIDES_EXP_MINUS1) THEN
  REWRITE_TAC[EXP_EXP; divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN
  SUBGOAL_THEN `n * f = f * n` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE]);;

let LOCAL_LAYER_GROUP_NORMAL = prove
 (`!(k:A ring) v m p f n.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ 1 <= n
        ==> group_carrier(local_layer_group k m p (n * f))
            normal_subgroup_of local_layer_group k m p f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  SUBGOAL_THEN
   `!f t. t IN group_carrier(local_layer_group k m p f) <=>
          t IN group_carrier(galois_group(subfield_generated k {},k) I) /\
          IMAGE t v = v /\
          (!z:A. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                 ==> t z = z) /\
          (!z. z IN ring_carrier k /\
               ring_pow k z (p EXP f - 1) = ring_1 k
               ==> t z = z)`
  (LABEL_TAC "car") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC LOCAL_LAYER_GROUP_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; LOCAL_LAYER_GROUP] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[LOCAL_LAYER_ROOTS_MONO];
      ASM_REWRITE_TAC[GALOIS_GROUP_I; IMAGE_I; I_THM];
      MP_TAC(ISPEC `local_layer_group (k:A ring) m p (n * f)` GROUP_INV) THEN
      REWRITE_TAC[LOCAL_LAYER_GROUP];
      MP_TAC(ISPEC `local_layer_group (k:A ring) m p (n * f)` GROUP_MUL) THEN
      REWRITE_TAC[LOCAL_LAYER_GROUP]];
    X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation;
                LOCAL_LAYER_GROUP] THEN
    X_GEN_TAC `x:A->A` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `(x:A->A) IN group_carrier(local_layer_group k m p (n * f))` THEN
    UNDISCH_TAC `(a:A->A) IN group_carrier(local_layer_group k m p f)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A->A`; `x:A->A`]
      LOCAL_PLACE_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN
    ASM_REWRITE_TAC[]]);;

let LOCAL_LAYER_INERTIA_EXPLICIT = prove
 (`!(k:A ring) v m p t.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p
        ==> (t IN group_carrier(local_layer_inertia k v m p) <=>
             t IN group_carrier(galois_group(subfield_generated k {},k) I) /\
             IMAGE t v = v /\
             (!x. x IN v ==> ring_sub k (t x) x IN m) /\
             (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                  ==> t z = z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `t:A->A`]
    LOCAL_LAYER_INERTIA_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC TAUT);;

let LOCAL_LAYER_INERTIA_NORMAL = prove
 (`!(k:A ring) v m p f.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f
        ==> group_carrier(local_layer_inertia k v m p)
            normal_subgroup_of local_layer_group k m p f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:num`] LOCAL_PLACE_PRIME_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!t. t IN group_carrier(local_layer_group k m p f) <=>
         t IN group_carrier(galois_group(subfield_generated k {},k) I) /\
         IMAGE t v = v /\
         (!z:A. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                ==> t z = z) /\
         (!z. z IN ring_carrier k /\
              ring_pow k z (p EXP f - 1) = ring_1 k
              ==> t z = z)) /\
    (!t. t IN group_carrier(local_layer_inertia k v m p) <=>
         t IN group_carrier(galois_group(subfield_generated k {},k) I) /\
         IMAGE t v = v /\
         (!x:A. x IN v ==> ring_sub k (t x) x IN m) /\
         (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
              ==> t z = z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THENL
     [MATCH_MP_TAC LOCAL_LAYER_GROUP_CARRIER;
      MATCH_MP_TAC LOCAL_LAYER_INERTIA_EXPLICIT] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; LOCAL_LAYER_GROUP] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                     `p EXP f - 1`; `t:A->A`] QBAR_CYCLOTOMIC_INERTIA) THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                     `t:A->A`] LOCAL_LAYER_INERTIA_CARRIER) THEN
      POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      MP_TAC(ISPEC `local_layer_inertia (k:A ring) v m p` GROUP_ID) THEN
      REWRITE_TAC[LOCAL_LAYER_GROUP];
      MP_TAC(ISPEC `local_layer_inertia (k:A ring) v m p` GROUP_INV) THEN
      REWRITE_TAC[LOCAL_LAYER_GROUP];
      MP_TAC(ISPEC `local_layer_inertia (k:A ring) v m p` GROUP_MUL) THEN
      REWRITE_TAC[LOCAL_LAYER_GROUP]];
    X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation;
                LOCAL_LAYER_GROUP] THEN
    X_GEN_TAC `x:A->A` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `(x:A->A) IN group_carrier(local_layer_inertia k v m p)` THEN
    UNDISCH_TAC `(a:A->A) IN group_carrier(local_layer_group k m p f)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A->A`; `x:A->A`]
      LOCAL_PLACE_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius elements. A map u of v into itself with u(x) == x^a modulo m    *)
(* has u^i(x) == x^(a^i); an element of the decomposition group with         *)
(* u(x) == x^q on v, q = p^n, fixes the solutions of w^q = w.                *)
(* ------------------------------------------------------------------------- *)

let LOCAL_PLACE_FROBENIUS_POW = prove
 (`!(k:A ring) v m (G:(A->A)group) u a.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        group_id G = I /\ group_mul G = (o) /\
        (!x. x IN v ==> u x IN v) /\
        (!x. x IN v ==> ring_sub k (u x) (ring_pow k x a) IN m)
        ==> !i x. x IN v
                  ==> group_pow G u i x IN v /\
                      ring_sub k (group_pow G u i x)
                                 (ring_pow k x (a EXP i)) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_MAP_OPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `kv = quotient_ring (subring_generated k (v:A->bool)) m` THEN
  ABBREV_TAC `red = ring_coset (subring_generated k (v:A->bool)) m` THEN
  SUBGOAL_THEN
   `!x:A. x IN v ==> (red:A->A->bool)(u x) = ring_pow kv (red x) a`
  ASSUME_TAC THENL [ASM_MESON_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  INDUCT_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[group_pow; I_THM; o_THM; EXP] THENL
   [SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ASM_SIMP_TAC[RING_POW_1; RING_SUB_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `group_pow:(A->A)group->(A->A)->num->A->A`))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `y:A = group_pow (G:(A->A)group) u i x` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(red:A->A->bool) y = ring_pow kv (red(x:A)) (a EXP i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(red:A->A->bool) (u(y:A)) = red(ring_pow k x (a * a EXP i))`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN REWRITE_TAC[MULT_SYM];
    ASM_MESON_TAC[IN_SUBRING_POW]]);;

let LOCAL_PLACE_FROBENIUS_ROOTS = prove
 (`!(k:A ring) v m p n u.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= n /\
        u IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        (!x. x IN v ==> ring_sub k (u x) (ring_pow k x (p EXP n)) IN m)
        ==> !w. w IN ring_carrier k /\ ring_pow k w (p EXP n) = w
                ==> u w = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n:num`]
    QBAR_TEICHMULLER_LAYER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 MP_TAC
   (MP_TAC o CONJUNCT1))) THEN
  DISCH_THEN(MP_TAC o SPECL [`(u:A->A) w`; `w:A`]) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER];
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `u:A->A`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`w:A`; `p EXP n`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `w:A` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `u:A->A`)) (concl th))) THEN
    ASM_SIMP_TAC[]]);;

let LOCAL_LAYER_ROOT_POW = prove
 (`!(k:A ring) q w.
        w IN ring_carrier k /\ 1 <= q /\ ring_pow k w (q - 1) = ring_1 k
        ==> ring_pow k w q = w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q = SUC(q - 1)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[ring_pow; RING_MUL_RID]]);;

let LOCAL_LAYER_FROBENIUS_EXISTS = prove
 (`!(k:A ring) v m p f.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f
        ==> ?ph. ph IN group_carrier(local_layer_group k m p f) /\
                 !x. x IN v
                     ==> ring_sub k (ph x) (ring_pow k x (p EXP f)) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:num`] LOCAL_PLACE_PRIME_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `D = decomposition_group(subfield_generated (k:A ring) {},k) I
          (m INTER ring_carrier(ring_of_integers k))` THEN
  SUBGOAL_THEN
   `(!t:A->A. t IN group_carrier D <=>
              t IN group_carrier
                    (galois_group(subfield_generated k {},k) I) /\
              IMAGE t v = v) /\
    group_id D = (I:A->A) /\ group_mul D = ((o):(A->A)->(A->A)->A->A)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXPAND_TAC "D" THEN
    REWRITE_TAC[DECOMPOSITION_GROUP];
    ALL_TAC] THEN
  (* a Frobenius element for p, and its f-th power *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[is_frobenius_at] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(f0:A->A) IN group_carrier D` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `f0:A->A`) THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `fq:A->A = group_pow D f0 f` THEN
  SUBGOAL_THEN
   `(fq:A->A) IN group_carrier D /\
    (!x. x IN v
         ==> fq x IN v /\
             ring_sub k (fq x) (ring_pow k x (p EXP f)) IN m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "fq" THEN MATCH_MP_TAC GROUP_POW THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `D:(A->A)group`;
                   `f0:A->A`; `p:num`] LOCAL_PLACE_FROBENIUS_POW) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `(f0:A->A) IN group_carrier D` THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[];
      DISCH_THEN(MP_TAC o SPEC `f:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* an element of the inertia group that moves the p-th roots of 1 back *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `z:A`]
    QBAR_CYCLOTOMIC_CHARACTER_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  ABBREV_TAC `U = unit_group(integer_mod_ring p)` THEN
  ABBREV_TAC `chi = cyclotomic_character (k:A ring) p` THEN
  SUBGOAL_THEN `(chi:(A->A)->int) fq IN group_carrier U` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `group_inv U ((chi:(A->A)->int) fq)`) THEN
  ASM_SIMP_TAC[GROUP_INV; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `gi:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `gi:A->A`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(fq:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I) /\
    IMAGE (fq:A->A) v = v`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(fq:A->A) IN group_carrier D` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(gi:A->A) o (fq:A->A) IN group_carrier D` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi:(A->A)->int) ((gi:A->A) o (fq:A->A)) = group_id U`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`gi:A->A`; `fq:A->A`] o last o CONJUNCTS o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `group_inv U ((chi:(A->A)->int) fq) = chi (gi:A->A)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_MUL_LINV THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k /\ ring_pow k x p = ring_1 k
          ==> ((gi:A->A) o (fq:A->A)) x = x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `z:A`; `(gi:A->A) o (fq:A->A)`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `(gi:A->A) o (fq:A->A) IN group_carrier D` THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    SUBGOAL_THEN `num_of_int(group_id (U:int group)) = 1` SUBST1_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING] THEN
      SUBGOAL_THEN `(&1:int) rem &p = &1` SUBST1_TAC THENL
       [REWRITE_TAC[INT_REM_EQ_SELF; INT_ABS_NUM; INT_OF_NUM_LT;
                    INT_OF_NUM_LE; INT_OF_NUM_EQ] THEN
        UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
        REWRITE_TAC[NUM_OF_INT_OF_NUM]];
      MESON_TAC[RING_POW_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN v
          ==> ring_sub k (((gi:A->A) o (fq:A->A)) x)
                         (ring_pow k x (p EXP f)) IN m`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `(fq:A->A) x IN v /\ (gi:A->A)(fq x) IN v /\
      ring_pow k x (p EXP f):A IN v /\
      ring_sub k ((gi:A->A)(fq x)) (fq x):A IN m /\
      ring_sub k ((fq:A->A) x) (ring_pow k x (p EXP f)) IN m`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `IMAGE (gi:A->A) v = v` THEN
        SUBGOAL_THEN `(fq:A->A) x IN v` MP_TAC THENL
         [ASM_SIMP_TAC[]; SET_TAC[]];
        ASM_SMT_TAC[IN_SUBRING_POW]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_RESIDUE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`(gi:A->A)(fq(x:A))`; `ring_pow k (x:A) (p EXP f)`] th)
      THEN MP_TAC(SPECL [`(gi:A->A)(fq(x:A))`; `(fq:A->A) x`] th) THEN
      MP_TAC(SPECL [`(fq:A->A) x`; `ring_pow k (x:A) (p EXP f)`] th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(gi:A->A) o (fq:A->A)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `(gi:A->A) o (fq:A->A)`] LOCAL_LAYER_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `(gi:A->A) o (fq:A->A) IN group_carrier D` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `(gi:A->A) o (fq:A->A)`] LOCAL_PLACE_FROBENIUS_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LOCAL_LAYER_ROOT_POW THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `2 <= p EXP f` THEN ARITH_TAC);;

let LOCAL_LAYER_FROBENIUS_POW_GEN = prove
 (`!(k:A ring) v m p f ph i x.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        ph IN group_carrier(local_layer_group k m p f) /\
        (!x. x IN v ==> ring_sub k (ph x) (ring_pow k x (p EXP f)) IN m) /\
        x IN v
        ==> group_pow (local_layer_group k m p f) ph i x IN v /\
            ring_sub k (group_pow (local_layer_group k m p f) ph i x)
                       (ring_pow k x (p EXP (i * f))) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `local_layer_group (k:A ring) m p f`; `ph:A->A`; `p EXP f`]
    LOCAL_PLACE_FROBENIUS_POW) THEN
  ASM_REWRITE_TAC[LOCAL_LAYER_GROUP] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                   `ph:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `x:A`]) THEN
    ASM_REWRITE_TAC[EXP_EXP] THEN
    SUBGOAL_THEN `f * i = i * f` SUBST1_TAC THENL [ARITH_TAC; SIMP_TAC[]]]);;

let LOCAL_LAYER_FROBENIUS_POW = prove
 (`!(k:A ring) v m p f ph i x.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\
        ph IN group_carrier(local_layer_group k m p f) /\
        (!x. x IN v ==> ring_sub k (ph x) (ring_pow k x (p EXP f)) IN m) /\
        x IN v
        ==> ring_sub k (group_pow (local_layer_group k m p f) ph i x)
                       (ring_pow k x (p EXP (i * f))) IN m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `ph:A->A`; `i:num`; `x:A`] LOCAL_LAYER_FROBENIUS_POW_GEN) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let LOCAL_LAYER_FROBENIUS_POW_IN = prove
 (`!(k:A ring) v m p f n ph.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ 1 <= n /\
        ph IN group_carrier(local_layer_group k m p f) /\
        (!x. x IN v ==> ring_sub k (ph x) (ring_pow k x (p EXP f)) IN m)
        ==> group_pow (local_layer_group k m p f) ph n IN
            group_carrier(local_layer_group k m p (n * f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  SUBGOAL_THEN `1 <= n * f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_1; MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n * f`] LOCAL_PLACE_PRIME_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `pn:A->A = group_pow (local_layer_group k m p f) ph n` THEN
  SUBGOAL_THEN `(pn:A->A) IN group_carrier(local_layer_group k m p f)`
  MP_TAC THENL [ASM_SMT_TAC[GROUP_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n * f`;
                 `pn:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `pn:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n * f`;
                 `pn:A->A`] LOCAL_PLACE_FROBENIUS_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "pn" THEN
    MATCH_MP_TAC LOCAL_LAYER_FROBENIUS_POW THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOCAL_LAYER_ROOT_POW THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `2 <= p EXP (n * f)` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The solutions of w^q = w under automorphisms and powers; the elements of  *)
(* G_f fix those for q = p^f; a Frobenius element acts on those for q^n by   *)
(* the q-th power.                                                           *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_DOMAIN_POW_EQ_SELF = prove
 (`!(r:A ring) w q.
        integral_domain r /\ w IN ring_carrier r /\ 1 <= q
        ==> (ring_pow r w q = w <=>
             w = ring_0 r \/ ring_pow r w (q - 1) = ring_1 r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q = SUC(q - 1)` (fun th -> GEN_REWRITE_TAC
    (LAND_CONV o LAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ring_pow] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:A`; `ring_sub r (ring_pow r w (q - 1))
    (ring_1 r):A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1; RING_SUB_EQ_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(RING_RULE
   `w IN ring_carrier r /\ y IN ring_carrier r
    ==> (ring_mul r w y = w <=>
         ring_mul r w (ring_sub r y (ring_1 r)) = ring_0 r:A)`) THEN
  ASM_SIMP_TAC[RING_POW]);;

let GALOIS_GROUP_POW_EQ_SELF = prove
 (`!(h:B->A) b k t w q.
        t IN group_carrier(galois_group(b,k) h) /\
        w IN ring_carrier k /\ ring_pow k w q = w
        ==> t w IN ring_carrier k /\ ring_pow k (t w) q = t w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `t:A->A`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`w:A`; `q:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let RING_POW_POW_EQ_SELF = prove
 (`!(r:A ring) w q a.
        w IN ring_carrier r /\ ring_pow r w q = w
        ==> ring_pow r (ring_pow r w a) q = ring_pow r w a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_POW] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM RING_POW_POW]);;

let LOCAL_LAYER_GROUP_FIXES = prove
 (`!(k:A ring) v m p f t w.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ t IN group_carrier(local_layer_group k m p f) /\
        w IN ring_carrier k /\ ring_pow k w (p EXP f) = w
        ==> t w = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:num`] LOCAL_PLACE_PRIME_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `t:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `p EXP f`]
    INTEGRAL_DOMAIN_POW_EQ_SELF) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `2 <= p EXP f` THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; RING_HOMOMORPHISM_0];
    ASM_SMT_TAC[]]);;

let LOCAL_LAYER_FROBENIUS_TEICHMULLER = prove
 (`!(k:A ring) v m p f n ph i w.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ 1 <= n /\
        ph IN group_carrier(local_layer_group k m p f) /\
        (!x. x IN v ==> ring_sub k (ph x) (ring_pow k x (p EXP f)) IN m) /\
        w IN ring_carrier k /\ ring_pow k w (p EXP (n * f)) = w
        ==> group_pow (local_layer_group k m p f) ph i w =
            ring_pow k w (p EXP (i * f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n * f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_1; MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n * f`]
    QBAR_TEICHMULLER_LAYER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 MP_TAC
   (MP_TAC o CONJUNCT1))) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `(w:A) IN v` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `pw:A->A = group_pow (local_layer_group k m p f) ph i` THEN
  SUBGOAL_THEN
   `(pw:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(pw:A->A) IN group_carrier(local_layer_group k m p f)`
    MP_TAC THENL [ASM_MESON_TAC[GROUP_POW]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                   `pw:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `pw:A->A`; `w:A`; `p EXP (n * f)`]
    GALOIS_GROUP_POW_EQ_SELF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_POW; RING_POW_POW_EQ_SELF] THEN
  EXPAND_TAC "pw" THEN MATCH_MP_TAC LOCAL_LAYER_FROBENIUS_POW THEN
  EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An element t of G_f acts on the solutions of w^(q^n) = w as the power     *)
(* q^j for exactly one j < n: its residue automorphism fixes the field of    *)
(* q elements (GALOIS_GROUP_FINITE_FIELD_EXPONENT).                          *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_RESIDUE_EXPONENT = prove
 (`!(k:A ring) v m p f n t.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ 1 <= n /\
        t IN group_carrier(local_layer_group k m p f)
        ==> ?!j. j < n /\
                 !w. w IN ring_carrier k /\
                     ring_pow k w (p EXP (n * f)) = w
                     ==> t w = ring_pow k w (p EXP (j * f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  SUBGOAL_THEN `1 <= n * f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_1; MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
    QBAR_TEICHMULLER_LAYER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SUBSET] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n * f`]
    QBAR_TEICHMULLER_LAYER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tn_v")
   (CONJUNCTS_THEN2 (LABEL_TAC "tn_inj") (MP_TAC o funpow 2 CONJUNCT2))) THEN
  DISCH_THEN(LABEL_TAC "tn_img") THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       LABEL_TAC "red_eq" (el 4 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_MAP_OPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       LABEL_TAC "red_pow" (el 5 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `algebraically_closed_field
     (quotient_ring (subring_generated k (v:A->bool)) m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `t:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`;
    `subfield_generated k
      {z:A | z IN ring_carrier k /\
             (ring_pow k z p = ring_1 k \/
              ring_pow k z (p EXP f - 1) = ring_1 k)}`;
    `k:A ring`; `subring_generated k (v:A->bool)`; `m:A->bool`; `t:A->A`]
   DECOMPOSITION_GROUP_RESIDUE_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER; GSYM local_layer_group] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:A->A` THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                   `u:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `kv = quotient_ring (subring_generated k (v:A->bool)) m` THEN
  ABBREV_TAC `red = ring_coset (subring_generated k (v:A->bool)) m` THEN
  ABBREV_TAC
   `tb = \c:A->bool. if c IN ring_carrier kv then IMAGE (t:A->A) c else c`
  THEN STRIP_TAC THEN
  ABBREV_TAC
   `lf = {x:A->bool | x IN ring_carrier kv /\
                      ring_pow kv x (p EXP f) = x}` THEN
  SUBGOAL_THEN
   `!x:A. x IN v ==> (tb:(A->bool)->(A->bool)) (red x) = red((t:A->A) x)`
  (LABEL_TAC "tb_red") THENL
   [EXPAND_TAC "tb" THEN BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(tb:(A->bool)->(A->bool)) IN
    group_carrier(galois_group(subfield_generated kv lf,kv) I)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED] THEN
    UNDISCH_TAC
     `IMAGE (red:A->A->bool)
        {w | w IN ring_carrier k /\ ring_pow k w (p EXP f) = w} = lf` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:A) IN v /\ (t:A->A) w = w` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC LOCAL_LAYER_GROUP_FIXES THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`] THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "tb_red" (MP_TAC o SPEC `w:A`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:(A->bool)->(A->bool)`; `subfield_generated (kv:(A->bool)ring) lf`;
    `kv:(A->bool)ring`; `n:num`; `tb:(A->bool)->(A->bool)`]
   GALOIS_GROUP_FINITE_FIELD_EXPONENT) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; LE_1;
               CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE] o
    check (fun th -> rator(concl th) = `(HAS_SIZE) (lf:(A->bool)->bool)`))
  THEN ASM_REWRITE_TAC[EXP_EXP] THEN
  DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[MULT_SYM]) THEN
  SUBGOAL_THEN
   `!j. (!x:A->bool.
            x IN ring_carrier kv /\ ring_pow kv x (p EXP (n * f)) = x
            ==> (tb:(A->bool)->(A->bool)) x =
                ring_pow kv x (p EXP (j * f))) <=>
        (!w:A. w IN ring_carrier k /\ ring_pow k w (p EXP (n * f)) = w
               ==> (t:A->A) w = ring_pow k w (p EXP (j * f)))`
  (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `j:num` THEN EQ_TAC THEN DISCH_THEN(LABEL_TAC "Q") THENL
   [X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                   `t:A->A`; `w:A`; `p EXP (n * f)`]
      GALOIS_GROUP_POW_EQ_SELF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A`; `p EXP (n * f)`; `p EXP (j * f)`]
      RING_POW_POW_EQ_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(w:A) IN v /\ (t:A->A) w IN v /\
      ring_pow k w (p EXP (j * f)):A IN v`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN USE_THEN "tn_v" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    USE_THEN "tn_inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    USE_THEN "red_eq" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
     (CONJ (ASSUME `(t:A->A) w IN v`)
           (ASSUME `ring_pow k (w:A) (p EXP (j * f)) IN v`)))]) THEN
    USE_THEN "tb_red" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(w:A) IN v`))]) THEN
    USE_THEN "red_pow" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(w:A) IN v`)]) THEN
    USE_THEN "Q" MATCH_MP_TAC THEN
    USE_THEN "red_pow" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(w:A) IN v`))]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:A->bool` THEN STRIP_TAC THEN
    USE_THEN "tn_img" (MP_TAC o SPEC `x:A->bool` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(w:A) IN v` ASSUME_TAC THENL
     [USE_THEN "tn_v" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "tb_red" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(w:A) IN v`)]) THEN
    USE_THEN "red_pow" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(w:A) IN v`))]) THEN
    AP_TERM_TAC THEN USE_THEN "Q" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The cosets of G_(n f) in G_f: t acts on the solutions of w^(q^n) = w as   *)
(* the power q^i exactly when t lies in ph^i G_(n f).                        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_GROUP_COSETS = prove
 (`!(k:A ring) v m p f n ph t.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ 1 <= n /\
        ph IN group_carrier(local_layer_group k m p f) /\
        (!x. x IN v ==> ring_sub k (ph x) (ring_pow k x (p EXP f)) IN m) /\
        t IN group_carrier(local_layer_group k m p f)
        ==> ?!i. i < n /\
                 ?h. h IN group_carrier(local_layer_group k m p (n * f)) /\
                     t = group_mul (local_layer_group k m p f)
                           (group_pow (local_layer_group k m p f) ph i) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  SUBGOAL_THEN `1 <= n * f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_1; MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n * f`] LOCAL_PLACE_PRIME_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `n:num`; `t:A->A`] LOCAL_LAYER_RESIDUE_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. (!w:A. w IN ring_carrier k /\ ring_pow k w (p EXP (n * f)) = w
               ==> (t:A->A) w = ring_pow k w (p EXP (i * f))) <=>
        (?h. h IN group_carrier(local_layer_group k m p (n * f)) /\
             t = group_mul (local_layer_group k m p f)
                   (group_pow (local_layer_group k m p f) ph i) h)`
  (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `i:num` THEN
  ABBREV_TAC `pw:A->A = group_pow (local_layer_group k m p f) ph i` THEN
  SUBGOAL_THEN
   `(pw:A->A) IN group_carrier(local_layer_group k m p f) /\
    (!w:A. w IN ring_carrier k /\ ring_pow k w (p EXP (n * f)) = w
           ==> pw w = ring_pow k w (p EXP (i * f)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pw" THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_POW THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LOCAL_LAYER_FROBENIUS_TEICHMULLER THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `n:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC
     `group_mul (local_layer_group k m p f)
        (group_inv (local_layer_group k m p f) pw) (t:A->A)` THEN
    SUBGOAL_THEN
     `group_mul (local_layer_group k m p f)
        (group_inv (local_layer_group k m p f) pw) (t:A->A) IN
      group_carrier(local_layer_group k m p f)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID]] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[LOCAL_LAYER_GROUP] THEN
    ABBREV_TAC `h:A->A = inverse pw o (t:A->A)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n * f`;
                   `h:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                   `h:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow k w (p EXP (n * f)):A = w` ASSUME_TAC THENL
     [MATCH_MP_TAC LOCAL_LAYER_ROOT_POW THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `2 <= p EXP (n * f)` THEN ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(t:A->A) w = pw w` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(pw:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                     `pw:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INVERSES o
        MATCH_MP GALOIS_GROUP_PERMUTES) THEN
      SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `h:A->A` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LOCAL_LAYER_GROUP; o_THM] THEN
    SUBGOAL_THEN `(h:A->A) w = w` SUBST1_TAC THENL
     [MATCH_MP_TAC LOCAL_LAYER_GROUP_FIXES THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n * f`] THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_loc_groups_saved_interface;;
type_invention_error := mg_loc_groups_saved_tie;;
