(* ========================================================================= *)
(* Inertia groups and subgroups of Galois groups over Q (Neukirch, Algebraic *)
(* Number Theory, Chap. III, (2.17) and (2.18), p. 207:                      *)
(* Q has no unramified extensions). For a number field l Galois over Q, a    *)
(* subgroup of Gal(l/Q) containing the inertia group of every nonzero prime  *)
(* of O_l is the whole group (NUMBER_FIELD_GALOIS_SUBGROUP_INERTIA_EQ), by   *)
(* Minkowski's theorem (ANT/minkowski_theory.ml's                            *)
(* NUMBER_FIELD_RAMIFIED_PRIME_EXISTS) applied to its fixed field. For a     *)
(* field k of characteristic 0 Galois over Q, such as an algebraic closure   *)
(* of Q, an open subgroup of Gal(k/Q) containing the inertia group of every  *)
(* valuation subring of k over a prime is the whole group                    *)
(* (QBAR_OPEN_SUBGROUP_INERTIA_EQ).                                          *)
(* The places are in qbar.ml's explicit form: a valuation subring v of k     *)
(* with a maximal ideal m whose integers are the multiples of p. On the way, *)
(* Galois conjugates of valuation subrings (VALUATION_SUBRING_GALOIS_IMAGE)  *)
(* give a valuation over each prime ideal of a finite Galois subfield        *)
(* (QBAR_VALUATION_OVER_PRIME_IDEAL).                                        *)
(*                                                                           *)
(* Uses: FLT/qbar.ml and ANT/minkowski_theory.ml, loaded in that order.      *)
(* ========================================================================= *)

needs "FLT/qbar.ml";;
needs "ANT/minkowski_theory.ml";;

(* ------------------------------------------------------------------------- *)
(* Galois conjugates of valuation subrings, and valuations over a prime      *)
(* ideal of a finite Galois subfield (Neukirch, Chap. I, (9.1), p. 54, for   *)
(* the transitivity). An element f of Gal(k/Q) carries a valuation subring v *)
(* of k with maximal ideal m to the valuation subring f(v) with maximal      *)
(* ideal f(m), which contains the same integers                              *)
(* (VALUATION_SUBRING_GALOIS_IMAGE). For e a finite Galois subfield and Q a  *)
(* prime ideal of O_e containing the prime p, some valuation subring of k    *)
(* over p has a maximal ideal meeting O_e in Q                               *)
(* (QBAR_VALUATION_OVER_PRIME_IDEAL): start from any valuation over p        *)
(* (VALUATION_SUBRING_OVER_PRIME), whose maximal ideal meets O_e in a prime  *)
(* above p (QBAR_PRIME_ABOVE), move that prime to Q by an element of         *)
(* Gal(e/Q) (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE), lift the element to      *)
(* Gal(k/Q) (GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) and conjugate the *)
(* valuation by it.                                                          *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_GALOIS_IMAGE = prove
 (`!(k:A ring) v m f.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> valuation_subring k (IMAGE f v) /\
            maximal_ideal (subring_generated k (IMAGE f v)) (IMAGE f m) /\
            !n. ring_of_int k n IN IMAGE f m <=> ring_of_int k n IN m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GALOIS_GROUP] THEN
  REWRITE_TAC[IN_ELIM_THM; I_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (f:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier k /\ y IN ring_carrier k /\ (f:A->A) x = f y
           ==> x = y) /\
    (!x. x IN ring_carrier k ==> f x IN ring_carrier k) /\
    (!x. x IN ring_carrier k ==> ?y. y IN ring_carrier k /\ f y = x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2 (LABEL_TAC "into")
    (LABEL_TAC "onto"))) THENL
   [UNDISCH_TAC `(f:A->A) permutes ring_carrier k` THEN
    REWRITE_TAC[permutes] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) (ring_0 k) = ring_0 k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. y IN ring_carrier k /\ ~(y = ring_0 k)
                      ==> ~((f:A->A) y = ring_0 k) /\
                          ring_inv k (f y) = f(ring_inv k y)`
  (LABEL_TAC "inv") THENL
   [GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(y:A = ring_0 k)` THEN REWRITE_TAC[] THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0];
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        RING_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `valuation_subring k (IMAGE (f:A->A) v)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[valuation_subring] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    USE_THEN "onto" (MP_TAC o SPEC `x:A`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST_ALL_TAC o SYM))) THEN
    SUBGOAL_THEN `~(y:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `~((f:A->A) (ring_0 k) = ring_0 k)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "inv" (MP_TAC o SPEC `y:A`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `v:A->bool`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_inv"
                                 with Failure _ -> false)) (concl th) &&
        not(can (find_term ((=) `f:A->A`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    MP_TAC(ISPECL [`k:A ring`; `IMAGE (f:A->A) v`; `IMAGE (f:A->A) m`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST1_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `y:A = ring_0 k` THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISJ2_TAC THEN
      USE_THEN "inv" (MP_TAC o SPEC `y:A`) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `ring_inv k (y:A) = z` ASSUME_TAC THENL
       [USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV; FIELD_UNIT] THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
        ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `x:A = (f:A->A) y`)) THEN
      EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `y:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "inv" (MP_TAC o SPEC `y:A`) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    X_GEN_TAC `n:int` THEN
    SUBGOAL_THEN `(f:A->A) (ring_of_int k n) = ring_of_int k n` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_RING_OF_INT]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `y:A = ring_of_int k n` (fun th -> ASM_MESON_TAC[th]) THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_OF_INT] THEN
      SUBGOAL_THEN `(m:A->bool) SUBSET v` MP_TAC THENL
       [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
          MAXIMAL_IMP_RING_IDEAL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
        ASM SET_TAC[]];
      DISCH_TAC THEN EXISTS_TAC `ring_of_int k n:A` THEN ASM_REWRITE_TAC[]]]);;

let QBAR_VALUATION_OVER_PRIME_IDEAL = prove
 (`!(k:A ring) e Q p.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        prime p /\
        prime_ideal (ring_of_integers(subfield_generated k e)) Q /\
        ring_of_num k p IN Q
        ==> ?v m. valuation_subring k v /\
                  maximal_ideal (subring_generated k v) m /\
                  (!n. ring_of_int k n IN m <=> &p divides n) /\
                  m INTER
                  ring_carrier(ring_of_integers(subfield_generated k e)) = Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v0:A->bool`; `m0:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(subfield_generated (k:A ring) {}) /\
    ring_homomorphism(subfield_generated k {},subfield_generated k e)
                     (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "finite_extension"
      with Failure _ -> false)) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `Q0 = (m0:A->bool) INTER
                   ring_carrier(ring_of_integers(subfield_generated k e))` THEN
  ABBREV_TAC
   `p0 = {x | x IN ring_carrier(ring_of_integers
                    (subfield_generated (k:A ring) {})) /\
              (I:A->A) x IN Q0}` THEN
  SUBGOAL_THEN
   `ring_of_num k p IN (p0:A->bool) /\ ~(ring_of_num k p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p0" THEN EXPAND_TAC "Q0" THEN
    ASM_SIMP_TAC[IN_ELIM_THM; IN_INTER; I_THM;
                 RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER] THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    ASM_REWRITE_TAC[IN_UNIV; DIVIDES_REFL;
                    INTEGER_RULE `!x:int. x divides x`] THEN
    REPEAT CONJ_TAC THENL
     [MESON_TAC[];
      ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER;
                   RING_OF_INT_IN_RING_OF_INTEGERS] THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `ring_carrier(subfield_generated (k:A ring) {})
                    SUBSET e`)) THEN
      MESON_TAC[RING_OF_INT; RING_OF_INT_SUBFIELD_GENERATED];
      ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_SMT_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `subfield_generated (k:A ring) e`; `p0:A->bool`; `Q0:A->bool`;
                 `Q:A->bool`] NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers(subfield_generated (k:A ring) e)) Q0`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "p0" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `ring_of_integers(subfield_generated (k:A ring) e)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
      REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
      DISCH_TAC THEN UNDISCH_TAC `ring_of_num k p IN (p0:A->bool)` THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY];
      EXPAND_TAC "p0" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; I_THM] THEN
      MESON_TAC[];
      EXPAND_TAC "p0" THEN EXPAND_TAC "Q0" THEN
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; IN_INTER; I_THM;
                   RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER] THEN
      X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_UNIV] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `n:int` ASSUME_TAC)
        STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:int` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `m0:A->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST1_TAC) THEN
      REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM] THEN
      MP_TAC(ISPECL [`ring_of_integers(subfield_generated (k:A ring) e)`;
                     `Q:A->bool`; `ring_of_num k p:A`; `ring_of_int k t:A`]
                    IN_RING_IDEAL_RMUL) THEN
      REWRITE_TAC[RING_OF_INTEGERS; CONJUNCT2 SUBFIELD_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
      ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER;
                   RING_OF_INT_IN_RING_OF_INTEGERS] THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `ring_carrier(subfield_generated (k:A ring) {})
                    SUBSET e`)) THEN
      MESON_TAC[RING_OF_INT; RING_OF_INT_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `e:A->bool`]
                GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `s:A->A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v0:A->bool`; `m0:A->bool`; `g:A->A`]
    VALUATION_SUBRING_GALOIS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`IMAGE (g:A->A) v0`; `IMAGE (g:A->A) m0`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `IMAGE (s:A->A) Q0 = Q`)) THEN
  EXPAND_TAC "Q0" THEN FIRST_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `s:A->A`)) THEN
  SUBGOAL_THEN
   `!x:A. x IN e ==> (g:A->A) x IN e /\
                     (!y. y IN e ==> ?z. z IN e /\ g z = y)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `s:A->A`)) (concl th) &&
      (try fst(dest_const(fst(strip_comb(concl th)))) = "IN"
       with Failure _ -> false))) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `s:A->A`)) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; permutes] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN ring_carrier(ring_of_integers k)
           ==> (g:A->A) x IN ring_carrier(ring_of_integers k)) /\
    (!x:A. x IN ring_carrier k /\ g x IN ring_carrier(ring_of_integers k)
           ==> x IN ring_carrier(ring_of_integers k)) /\
    (!x y:A. x IN ring_carrier k /\ y IN ring_carrier k /\ g x = g y
             ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`; `g:A->A`] GALOIS_GROUP_RING_OF_INTEGERS) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`;
                   `group_inv(galois_group(subfield_generated (k:A ring)
                                            {},k) I) g`]
      GALOIS_GROUP_RING_OF_INTEGERS) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN REWRITE_TAC[GALOIS_GROUP] THEN
    UNDISCH_TAC `(g:A->A) IN group_carrier
      (galois_group(subfield_generated (k:A ring) {},k) I)` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    UNDISCH_TAC `(g:A->A) permutes ring_carrier k` THEN
    REWRITE_TAC[permutes] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN
  SUBGOAL_THEN `(m0:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (v0:A->bool)`; `m0:A->bool`]
      MAXIMAL_IMP_RING_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_subring] o check
      (fun th -> concl th = `valuation_subring k (v0:A->bool)`)) THEN
    SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. y IN e ==> ?z. z IN e /\ (g:A->A) z = y` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `e:A->bool`)) (concl th) &&
      can (find_term ((=) `g:A->A`)) (concl th))) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_INTER] THEN
  X_GEN_TAC `y:A` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN e` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `y:A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `e:A->bool`)) (concl th) &&
        can (find_term (fun t -> is_exists t)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
       [UNDISCH_TAC `(z:A) IN e` THEN
        UNDISCH_TAC `e subfield_of (k:A ring)` THEN
        REWRITE_TAC[subfield_of; subring_of] THEN SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `x:A = z` (fun th -> ASM_REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `(g:A->A) x = g y`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q0" THEN
    ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_carrier(k:A ring)`)) (concl th) &&
      can (find_term ((=) `ring_carrier(ring_of_integers(k:A ring))`))
        (concl th) &&
      not(can (find_term ((=) `(g:A->A) x = g y`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `y:A = (g:A->A) x`)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(x:A) IN m0 /\ x IN ring_carrier(ring_of_integers k) /\ x IN e`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(x:A) IN Q0` THEN EXPAND_TAC "Q0" THEN
      ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `y:A`)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ring_carrier(ring_of_integers(k:A ring))`))
          (concl th) &&
        not(can (find_term ((=) `ring_carrier(k:A ring)`)) (concl th)))) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `e:A->bool`)) (concl th) &&
        can (find_term ((=) `(g:A->A) x IN e`)) (concl th))) THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Subgroups containing every inertia group (Neukirch, Chap. III, (2.17) and *)
(* (2.18), p. 207; Chap. I, (9.6), p. 57, for the inertia field). For l a    *)
(* number field Galois over Q, a subgroup H of Gal(l/Q) containing the       *)
(* inertia group of every nonzero prime of O_l is everything                 *)
(* (NUMBER_FIELD_GALOIS_SUBGROUP_INERTIA_EQ). Its fixed field F lies in the  *)
(* inertia field T of each prime Q of O_l, and Q meets O_T in a prime        *)
(* unramified over Q (NUMBER_FIELD_INERTIA_FIELD); by the tower formula for  *)
(* ramification indices (NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) no prime   *)
(* of F ramifies over Q, so [F:Q] = 1 by Minkowski's theorem                 *)
(* (NUMBER_FIELD_RAMIFIED_PRIME_EXISTS), and the Galois correspondence gives *)
(* |H| = |Gal(l/Q)|. For k of characteristic 0 Galois over Q, an open        *)
(* subgroup H of Gal(k/Q) containing the inertia group of every valuation    *)
(* subring of k over a prime is everything (QBAR_OPEN_SUBGROUP_INERTIA_EQ):  *)
(* H contains Gal(k/e) for a finite Galois subfield e                        *)
(* (OPEN_IN_KRULL_TOPOLOGY_SUBGROUP, FINITE_GALOIS_SUBFIELDS_FINITE); by     *)
(* QBAR_VALUATION_OVER_PRIME_IDEAL and the restriction of inertia groups     *)
(* (QBAR_INERTIA_GROUP_RESTRICTION), the image of H in Gal(e/Q) contains     *)
(* every inertia group, so it is all of Gal(e/Q), and H contains the kernel  *)
(* Gal(k/e) of the restriction.                                              *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_GALOIS_SUBGROUP_INERTIA_EQ = prove
 (`!(l:A ring) H.
        number_field l /\
        galois_extension(subfield_generated l {},l) I /\
        H subgroup_of galois_group(subfield_generated l {},l) I /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
             ==> group_carrier
                  (inertia_group(subfield_generated l {},l) I
                                (ring_of_integers l) Q) SUBSET H)
        ==> H = group_carrier
                 (galois_group(subfield_generated l {},l) I)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `finite_extension(subfield_generated l {},l) (I:A->A)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l {}:A ring`;
                 `l:A ring`; `H:(A->A)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
  ABBREV_TAC `F0 = fixed_field (l:A ring) H` THEN
  SUBGOAL_THEN `(F0:A->bool) subfield_of l /\
                ring_carrier(subfield_generated l {}) SUBSET F0`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated l (F0:A->bool)) = F0 /\
                number_field(subfield_generated l F0) /\
                subfield_generated (subfield_generated l F0) {} =
                subfield_generated l {}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`subfield_generated l (F0:A->bool)`; `l:A ring`;
                           `I:A->A`] NUMBER_FIELD_HOMOMORPHIC_PREIMAGE) THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; NUMBER_FIELD_IMP_FIELD;
                   RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; SING_SUBSET;
                 EMPTY_SUBSET] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      concl th = `ring_carrier(subfield_generated l {}) SUBSET
                  (F0:A->bool)`)) THEN
    MESON_TAC[RING_0; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree(subfield_generated l {},
                     subfield_generated l (F0:A->bool)) (I:A->A) = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPEC `subfield_generated l (F0:A->bool)`
      NUMBER_FIELD_RAMIFIED_PRIME_EXISTS) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `P:A->bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_char(l:A ring) = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
    SUBGOAL_THEN `~(P:A->bool = {ring_0 l})` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `ring_of_num (subfield_generated l (F0:A->bool)) p IN {ring_0 l}` THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_NUM_SUBFIELD_GENERATED;
                      RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated l (F0:A->bool)`; `l:A ring`; `I:A->A`;
                   `P:A->bool`] NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
                      SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC o
        REWRITE_RULE[IN_ELIM_THM; IMAGE_I] o
        GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY] o CONJUNCT2)] THEN
    SUBGOAL_THEN `~(Q:A->bool = {ring_0 l})` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(P:A->bool) SUBSET {ring_0 l}` THEN
      UNDISCH_TAC `ring_of_num (subfield_generated l (F0:A->bool)) p IN P` THEN
      REWRITE_TAC[SUBSET; IN_SING; NOT_IN_EMPTY] THEN
      DISCH_TAC THEN DISCH_THEN(MP_TAC o SPEC
        `ring_of_num (subfield_generated l (F0:A->bool)) p`) THEN
      ASM_REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED; RING_OF_NUM_EQ_0;
                      DIVIDES_ZERO] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "inertia_group"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`I:A->A`; `subfield_generated l {}:A ring`; `l:A ring`;
      `(Q:A->bool) INTER
       ring_carrier(ring_of_integers(subfield_generated l {}))`;
      `Q:A->bool`] NUMBER_FIELD_INERTIA_FIELD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                   RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
                   IMAGE_I; INTER_SUBSET] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`ring_of_integers(subfield_generated l {}):A ring`;
          `ring_of_integers l:A ring`; `I:A->A`; `Q:A->bool`]
         PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS;
                     RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_THM] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN SET_TAC[];
        REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
        DISCH_THEN(MP_TAC o SPEC `ring_of_num l p:A` o
                   GEN_REWRITE_RULE I [EXTENSION]) THEN
        REWRITE_TAC[IN_INTER; IN_SING; NOT_IN_EMPTY] THEN
        SUBGOAL_THEN `ring_of_num l p IN (Q:A->bool)`
         (fun th -> REWRITE_TAC[th])
        THENL
         [UNDISCH_TAC
           `ring_of_num (subfield_generated l (F0:A->bool)) p IN P` THEN
          UNDISCH_TAC `(P:A->bool) SUBSET Q` THEN
          REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED; SUBSET] THEN
          MESON_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`ring_of_integers(subfield_generated l {}):A ring`;
          `p:num`] RING_OF_NUM) THEN
        REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
        ASM_SIMP_TAC[PRIME_IMP_NZ]];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`I:A->A`; `subfield_generated l {}:A ring`; `l:A ring`;
      `group_carrier(inertia_group(subfield_generated l {},l) I
                      (ring_of_integers l) Q):(A->A)->bool`]
     FIXED_FIELD_GALOIS_SUBSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      TRANS_TAC SUBSET_TRANS `H:(A->A)->bool` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IMAGE_I])] THEN
    ABBREV_TAC
     `T0 = fixed_field (l:A ring)
            (group_carrier(inertia_group(subfield_generated l {},l)
                            I (ring_of_integers l) Q))` THEN
    SUBGOAL_THEN `(F0:A->bool) SUBSET T0` ASSUME_TAC THENL
     [EXPAND_TAC "T0" THEN UNDISCH_TAC `fixed_field (l:A ring) H = F0` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated l (T0:A->bool)) = T0 /\
      number_field(subfield_generated l T0) /\
      subfield_generated (subfield_generated l T0) {} =
      subfield_generated l {} /\
      subfield_generated (subfield_generated l T0) F0 =
      subfield_generated l F0`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`subfield_generated l (T0:A->bool)`; `l:A ring`;
                             `I:A->A`] NUMBER_FIELD_HOMOMORPHIC_PREIMAGE) THEN
        ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; NUMBER_FIELD_IMP_FIELD;
                     RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
        MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; SING_SUBSET;
                     EMPTY_SUBSET] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          concl th = `ring_carrier(subfield_generated l {}) SUBSET
                      (T0:A->bool)`)) THEN
        MESON_TAC[RING_0; SUBFIELD_GENERATED];
        MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(subfield_generated l (F0:A->bool),
                                    subfield_generated l T0) (I:A->A)`
    ASSUME_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `subfield_generated (subfield_generated l T0) F0 =
                             subfield_generated l (F0:A->bool)`)) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers(subfield_generated l (T0:A->bool)))
        (Q INTER ring_carrier(ring_of_integers(subfield_generated l T0)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(subfield_generated l (T0:A->bool))`;
                     `ring_of_integers l:A ring`; `I:A->A`; `Q:A->bool`]
                    PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS;
                   RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_THM] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated l (T0:A->bool)`;
      `(Q:A->bool) INTER
       ring_carrier(ring_of_integers(subfield_generated l (T0:A->bool)))`]
     RAMIFICATION_INDEX_PRIME_SUBFIELD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; FIELD_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`subfield_generated l (F0:A->bool)`;
      `subfield_generated l (T0:A->bool)`; `I:A->A`; `P:A->bool`;
      `(Q:A->bool) INTER
       ring_carrier(ring_of_integers(subfield_generated l (T0:A->bool)))`]
     NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; IMAGE_I; SUBSET_INTER] THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
      TRANS_TAC SUBSET_TRANS
       `ring_carrier(ring_of_integers(subfield_generated l (F0:A->bool)))` THEN
      ASM_SIMP_TAC[PRIME_IDEAL_IMP_SUBSET] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INTEGERS (ASSUME
       `ring_homomorphism(subfield_generated l (F0:A->bool),
                          subfield_generated l T0) (I:A->A)`)) THEN
      SIMP_TAC[ring_homomorphism; IMAGE_I];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[MULT_EQ_1] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_binary "<" o concl)) THEN
    ASM_REWRITE_TAC[LT_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l {}:A ring`;
                 `l:A ring`; `F0:A->bool`] GALOIS_CORRESPONDENCE_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IMAGE_I]; ALL_TAC] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN STRIP_TAC THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP; SUBGROUP_OF_IMP_SUBSET]);;

let QBAR_OPEN_SUBGROUP_INERTIA_EQ = prove
 (`!(k:A ring) H.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        H subgroup_of galois_group(subfield_generated k {},k) I /\
        open_in (krull_topology(subfield_generated k {},k) I) H /\
        (!p v m. prime p /\ valuation_subring k v /\
                 maximal_ideal (subring_generated k v) m /\
                 (!n. ring_of_int k n IN m <=> &p divides n)
                 ==> group_carrier
                      (inertia_group(subfield_generated k {},k) I
                                    (subring_generated k v) m) SUBSET H)
        ==> H = group_carrier
                 (galois_group(subfield_generated k {},k) I)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "hin"))))) THEN
  ASM_SIMP_TAC[OPEN_IN_KRULL_TOPOLOGY_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `s:A->bool`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `e:A->bool`]
                GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated k e,k) I) SUBSET
    (H:(A->A)->bool)`
  ASSUME_TAC THENL
   [TRANS_TAC SUBSET_TRANS
     `{f | f IN group_carrier
                 (galois_group(subfield_generated k {},k) I) /\
           (!x. x IN s ==> (f:A->A) x = x)}` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
        MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o check (fun th ->
          try fst(dest_const(fst(strip_comb(concl th)))) = "normal_subgroup_of"
          with Failure _ -> false)) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `subfield_generated k (e:A->bool)`;
                     `k:A ring`; `x:A`] GALOIS_GROUP_FIXES) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `(s:A->bool) SUBSET e` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated k e) {} =
    subfield_generated (k:A ring) {}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      concl th = `ring_carrier(subfield_generated k {}) SUBSET
                  (e:A->bool)`)) THEN
    MESON_TAC[RING_0; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                 `IMAGE (\f x. if x IN e then (f:A->A) x else x) H`]
                NUMBER_FIELD_GALOIS_SUBGROUP_INERTIA_EQ) THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
      ASM_SMT_TAC[GROUP_EPIMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `Q:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED;
                    RING_OF_NUM_SUBFIELD_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o EXISTENCE) THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `Q:A->bool`; `p:num`]
      QBAR_VALUATION_OVER_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "hin" (MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
      QBAR_INERTIA_GROUP_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ABBREV_TAC `res0 = \f x. if x IN e then (f:A->A) x else x` THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_epimorphism" with Failure _ -> false)) THEN
  MP_TAC(ISPECL [`res0:(A->A)->A->A`;
                 `group_carrier(galois_group(subfield_generated k {},k)
                                 (I:A->A))`;
                 `g:A->A`] FUN_IN_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBST1_TAC(SYM(ASSUME
   `IMAGE (res0:(A->A)->A->A) H =
    group_carrier(galois_group(subfield_generated k {},
                               subfield_generated k e) I)`)) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(h:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
      concl th = `(H:(A->A)->bool) subgroup_of
                  galois_group(subfield_generated k {},k) I`)) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> (res0:(A->A)->A->A) f IN
            group_carrier(galois_group(subfield_generated k {},
                                       subfield_generated k e) I)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    SUBST1_TAC(SYM(ASSUME
     `IMAGE (res0:(A->A)->A->A)
        (group_carrier(galois_group(subfield_generated k {},k) I)) =
      group_carrier(galois_group(subfield_generated k {},
                                 subfield_generated k e) I)`)) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated k {},k) I)
      (group_inv (galois_group(subfield_generated k {},k) I) h)
      (g:A->A) IN H`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      concl th = `group_carrier(galois_group(subfield_generated k e,k) I) SUBSET
                  (H:(A->A)->bool)`)) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_kernel"
       with Failure _ -> false))) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_INV]) THEN
    MATCH_MP_TAC GROUP_MUL_LINV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g = group_mul (galois_group(subfield_generated k {},k) I) h
          (group_mul (galois_group(subfield_generated k {},k) I)
            (group_inv (galois_group(subfield_generated k {},k) I) h)
            (g:A->A))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]]);;
