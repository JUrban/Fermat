(* ========================================================================= *)
(* The completion of a number field at a prime as a local field.             *)
(*                                                                           *)
(* A local field is met in three models: the field of fractions K_P of the   *)
(* completion of the integers of a number field k at a nonzero prime P       *)
(* (FLT/localfield.ml, FLT/adele_basechange.ml), a finite extension of Q_q   *)
(* (FLT/localfield_brauerunr.ml), and the predicate local_field of           *)
(* ANT/local_fields.ml on the field alone. The second is related to the      *)
(* third in ANT/local_extensions.ml (LOCAL_FIELD_PADIC_FINITE_EXTENSION_     *)
(* SETTING). This file relates the first to the third: K_P is a local field  *)
(* of characteristic zero whose integers are the completed integers, whose   *)
(* residue field has as many elements as O_k/P, and in which the image of an *)
(* element of P of valuation 1 is a uniformizer                              *)
(* (NUMBER_FIELD_COMPLETION_LOCAL_FIELD); such elements exist                *)
(* (NUMBER_FIELD_PRIME_UNIFORMIZER_EXISTS).                                  *)
(*                                                                           *)
(* The field of fractions of a complete discrete valuation ring r with       *)
(* finite residue field is a local field whose integers are r, with the      *)
(* maximal ideal, the residue field and the uniformizers of r                *)
(* (LOCAL_FIELD_FRACTION_RING_INTEGERS).                                     *)
(* ========================================================================= *)

needs "FLT/adele_galois.ml";;
needs "ANT/local_fields.ml";;

let localfield_completion_local_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The field of fractions of a complete discrete valuation ring with finite  *)
(* residue field.                                                            *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_FRACTION_RING_INTEGERS = prove
 (`!(r:A ring) m.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m))
        ==> local_field(fraction_ring r) /\
            ring_isomorphism
             (r,local_integers(fraction_ring r))
             (ring_fractionate r {a | ring_regular r a}) /\
            local_maximal_ideal(fraction_ring r) =
            IMAGE (ring_fractionate r {a | ring_regular r a}) m /\
            CARD(ring_carrier(local_residue_field(fraction_ring r))) =
            CARD(ring_carrier(quotient_ring r m)) /\
            (!t. t IN ring_carrier r /\ ideal_generated r {t} = m
                 ==> local_uniformizer (fraction_ring r)
                       (ring_fractionate r {a | ring_regular r a} t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] LOCAL_FIELD_FRACTION_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `k = fraction_ring (r:A ring)` THEN
  ABBREV_TAC `fr = ring_fractionate (r:A ring) {a | ring_regular r a}` THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (r:A ring,local_integers (k:(A#A->bool)ring)) (fr:A->(A#A->bool))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM LOCAL_INTEGERS_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`fr:A->(A#A->bool)`; `r:A ring`; `k:(A#A->bool)ring`]
      RING_ISOMORPHISM_ONTO_IMAGE) THEN
    REWRITE_TAC[ring_image] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPEC `r:A ring` FIELD_OF_FRACTIONS_FRACTION_RING) THEN
    ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN; DVR_IMP_DEDEKIND;
                 field_of_fractions];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; proper_ideal; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_maximal_ideal (k:(A#A->bool)ring) = IMAGE (fr:A->(A#A->bool)) m`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:(A#A->bool)ring`; `IMAGE (fr:A->(A#A->bool)) m`]
      MAXIMAL_IDEAL_LOCAL_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `local_integers (k:(A#A->bool)ring)`;
      `fr:A->(A#A->bool)`; `m:A->bool`] MAXIMAL_IDEAL_ISOMORPHIC_IMAGE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISOMORPHIC_RING_CARD THEN
    ASM_REWRITE_TAC[local_residue_field; isomorphic_ring] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `local_integers (k:(A#A->bool)ring)`;
      `fr:A->(A#A->bool)`; `m:A->bool`]
     RING_ISOMORPHISM_QUOTIENT_RING_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[maximal_ideal; proper_ideal]; MESON_TAC[]];
    X_GEN_TAC `t:A` THEN STRIP_TAC THEN REWRITE_TAC[local_uniformizer] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `local_integers (k:(A#A->bool)ring)`;
      `fr:A->(A#A->bool)`; `{t:A}`] IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_EPIMORPHISM; SING_SUBSET;
                 IMAGE_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* The completion of a number field at a nonzero prime.                      *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_COMPLETION_LOCAL_FIELD = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> local_field
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
            ring_char
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)) =
            0 /\
            ring_isomorphism
             (adic_completion_ring (ring_of_integers k) P,
              local_integers
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a}) /\
            CARD(ring_carrier(local_residue_field
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) =
            CARD(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
            (!t. t IN P /\ ~(t = ring_0 k) /\
                 ideal_valuation (ring_of_integers k) P
                   (ideal_generated (ring_of_integers k) {t}) = 1
                 ==> local_uniformizer
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))
                      (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) P)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) P)
                              a}
                        (adic_completion_ring_map (ring_of_integers k) P
                           t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0 (ring_of_integers (k:A ring))})`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `r = adic_completion_ring (ring_of_integers (k:A ring)) P` THEN
  ABBREV_TAC
   `m = ideal_generated (r:(num->A->bool)ring)
         (IMAGE (adic_completion_ring_map (ring_of_integers (k:A ring)) P)
                P)` THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers (k:A ring)) P))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (r:(num->A->bool)ring) m))`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_RESIDUE_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:(num->A->bool)ring`; `m:(num->A->bool)->bool`]
    LOCAL_FIELD_FRACTION_RING_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:(num->A->bool)ring`;
      `local_integers (fraction_ring (r:(num->A->bool)ring))`;
      `ring_fractionate (r:(num->A->bool)ring) {a | ring_regular r a}`]
     RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM;
                 RING_CHAR_LOCAL_INTEGERS] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[ring_of_integers; RING_CHAR_SUBRING_GENERATED] THEN
    ASM_MESON_TAC[number_field];
    MATCH_MP_TAC ISOMORPHIC_RING_CARD THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["m"; "r"] THEN
    MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `t:A` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "r" THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MAP_EVERY EXPAND_TAC ["m"; "r"] THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `t:A`]
        DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `t:A`; `2`]
        DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
      ARITH_TAC]]);;

let NUMBER_FIELD_PRIME_UNIFORMIZER_EXISTS = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?t. t IN P /\ ~(t = ring_0 k) /\
                ideal_valuation (ring_of_integers k) P
                  (ideal_generated (ring_of_integers k) {t}) = 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
    DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers (k:A ring)) P` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(t = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_0 (k:A ring) IN ideal_pow (ring_of_integers k) P 2)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
                   `ideal_pow (ring_of_integers (k:A ring)) P 2`]
      IN_RING_IDEAL_0) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `t:A`]
    DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `1`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `2`) THEN
  ASM_SIMP_TAC[IDEAL_POW_1] THEN ARITH_TAC);;

the_interface := localfield_completion_local_saved_interface;;
