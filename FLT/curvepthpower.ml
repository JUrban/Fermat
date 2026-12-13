(* ========================================================================= *)
(* f = g^p from df = 0 in characteristic p, with no new constant. For a      *)
(* perfect k of characteristic p, t in l with l separable algebraic over     *)
(* k(t) and dt nonzero, a nonzero f with f^-1 df = 0 and div(f) = p d is g^p *)
(* with div(g) = d (l is not assumed finite over k(t)).                      *)
(*                                                                           *)
(* Route: the coefficient derivation D of dt has D t = 1 and D f = 0. In the *)
(* finite layer E = k(t)(f), the kernel of D is a subfield between E^p and E *)
(* that misses t, and [E:E^p] = p is prime (curveseparating.ml's             *)
(* FUNCTION_FIELD_FROBENIUS_DEGREE), so the kernel is E^p                    *)
(* (FUNCTION_FIELD_FROBENIUS_INTERMEDIATE) and f = g^p                       *)
(* (DERIVATION_KERNEL_PTH_POWER); then p ord_v(g) = ord_v(f) = p d(v). No    *)
(* basis 1, t, ..., t^(p-1) is needed.                                       *)
(*                                                                           *)
(* The theorem does not use that d is a divisor.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 6 theorems of this file are kept.    *)

needs "FLT/curveseparating.ml";;
needs "FLT/curvekahler.ml";;

(* ------------------------------------------------------------------------- *)
(* A subfield between the p-th powers and l that misses t                    *)
(* ------------------------------------------------------------------------- *)

(* A factorization of a prime has a factor 1                                 *)
let PRIME_MUL_EQ_ONE = prove
 (`!a b:num. prime(a * b) ==> a = 1 \/ b = 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:num` o CONJUNCT2 o REWRITE_RULE[prime]) THEN
  REWRITE_TAC[NUMBER_RULE `(a:num) divides a * b`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC NUM_RING);;

(* For l finite over k(t), k perfect of characteristic p, a subfield of l    *)
(* containing l^p but not t is l^p ([l:l^p] = p is prime)                    *)
let FUNCTION_FIELD_FROBENIUS_INTERMEDIATE = prove
 (`!k l (h:A->B) t s.
        field_extension (k,l) h /\ perfect_field k /\ ~(ring_char k = 0) /\
        transcendental_over (k,l) h t /\
        finite_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        s subfield_of l /\
        IMAGE (\y. ring_pow l y (ring_char k)) (ring_carrier l) SUBSET s /\
        ~(t IN s)
        ==> s = IMAGE (\y. ring_pow l y (ring_char k)) (ring_carrier l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `ring_char (l:B ring) = ring_char (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char (k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    FUNCTION_FIELD_FROBENIUS_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Fr = IMAGE (\y. ring_pow l y (ring_char (k:A ring)))
               (ring_carrier (l:B ring))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(Fr:B->bool) subfield_of l` ASSUME_TAC THENL
   [EXPAND_TAC "Fr" THEN MATCH_MP_TAC FROBENIUS_IMAGE_SUBFIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (subfield_generated l (Fr:B->bool)) = Fr /\
    ring_carrier (subfield_generated l (s:B->bool)) = s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (subfield_generated l (Fr:B->bool),
                     subfield_generated l (s:B->bool)) I /\
    field_extension (subfield_generated l (s:B->bool),l) I`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `subfield_generated l (Fr:B->bool)`;
                 `subfield_generated l (s:B->bool)`; `l:B ring`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  DISCH_THEN(fun th -> UNDISCH_TAC `prime(ring_char (k:A ring))` THEN
    REWRITE_TAC[th] THEN DISCH_THEN(MP_TAC o MATCH_MP PRIME_MUL_EQ_ONE)) THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_1; IMAGE_I] THEN
  STRIP_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Derivations and differentials                                             *)
(* ------------------------------------------------------------------------- *)

(* A derivation into l kills p-th powers in characteristic p                 *)
let DERIVATION_POW_CHAR = prove
 (`!k l (h:A->B) D y.
        ring_homomorphism (k,l) h /\ derivation (k,l) h (ring_module l) D /\
        ~(ring_char l = 0) /\ y IN ring_carrier l
        ==> D(ring_pow l y (ring_char l)) = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `D:B->B`; `y:B`;
                 `ring_char(l:B ring) - 1`] DERIVATION_RING_MODULE_POW) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `SUC(ring_char(l:B ring) - 1) = ring_char l` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REWRITE_RULE[DIVIDES_REFL]
   (ISPECL [`l:B ring`; `ring_char(l:B ring)`] RING_OF_NUM_EQ_0)] THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [DERIVATION_RING_MODULE]) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW]);;

(* A k-derivation with D t = 1 vanishes only on p-th powers, for l           *)
(* algebraic over k(t); the argument runs in the finite layer k(t)(f)        *)
let DERIVATION_KERNEL_PTH_POWER = prove
 (`!k l (h:A->B) t D f.
        field_extension (k,l) h /\ perfect_field k /\ ~(ring_char k = 0) /\
        transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        derivation (k,l) h (ring_module l) D /\ D t = ring_1 l /\
        f IN ring_carrier l /\ D f = ring_0 l
        ==> ?g. g IN ring_carrier l /\ f = ring_pow l g (ring_char k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (l:B ring) = ring_char (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  ABBREV_TAC
   `K0 = subfield_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN `field_extension (K0:B ring,l) I` ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (K0:B ring,l) I f` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier K0`
  ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[INSERT_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `K0:B ring`; `l:B ring`; `f:B`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  ABBREV_TAC
   `E = subfield_generated l (f INSERT ring_carrier (K0:B ring))` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_carrier (E:B ring) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (K0:B ring) SUBSET ring_carrier (E:B ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `(f:B) INSERT ring_carrier (K0:B ring)` THEN
    REWRITE_TAC[SET_RULE `(s:B->bool) SUBSET x INSERT s`] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    EXPAND_TAC "K0" THEN REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (E:B ring) (t INSERT IMAGE (h:A->B) (ring_carrier k))
    = K0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`;
                   `(f:B) INSERT ring_carrier (K0:B ring)`]
      SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,E) (h:A->B)` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (E:B ring,l) I` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (E:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier E` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (k:A ring,E) (h:A->B) t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[transcendental_over] THEN
    MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`; `E:B ring`; `l:B ring`;
                   `t:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[I_O_ID; I_THM] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   FIELD_EXTENSION_IMP_MONOMORPHISM];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[transcendental_over]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier (E:B ring) /\ (D:B->B) x = ring_0 l}
    subfield_of E`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier (E:B ring) /\ (D:B->B) x = ring_0 l} =
      ring_carrier E INTER {x | x IN ring_carrier l /\ D x = ring_0 l}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_OF_INTER THEN CONJ_TAC THENL
     [EXPAND_TAC "E" THEN MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module (l:B ring)`; `D:B->B`;
      `\x:B. ring_0 (l:B ring)`] SUBFIELD_OF_DERIVATION_EQUALITIES)) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[DERIVATION_RING_MODULE] THEN
    SIMP_TAC[RING_0; RING_ADD_LZERO; RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\y. ring_pow l y (ring_char (k:A ring))) (ring_carrier E) SUBSET
    {x | x IN ring_carrier (E:B ring) /\ (D:B->B) x = ring_0 l}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [EXPAND_TAC "E" THEN MATCH_MP_TAC RING_POW_IN_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `D:B->B`; `y:B`]
        DERIVATION_POW_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (E:B ring) = ring_pow l` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[RING_POW_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `E:B ring`; `h:A->B`; `t:B`;
                 `{x | x IN ring_carrier (E:B ring) /\ (D:B->B) x = ring_0 l}`]
    FUNCTION_FIELD_FROBENIUS_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B` o REWRITE_RULE[EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;
