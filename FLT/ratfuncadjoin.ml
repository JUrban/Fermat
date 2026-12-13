(* ========================================================================= *)
(* Simple transcendental extensions are rational function fields: K(x) =     *)
(* fraction_ring(K[x]) for x transcendental over K.                          *)
(* ========================================================================= *)

needs "Library/fieldtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Evaluation at a transcendental element is injective.                      *)
(* ------------------------------------------------------------------------- *)

let TRANSCENDENTAL_POLY_EXTEND_MONOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x.
        ring_homomorphism(k,l) h /\ transcendental_over (k,l) h x
        ==> ring_monomorphism(poly_ring k (:1),l)
                             (poly_extend (k,l) h (\v. x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[transcendental_over; algebraic_over] THEN
  STRIP_TAC THEN REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* K[x] -> K(x) is a field of fractions when x is transcendental.            *)
(* ------------------------------------------------------------------------- *)

let FIELD_OF_FRACTIONS_SUBFIELD_GENERATED_TRANSCENDENTAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x.
        field_extension (k,l) h /\ transcendental_over (k,l) h x
        ==> field_of_fractions
             (poly_ring k (:1),
              subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
             (poly_extend (k,l) h (\v. x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    TRANSCENDENTAL_POLY_EXTEND_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET] THEN ASM_SMT_TAC[ring_homomorphism];
    ALL_TAC] THEN
  REWRITE_TAC[field_of_fractions] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      IMAGE_POLY_EXTEND_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    REWRITE_TAC[SUBRING_SUBFIELD_GENERATED; SUBSET] THEN
    ASM_MESON_TAC[SUBFIELD_GENERATED_INC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(x:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
    RING_CARRIER_SUBFIELD_GENERATED_SUBRING_QUOTIENTS) THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_UNIT] THEN ANTS_TAC THENL
   [MESON_TAC[SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    IMAGE_POLY_EXTEND_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FORALL_IN_GSPEC; CONJUNCT2 SUBFIELD_GENERATED] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `a:(1->num)->A` THEN DISCH_TAC THEN
  X_GEN_TAC `b:(1->num)->A` THEN REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:(1->num)->A`; `b:(1->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_monomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    MATCH_MP_TAC(prove
     (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                ~(b = ring_0 r) ==> ring_mul r b (ring_div r a b) = a`,
      REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_monomorphism; ring_homomorphism]) THEN
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* K(x) is K-isomorphic to the rational function field over K, x |-> X.      *)
(* ------------------------------------------------------------------------- *)

let INTERMEDIATE_FIELD_ADJOIN_SIMPLE_RATFUNC_OF_TRANSCENDENTAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x.
        field_extension (k,l) h /\ transcendental_over (k,l) h x
        ==> ?e. ring_isomorphism
                  (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),
                   fraction_ring(poly_ring k (:1))) e /\
                (!c. c IN ring_carrier k
                     ==> e (h c) =
                         ring_fractionate (poly_ring k (:1))
                          {a | ring_regular (poly_ring k (:1)) a}
                          (poly_const k c)) /\
                e x = ring_fractionate (poly_ring k (:1))
                       {a | ring_regular (poly_ring k (:1)) a}
                       (poly_var k one)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    FIELD_OF_FRACTIONS_SUBFIELD_GENERATED_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_of_fractions
     (poly_ring (k:A ring) (:1),fraction_ring (poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
       {a | ring_regular (poly_ring k (:1)) a})`
  ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING;
                INTEGRAL_DOMAIN_POLY_RING] THEN
    ASM_MESON_TAC[field_extension; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  EXISTS_TAC
   `fraction_field_map
     (poly_ring (k:A ring) (:1),
      subfield_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k)))
     (poly_extend (k,l) h (\v:1. x)) (fraction_ring (poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
       {a | ring_regular (poly_ring k (:1)) a})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FRACTION_FIELD_MAP_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (:1)`;
    `subfield_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `poly_extend (k,l) (h:A->B) (\v:1. x)`;
    `fraction_ring (poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {a | ring_regular (poly_ring k (:1)) a}`]
   FRACTION_FIELD_MAP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[field_of_fractions]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `poly_const (k:A ring) c:(1->num)->A`) THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_EXTEND_CONST];
    FIRST_X_ASSUM(MP_TAC o SPEC `poly_var (k:A ring) (one:1)`) THEN
    ASM_SIMP_TAC[POLY_VAR_UNIV; POLY_EXTEND_VAR]]);;
