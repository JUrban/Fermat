(* ========================================================================= *)
(* Complex conjugation on Q-bar. No new constants. For k algebraically       *)
(* closed of characteristic 0 and algebraic over its prime subfield k0 =     *)
(* subfield_generated k {} (Q-bar), there are an embedding e of k into       *)
(* complex_ring and c IN Gal(k / k0) with e(c x) = cnj(e x), c c = 1 and c   *)
(* <> 1 (QBAR_COMPLEX_CONJUGATION). Kept apart from FLT/qbar.ml so that      *)
(* Multivariate/cauchy.ml, which ANT/complex_embeddings.ml needs, stays out  *)
(* of that file's load.                                                      *)
(*                                                                           *)
(* Route: e extends an embedding of k0 (PRIME_SUBFIELD_HOMOMORPHISM_EXISTS,  *)
(* ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM); e and cnj o e agree on k0, the    *)
(* elements where they agree forming a subfield                              *)
(* (SUBFIELD_OF_HOMOMORPHIC_EQUALITIES, PRIME_SUBFIELD_MINIMAL), and k / k0  *)
(* is normal (ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION), so e(k) is closed  *)
(* under cnj (NORMAL_EXTENSION_IMAGES_EQ). Then c = e^-1 o cnj o e on the    *)
(* carrier, the identity off it; c is not the identity since e(i) is not     *)
(* real for i^2 = -1.                                                        *)
(*                                                                           *)
(* Uses: Library/galois.ml (GALOIS_GROUP), Library/fieldtheory.ml and        *)
(* ANT/complex_embeddings.ml (complex_ring,                                  *)
(* ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING, RING_CHAR_COMPLEX_RING).         *)
(* ========================================================================= *)

needs "Library/galois.ml";;
needs "ANT/complex_embeddings.ml";;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation as an involution in the absolute Galois group.        *)
(* ------------------------------------------------------------------------- *)

(* Complex conjugation on Q-bar. For k algebraically closed of
   characteristic 0 and algebraic over its prime subfield k0, an embedding
   e of k into the complex numbers extends one of k0
   (PRIME_SUBFIELD_HOMOMORPHISM_EXISTS, ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM).
   Since k / k0 is normal (ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION) and
   e and cnj o e agree on k0 (they agree on a subfield,
   SUBFIELD_OF_HOMOMORPHIC_EQUALITIES, which contains the prime subfield),
   e(k) is closed under cnj (NORMAL_EXTENSION_IMAGES_EQ). So c = e^-1 o cnj
   o e on the carrier, and the identity off it, is an involution in
   Gal(k / k0); it is not the identity since e(i) is not real for i^2 =
   -1. *)

let QBAR_COMPLEX_CONJUGATION = prove
 (`!k:A ring.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I
        ==> ?c e. ring_monomorphism(k,complex_ring) e /\
                  c IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                  (!x. x IN ring_carrier k ==> e(c x) = cnj(e x)) /\
                  group_mul (galois_group(subfield_generated k {},k) I)
                            c c =
                  group_id
                   (galois_group(subfield_generated k {},k) I) /\
                  ~(c = group_id
                         (galois_group(subfield_generated k {},k) I))`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
  (* the embedding e *)
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`]
    PRIME_SUBFIELD_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING] THEN
  DISCH_THEN(X_CHOOSE_TAC `h0:A->complex`) THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                 `complex_ring`; `I:A->A`; `h0:A->complex`]
    ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_monomorphism(k,complex_ring) (e:A->complex)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `e:A->complex`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    REWRITE_TAC[RING_1; COMPLEX_RING_CLAUSES; CX_INJ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  (* cnj o e is another embedding, agreeing with e on k0 *)
  SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (cnj o (e:A->complex))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(k,complex_ring) (e:A->complex)` THEN
    REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET;
                FORALL_IN_IMAGE; IN_UNIV; o_THM] THEN
    SIMP_TAC[CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier(subfield_generated k {})
          ==> cnj((e:A->complex) y) = e y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `e:A->complex`;
                   `cnj o (e:A->complex)`]
      SUBFIELD_OF_HOMOMORPHIC_EQUALITIES) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PRIME_SUBFIELD_MINIMAL) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; o_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (e:A->complex) (ring_carrier k) =
    IMAGE (cnj o e) (ring_carrier k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_EXTENSION_IMAGES_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`I:A->A`; `subfield_generated (k:A ring) {}`; `complex_ring`] THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING; I_THM; o_THM];
    ALL_TAC] THEN
  (* the involution c *)
  ABBREV_TAC
   `c = \x:A. if x IN ring_carrier k
              then @y. y IN ring_carrier k /\ (e:A->complex) y = cnj(e x)
              else x` THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> c x IN ring_carrier k /\ (e:A->complex)(c x) = cnj(e x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    UNDISCH_TAC
     `IMAGE (e:A->complex) (ring_carrier k) =
      IMAGE (cnj o e) (ring_carrier k)` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `cnj((e:A->complex) x)`) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. ~(x IN ring_carrier k) ==> c x = x` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. c(c x) = x` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier k` THENL
     [MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `e:A->complex`;
                     `(c:A->A)(c x)`; `x:A`]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_SIMP_TAC[CNJ_CNJ];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* c is a ring automorphism *)
  SUBGOAL_THEN `ring_homomorphism(k,k) (c:A->A)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    W(fun (asl,w) -> let l,r = dest_eq w in
      MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `e:A->complex`; l; r]
        RING_MONOMORPHISM_INJECTIVE_EQ)) THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL;
                   MATCH_MP RING_HOMOMORPHISM_0 th;
                   MATCH_MP RING_HOMOMORPHISM_1 th;
                   MATCH_MP RING_HOMOMORPHISM_NEG th;
                   MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th]) o
      check (fun th -> concl th = `ring_homomorphism(k,complex_ring)
                                    (e:A->complex)`)) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CX];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c:A->A`; `e:A->complex`] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PERMUTES_INVOLUTION THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
    EXISTS_TAC `c:A->A` THEN ASM_SIMP_TAC[ring_isomorphisms];
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `e:A->complex`;
                   `(c:A->A) y`; `y:A`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FUN_EQ_THM; I_THM; NOT_FORALL_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_neg k (ring_1 k):A`; `2`]
      ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_1; ARITH_EQ]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:A` THEN STRIP_TAC THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `real((e:A->complex) i)` MP_TAC THENL
     [REWRITE_TAC[REAL_CNJ] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXISTS] THEN DISCH_THEN(X_CHOOSE_TAC `r:real`) THEN
    UNDISCH_TAC `ring_pow k i 2 = ring_neg k (ring_1 (k:A ring))` THEN
    DISCH_THEN(MP_TAC o AP_TERM `e:A->complex`) THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                   MATCH_MP RING_HOMOMORPHISM_NEG th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) o
      check (fun th -> concl th = `ring_homomorphism(k,complex_ring)
                                    (e:A->complex)`)) THEN
    REWRITE_TAC[COMPLEX_RING_POW; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_NEG; CX_INJ] THEN
    MP_TAC(SPEC `r:real` REAL_LE_SQUARE) THEN
    REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC]);;
