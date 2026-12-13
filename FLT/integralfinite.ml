(* ========================================================================= *)
(* Finiteness of integral closure in finite separable extensions and in      *)
(* function fields of one variable (the integral closure of k[t] in a        *)
(* function field). For r a Noetherian integrally closed domain with field   *)
(* of fractions k and l finite and separable over k, the integral closure    *)
(* of r in l is a finite r-algebra (INTEGRAL_CLOSURE_FINITE_SEPARABLE: any   *)
(* characteristic, no hypothesis on the degree; through                      *)
(* ANT/dedekind_extension.ml's INTEGRAL_CLOSURE_SUBSET_SPAN, the separable   *)
(* trace route, and Library/fieldtheory.ml's                                 *)
(* NOETHERIAN_RING_SPAN_SUBMODULE). The same for a subring of a field        *)
(* (INTEGRAL_CLOSURE_FINITE_SEPARABLE_SUBRING, with                          *)
(* FIELD_OF_FRACTIONS_SUBFIELD_GENERATED), and for k[t] with t               *)
(* transcendental over a field k, where the closure is also of finite type   *)
(* over k (INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL_SEPARABLE: k[t] is a PID,  *)
(* being isomorphic to the polynomial ring).                                 *)
(*                                                                           *)
(* For l finite over k(t0), t0 transcendental over k: l is finite over k(t)  *)
(* for every transcendental t (FUNCTION_FIELD_FINITE_OVER_TRANSCENDENTAL),   *)
(* and if k is perfect there is a separating transcendental t, with l finite *)
(* and separable over k(t) (FUNCTION_FIELD_SEPARATING_ELEMENT). In           *)
(* characteristic p every t in l that is not a p-th power in l is one        *)
(* (FUNCTION_FIELD_SEPARATING_NOT_PTH_POWER), since [l : l^p] = p            *)
(* (EXTENSION_DEGREE_FROBENIUS_IMAGE_FUNCTION_FIELD, from [k(t) : k(t^p)] =  *)
(* p, EXTENSION_DEGREE_SUBFIELD_FROBENIUS_TRANSCENDENTAL) and l is separable *)
(* over a subfield m when l = m(l^p)                                         *)
(* (SEPARABLE_EXTENSION_FROBENIUS_GENERATED). So a finite extension l of a   *)
(* field k with [l : l^p] = p is separable as soon as some element of k is   *)
(* not a p-th power in l (SEPARABLE_EXTENSION_FROBENIUS_DEGREE). Over a      *)
(* perfect field the integral closure of k[t] in l is finite over k[t] and   *)
(* of finite type over k for every transcendental t, separating or not       *)
(* (INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL): t = w^(p^e) with w separating,  *)
(* and the closure of k[t] is that of k[w]                                   *)
(* (INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL_SEPARABLE_POW).                   *)
(*                                                                           *)
(* Needs: ANT/dedekind_extension.ml and Algebra/integral.ml (tree files      *)
(* only).                                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 14 theorems of this file are kept.  *)

needs "ANT/dedekind_extension.ml";;
needs "Algebra/integral.ml";;

(* ------------------------------------------------------------------------- *)
(* Finiteness of the integral closure of a Noetherian integrally closed      *)
(* domain in a finite separable extension of its field of fractions, and its *)
(* form for a subring of a field.                                            *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_CLOSURE_FINITE_SEPARABLE = prove
 (`!r k l (h:A->B) (g:B->C).
        noetherian_ring r /\ integrally_closed r /\
        field_of_fractions (r,k) h /\
        finite_extension (k,l) g /\ separable_extension (k,l) g
        ==> finite_algebra
             (r,subring_generated l {y | integral_element (r,l) (g o h) y})
             (g o h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,l) ((g:B->C) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_SIMP_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM; FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:C ring`; `(g:B->C) o (h:A->B)`]
    INTEGRAL_CLOSURE_SUBRING) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:C ring`; `(g:B->C) o (h:A->B)`]
    INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `h:A->B`; `g:B->C`]
    INTEGRAL_CLOSURE_SUBSET_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`{y | integral_element (r,l) ((g:B->C) o (h:A->B)) y}`,
           `ic:C->bool`) THEN
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `t:C->bool` STRIP_ASSUME_TAC) THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[FINITE_ALGEBRA_SUBRING_GENERATED;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:C ring`; `(g:B->C) o (h:A->B)`; `ic:C->bool`]
    FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `l:C ring`; `(g:B->C) o (h:A->B)`; `t:C->bool`;
                 `ic:C->bool`] NOETHERIAN_RING_SPAN_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBRING_0];
      ASM_MESON_TAC[IN_SUBRING_ADD];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b:C->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET_TRANS]]);;

let INTEGRAL_CLOSURE_FINITE_SEPARABLE_SUBRING = prove
 (`!(l:B ring) a.
        field l /\ a subring_of l /\
        noetherian_ring (subring_generated l a) /\
        integrally_closed (subring_generated l a) /\
        finite_extension (subfield_generated l a,l) I /\
        separable_extension (subfield_generated l a,l) I
        ==> finite_algebra
             (subring_generated l a,
              subring_generated l
               {x | integral_element (subring_generated l a,l) I x})
             I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated l (a:B->bool)`;
                 `subfield_generated l (a:B->bool)`; `l:B ring`;
                 `I:B->B`; `I:B->B`] INTEGRAL_CLOSURE_FINITE_SEPARABLE) THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_SUBFIELD_GENERATED; I_O_ID]);;

(* ------------------------------------------------------------------------- *)
(* The integral closure of k[t], t transcendental over k, in a finite        *)
(* separable extension of k(t).                                              *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL_SEPARABLE = prove
 (`!(k:A ring) (l:B ring) h t.
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        finite_extension
         (subfield_generated l (IMAGE h (ring_carrier k) UNION {t}),l) I /\
        separable_extension
         (subfield_generated l (IMAGE h (ring_carrier k) UNION {t}),l) I
        ==> finite_algebra
             (subring_generated l (IMAGE h (ring_carrier k) UNION {t}),
              subring_generated l
               {x | integral_element
                     (subring_generated l (IMAGE h (ring_carrier k) UNION {t}),
                      l) I x})
             I /\
            finite_type_algebra
             (k,subring_generated l
                 {x | integral_element
                       (subring_generated l
                         (IMAGE h (ring_carrier k) UNION {t}),l) I x})
             h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) UNION {t} =
    t INSERT IMAGE h (ring_carrier k)`
  SUBST_ALL_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  (* k[t] is a PID: it is isomorphic to poly_ring k (:1) *)
  SUBGOAL_THEN
   `PID(subring_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
                   `subring_generated l
                     (t INSERT IMAGE (h:A->B) (ring_carrier k))`]
      ISOMORPHIC_RING_PIDNESS) THEN
    ASM_SIMP_TAC[PID_POLY_RING] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_ISOMORPHISM_IMP_ISOMORPHIC THEN
    EXISTS_TAC `poly_extend (k,l) (h:A->B) (\v:1. t)` THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t:B`]
      IMAGE_POLY_EXTEND_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`poly_extend (k,l) (h:A->B) (\v:1. t)`;
                   `poly_ring (k:A ring) (:1)`; `l:B ring`]
      RING_ISOMORPHISM_ONTO_IMAGE) THEN
    ASM_REWRITE_TAC[ring_image; SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_monomorphism] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:(1->num)->A`; `q:(1->num)->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_extend (k,l) (h:A->B) (\v:1. t) p IN ring_carrier l /\
      poly_extend (k,l) (h:A->B) (\v:1. t) q IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [transcendental_over]) THEN
    ASM_REWRITE_TAC[algebraic_over; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_sub (poly_ring (k:A ring) (:1)) p q`) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`p:(1->num)->A`; `q:(1->num)->A`] o
      MATCH_MP RING_HOMOMORPHISM_SUB o
      check (fun th ->
        rand(concl th) = `poly_extend (k,l) (h:A->B) (\v:1. t)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l
                   (t INSERT IMAGE (h:A->B) (ring_carrier k))`;
                 `subfield_generated l
                   (t INSERT IMAGE (h:A->B) (ring_carrier k))`;
                 `l:B ring`; `I:B->B`; `I:B->B`]
    INTEGRAL_CLOSURE_FINITE_SEPARABLE) THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_SUBFIELD_GENERATED; I_O_ID;
               PID_IMP_NOETHERIAN_RING; PID_IMP_INTEGRALLY_CLOSED] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[I_O_ID]
   `finite_type_algebra (k,c) ((I:B->B) o (h:A->B))
    ==> finite_type_algebra (k,c) h`) THEN
  MATCH_MP_TAC FINITE_TYPE_ALGEBRA_TRANS THEN
  EXISTS_TAC
   `subring_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  ASM_SIMP_TAC[FINITE_IMP_FINITE_TYPE_ALGEBRA] THEN
  REWRITE_TAC[finite_type_algebra] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[];
    EXISTS_TAC `{t:B}` THEN REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_INSERT; INSERT_SUBSET] THEN
      ASM_SMT_TAC[ring_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (h:A->B) (ring_carrier k) UNION {t} =
      t INSERT IMAGE h (ring_carrier k)`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN REWRITE_TAC[SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Function fields of one variable: finite over k(t) for every               *)
(* transcendental t.                                                         *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_FIELD_FINITE_OVER_TRANSCENDENTAL = prove
 (`!(k:A ring) (l:B ring) h t0 t.
        field_extension (k,l) h /\ transcendental_over (k,l) h t0 /\
        finite_extension
         (subfield_generated l (IMAGE h (ring_carrier k) UNION {t0}),l) I /\
        transcendental_over (k,l) h t
        ==> finite_extension
             (subfield_generated l (IMAGE h (ring_carrier k) UNION {t}),l) I`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `~trivial_ring(l:B ring) /\ (t0:B) IN ring_carrier l /\
    (t:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
    ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraically_spanning (k,l) (h:A->B) {t0}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_SPANNING; SING_SUBSET;
                 FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t0:B) IN algebraic_span (k,l) (h:A->B) {t}` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_SPAN_EXCHANGE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `{t0:B}`]
        ALGEBRAICALLY_SPANNING_SPAN) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ALGEBRAIC_SPAN_EMPTY; IN_ELIM_THM] THEN
      ASM_MESON_TAC[transcendental_over]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraically_spanning (k,l) (h:A->B) {t}` MP_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_SPANNING_SPAN; SING_SUBSET] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[ALGEBRAIC_SPAN_SUBSET] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `{t0:B}`]
      ALGEBRAICALLY_SPANNING_SPAN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    TRANS_TAC SUBSET_TRANS
     `algebraic_span (k,l) (h:A->B) (algebraic_span (k,l) h {t})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAIC_SPAN_MONO THEN ASM_REWRITE_TAC[SING_SUBSET];
      ASM_SIMP_TAC[ALGEBRAIC_SPAN_SPAN; SUBSET_REFL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_SPANNING; SING_SUBSET] THEN DISCH_TAC THEN
  REWRITE_TAC[FINITE_EQ_FINITELY_GENERATED_ALGEBRAIC_EXTENSION] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I
   [FINITE_EQ_FINITELY_GENERATED_ALGEBRAIC_EXTENSION]
   (ASSUME `finite_extension
             (subfield_generated l
               (IMAGE (h:A->B) (ring_carrier k) UNION {t0}),l) I`))) THEN
  REWRITE_TAC[finitely_generated_extension;
              FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(t0:B) INSERT b` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [SYM(check (fun th -> is_eq(concl th) && rand(concl th) = `l:B ring`) th)])
  THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[ring_homomorphism];
      SUBGOAL_THEN
       `IMAGE (h:A->B) (ring_carrier k) SUBSET
        ring_carrier(subfield_generated l (IMAGE h (ring_carrier k) UNION {t}))`
      MP_TAC THENL
       [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN CONJ_TAC THENL
         [ASM_SMT_TAC[ring_homomorphism]; SET_TAC[]];
        SET_TAC[]]];
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius map on k(t) and on a function field l over a perfect field  *)
(* k of characteristic p: the image of k(s) is k(s^p), t is not in k(t^p),   *)
(* [k(t) : k(t^p)] = p and [l : l^p] = p.                                    *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_GENERATED_FROBENIUS_IMAGE = prove
 (`!(k:A ring) (l:B ring) h s.
        perfect_field k /\ prime(ring_char k) /\ field_extension (k,l) h /\
        s SUBSET ring_carrier l
        ==> IMAGE (\x. ring_pow l x (ring_char k))
             (ring_carrier
               (subfield_generated l (IMAGE h (ring_carrier k) UNION s))) =
            ring_carrier
             (subfield_generated l
               (IMAGE h (ring_carrier k) UNION
                IMAGE (\x. ring_pow l x (ring_char k)) s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`;
                 `\x. ring_pow (l:B ring) x (ring_char (k:A ring))`;
                 `IMAGE (h:A->B) (ring_carrier k) UNION s`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_char(l:B ring) = ring_char(k:A ring)`)) THEN
      MATCH_MP_TAC RING_MONOMORPHISM_FROBENIUS THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      REWRITE_TAC[UNION_SUBSET] THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[ring_homomorphism]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[IMAGE_UNION] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:B` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_pow k (c:A) (ring_char k)` THEN
    ASM_SIMP_TAC[RING_POW] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [perfect_field] o
      check (fun th -> concl th = `perfect_field(k:A ring)`)) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(h:A->B) d` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_POW];
      EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[]]]);;

let TRANSCENDENTAL_NOT_IN_SUBFIELD_FROBENIUS = prove
 (`!(k:A ring) (l:B ring) h t.
        perfect_field k /\ prime(ring_char k) /\ field_extension (k,l) h /\
        transcendental_over (k,l) h t
        ==> ~(t IN ring_carrier
                (subfield_generated l
                  (IMAGE h (ring_carrier k) UNION
                   {ring_pow l t (ring_char k)})))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN
   `?r:B. r IN ring_carrier
               (subfield_generated l
                 (t INSERT IMAGE (h:A->B) (ring_carrier k))) /\
          ring_pow l r (ring_char k) = t`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `{t:B}`]
      SUBFIELD_GENERATED_FROBENIUS_IMAGE) THEN
    ASM_REWRITE_TAC[SING_SUBSET; IMAGE_CLAUSES] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SET_RULE `IMAGE (h:A->B) s UNION {x} = x INSERT IMAGE h s`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t:B`; `r:B`]
    SUBFIELD_GENERATED_INSERT_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A`
   (X_CHOOSE_THEN `b:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(r:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial k (a:(1->num)->A) /\ ring_polynomial k (b:(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k (:1),l)
     (poly_extend (k,l) (h:A->B) (\u:1. t))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the polynomial identity X b^p = a^p, by evaluation at t *)
  SUBGOAL_THEN
   `poly_extend (k,l) (h:A->B) (\u:1. t) a IN ring_carrier l /\
    poly_extend (k,l) (h:A->B) (\u:1. t) b IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul k (poly_var k one)
     (poly_pow k (b:(1->num)->A) (ring_char k)) IN
    ring_carrier(poly_ring k (:1)) /\
    poly_pow k (a:(1->num)->A) (ring_char k) IN
    ring_carrier(poly_ring k (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (k,l) (h:A->B) (\u:1. t)
     (poly_mul k (poly_var k one) (poly_pow k b (ring_char k))) =
    poly_extend (k,l) h (\u:1. t) (poly_pow k a (ring_char k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_MUL; POLY_EXTEND_POW; POLY_EXTEND_VAR;
                 RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_POW] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [SYM(ASSUME `ring_pow l (r:B) (ring_char(k:A ring)) = t`)] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (k,l) (h:A->B) (\u:1. t)
      (poly_mul k (poly_var k one) (poly_pow k b (ring_char k))) IN
    ring_carrier l /\
    poly_extend (k,l) (h:A->B) (\u:1. t) (poly_pow k a (ring_char k)) IN
    ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul k (poly_var k one)
     (poly_pow k (b:(1->num)->A) (ring_char k)) =
    poly_pow k a (ring_char k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      concl th = `transcendental_over (k,l) (h:A->B) t`)) THEN
    REWRITE_TAC[transcendental_over; algebraic_over] THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_sub (poly_ring k (:1))
        (poly_mul k (poly_var k one)
          (poly_pow k (b:(1->num)->A) (ring_char k)))
        (poly_pow k a (ring_char k))`) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `l:B ring`;
                   `poly_extend (k,l) (h:A->B) (\u:1. t)`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  (* degrees: p deg b + 1 = p deg a is impossible *)
  SUBGOAL_THEN
   `~((b:(1->num)->A) = poly_0 k) /\
    ~(poly_pow k (b:(1->num)->A) (ring_char k) = poly_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(poly_extend (k,l) (h:A->B) (\u:1. t) b = ring_0 l)` THEN
      ASM_SIMP_TAC[POLY_EXTEND_0];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `\u:1. (t:B)`;
                     `b:(1->num)->A`; `ring_char(k:A ring)`]
        POLY_EXTEND_POW) THEN
      ASM_SIMP_TAC[POLY_EXTEND_0] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   PRIME_IMP_NZ]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    AP_TERM `poly_deg (k:A ring):((1->num)->A)->num` o
    check (fun th ->
      try is_eq(concl th) &&
          rand(concl th) = `poly_pow k (a:(1->num)->A) (ring_char k)`
      with Failure _ -> false)) THEN
  ASM_SIMP_TAC[POLY_DEG_VAR_MUL; RING_POLYNOMIAL_POW; POLY_DEG_POW;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
   `!p m n:num. p * m + 1 = p * n ==> p divides 1`)) THEN
  REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]);;

let EXTENSION_DEGREE_SUBFIELD_FROBENIUS_TRANSCENDENTAL = prove
 (`!(k:A ring) (l:B ring) h t.
        perfect_field k /\ prime(ring_char k) /\ field_extension (k,l) h /\
        transcendental_over (k,l) h t
        ==> extension_degree
             (subfield_generated l
               (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}),
              subfield_generated l (IMAGE h (ring_carrier k) UNION {t})) I =
            ring_char k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
  (* k(t^p) <= k(t), k(t) purely inseparable over k(t^p) *)
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)}))
    SUBSET
    ring_carrier(subfield_generated l (IMAGE h (ring_carrier k) UNION {t}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET; SING_SUBSET] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC RING_POW_IN_SUBFIELD_GENERATED THEN
      MATCH_MP_TAC(SET_RULE `!s. s SUBSET t /\ (x:B) IN s ==> x IN t`) THEN
      EXISTS_TAC `IMAGE (h:A->B) (ring_carrier k) UNION {t}` THEN
      REWRITE_TAC[IN_UNION; IN_SING] THEN
      MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET; SUBSET_REFL] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x. ring_pow l x (ring_char k))
          (ring_carrier(subfield_generated l
             (IMAGE (h:A->B) (ring_carrier k) UNION {t}))) =
    ring_carrier(subfield_generated l
      (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `{t:B}`]
      SUBFIELD_GENERATED_FROBENIUS_IMAGE) THEN
    ASM_REWRITE_TAC[SING_SUBSET; IMAGE_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `purely_inseparable_extension
     (subfield_generated l
       (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)}),
      subfield_generated l (IMAGE h (ring_carrier k) UNION {t})) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:B->B`;
      `subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)})`;
      `subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t})`]
      PURELY_INSEPARABLE_EXTENSION_EQ_POW) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET;
                 RING_CHAR_SUBFIELD_GENERATED; IMAGE_I] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[EXP_1; IMAGE_I; RING_POW_SUBFIELD_GENERATED;
                    RING_CHAR_SUBFIELD_GENERATED] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[SYM(check (fun th ->
      try fst(dest_const(fst(strip_comb(lhand(concl th))))) = "IMAGE"
      with Failure _ -> false) th)]) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l t (ring_char k) IN
    ring_carrier(subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)})) /\
    t IN
    ring_carrier(subfield_generated l (IMAGE h (ring_carrier k) UNION {t}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[UNION_SUBSET; SING_SUBSET; IN_UNION; IN_SING; RING_POW];
    ALL_TAC] THEN
  (* t is a root of X^p - t^p over f = k(t^p) *)
  SUBGOAL_THEN
   `algebraic_over
     (subfield_generated l
       (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)}),
      l) I t /\
    poly_deg
     (subfield_generated l
       (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}))
     (minimal_polynomial
       (subfield_generated l
         (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}),l)
       I t) <= ring_char k`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `field(subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION
         {ring_pow l t (ring_char k)})) /\
      field_extension
       (subfield_generated l
         (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}),l) I`
    MP_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                   FIELD_EXTENSION_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_pow l t (ring_char k) IN
      ring_carrier(subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION
         {ring_pow l t (ring_char k)}))` THEN
    SPEC_TAC(`subfield_generated l
               (IMAGE (h:A->B) (ring_carrier k) UNION
                {ring_pow l t (ring_char k)})`,`f:B ring`) THEN
    GEN_TAC THEN DISCH_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN
     `poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                 (poly_const f (ring_pow l (t:B) (ring_char k)))
      IN ring_carrier(poly_ring f (:1)) /\
      poly_deg f
       (poly_sub f (poly_pow f (poly_var f one) (ring_char k))
                   (poly_const f (ring_pow l t (ring_char k)))) =
      ring_char k /\
      poly_extend (f,l) I (\v:1. t)
       (poly_sub f (poly_pow f (poly_var f one) (ring_char k))
                   (poly_const f (ring_pow l t (ring_char k)))) = ring_0 l`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_POW;
                   RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST] THEN
      ASM_SIMP_TAC[POLY_DEG_SUB_CONST; RING_POLYNOMIAL_POW;
                   RING_POLYNOMIAL_VAR; POLY_DEG_VAR_POW; FIELD_NONTRIVIAL] THEN
      ASM_SIMP_TAC[POLY_EXTEND_SUB; POLY_EXTEND_POW; POLY_EXTEND_VAR;
                   POLY_EXTEND_CONST; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
                   RING_POLYNOMIAL_CONST; FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   I_THM; RING_SUB_REFL; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                   (poly_const f (ring_pow l (t:B) (ring_char k))) =
        poly_0 f)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `poly_deg f
         (poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                     (poly_const f (ring_pow l (t:B) (ring_char k)))) =
        ring_char k` THEN
      ASM_REWRITE_TAC[POLY_DEG_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC
       `poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                   (poly_const f (ring_pow l (t:B) (ring_char k)))` THEN
      ASM_REWRITE_TAC[POLY_RING];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM(check (fun th ->
      try lhand(concl th) =
          `poly_deg f
            (poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                        (poly_const f (ring_pow l (t:B) (ring_char k))))`
      with Failure _ -> false) th)]) THEN
    MATCH_MP_TAC POLY_DEG_DIVIDES_LE THEN EXISTS_TAC `(:1)` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MP_TAC(ISPECL
     [`I:B->B`; `f:B ring`; `l:B ring`; `t:B`;
      `poly_sub f (poly_pow f (poly_var f one) (ring_char(k:A ring)))
                  (poly_const f (ring_pow l (t:B) (ring_char k)))`]
      MINIMAL_POLYNOMIAL_DIVIDES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* k(t) = k(t^p)(t), of degree at most p over k(t^p) *)
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)})`;
    `l:B ring`; `t:B`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
  SUBGOAL_THEN
   `subfield_generated l
     (t INSERT
      ring_carrier(subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION
         {ring_pow l t (ring_char k)}))) =
    subfield_generated l (IMAGE h (ring_carrier k) UNION {t})`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[INSERT_SUBSET];
      REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC
         `ring_carrier(subfield_generated l
            (IMAGE (h:A->B) (ring_carrier k) UNION
             {ring_pow l t (ring_char k)}))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
          ASM_REWRITE_TAC[] THEN SET_TAC[];
          MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
          REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
          SET_TAC[]];
        MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
        ASM_REWRITE_TAC[IN_INSERT; INSERT_SUBSET;
                        RING_CARRIER_SUBFIELD_GENERATED_SUBSET]]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  (* a power of p, not 1 (t is not in k(t^p)), at most p *)
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)})`;
    `subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t})`]
    PURELY_INSEPARABLE_EXTENSION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED]] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  SUBGOAL_THEN
   `~(extension_degree
       (subfield_generated l
         (IMAGE (h:A->B) (ring_carrier k) UNION {ring_pow l t (ring_char k)}),
        subfield_generated l (IMAGE h (ring_carrier k) UNION {t})) I = 1) /\
    extension_degree
     (subfield_generated l
       (IMAGE h (ring_carrier k) UNION {ring_pow l t (ring_char k)}),
      subfield_generated l (IMAGE h (ring_carrier k) UNION {t})) I <=
    ring_char(k:A ring)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`I:B->B`;
        `subfield_generated l
          (IMAGE (h:A->B) (ring_carrier k) UNION
           {ring_pow l t (ring_char k)})`;
        `subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t})`]
        EXTENSION_DEGREE_EQ_1) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET; IMAGE_I] THEN
      DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
          TRANSCENDENTAL_NOT_IN_SUBFIELD_FROBENIUS) THEN
        REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(lhand(concl th))))) =
        "extension_degree" &&
        fst(dest_const(fst(strip_comb(rand(concl th))))) = "EXP"
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `ring_char(k:A ring)` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_char(k:A ring)`,`p:num`) THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `e = 0` THEN ASM_REWRITE_TAC[EXP] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
  REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC);;

let EXTENSION_DEGREE_FROBENIUS_IMAGE_FUNCTION_FIELD = prove
 (`!(k:A ring) (l:B ring) h t0.
        perfect_field k /\ prime(ring_char k) /\ field_extension (k,l) h /\
        transcendental_over (k,l) h t0 /\
        finite_extension
         (subfield_generated l (IMAGE h (ring_carrier k) UNION {t0}),l) I
        ==> extension_degree
             (subfield_generated l
               (IMAGE (\x. ring_pow l x (ring_char k)) (ring_carrier l)),l) I =
            ring_char k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  (* Frobenius on l and on k(t0) *)
  SUBGOAL_THEN
   `field_extension(l:B ring,l) (\x. ring_pow l x (ring_char(k:A ring))) /\
    field_extension
     (subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t0}),
      subfield_generated l (IMAGE h (ring_carrier k) UNION {t0}))
     (\x. ring_pow l x (ring_char k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[field_extension] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_char(l:B ring) = ring_char(k:A ring)`)) THEN
      MATCH_MP_TAC RING_MONOMORPHISM_FROBENIUS THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      MP_TAC(ISPEC
        `subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t0})`
        RING_MONOMORPHISM_FROBENIUS) THEN
      ASM_SIMP_TAC[RING_POW_SUBFIELD_GENERATED; RING_CHAR_SUBFIELD_GENERATED;
                   FIELD_IMP_INTEGRAL_DOMAIN; FIELD_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t0}),l)
     (I:B->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  (* the two towers through the Frobenius map *)
  MP_TAC(ISPECL
   [`I:B->B`; `\x:B. ring_pow (l:B ring) x (ring_char(k:A ring))`;
    `subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t0})`;
    `l:B ring`; `l:B ring`] EXTENSION_DEGREE_TOWER_LAW) THEN
  MP_TAC(ISPECL
   [`\x:B. ring_pow (l:B ring) x (ring_char(k:A ring))`; `I:B->B`;
    `subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t0})`;
    `subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t0})`;
    `l:B ring`] EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  DISCH_THEN SUBST1_TAC THEN
  (* extension_degree (l,l) Frob = [l : l^p] *)
  SUBGOAL_THEN
   `extension_degree(l:B ring,l) (\x. ring_pow l x (ring_char(k:A ring))) =
    extension_degree
     (subfield_generated l
       (IMAGE (\x. ring_pow l x (ring_char k)) (ring_carrier l)),l) I`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN REWRITE_TAC[IMAGE_I] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`;
                   `\x:B. ring_pow (l:B ring) x (ring_char(k:A ring))`;
                   `ring_carrier(l:B ring)`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; SUBFIELD_GENERATED_RING_CARRIER] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[field_extension]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* extension_degree (E,E) Frob = [k(t0) : k(t0^p)] = p *)
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t0}),
      subfield_generated l (IMAGE h (ring_carrier k) UNION {t0}))
     (\x. ring_pow l x (ring_char(k:A ring))) =
    ring_char k`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `extension_degree
       (subfield_generated l
         (IMAGE (h:A->B) (ring_carrier k) UNION
          {ring_pow l t0 (ring_char k)}),
        subfield_generated l (IMAGE h (ring_carrier k) UNION {t0})) (I:B->B)`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN REWRITE_TAC[IMAGE_I] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `{t0:B}`]
        SUBFIELD_GENERATED_FROBENIUS_IMAGE) THEN
      ASM_REWRITE_TAC[SING_SUBSET; IMAGE_CLAUSES];
      MATCH_MP_TAC EXTENSION_DEGREE_SUBFIELD_FROBENIUS_TRANSCENDENTAL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* cancel the nonzero degree [l : k(t0)] *)
  SUBGOAL_THEN
   `~(extension_degree
       (subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t0}),l)
       (I:B->B) = 0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0]; ALL_TAC] THEN
  MESON_TAC[EQ_MULT_LCANCEL; MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Separating transcendental elements: l is separable over m if l = m(l^p),  *)
(* hence over k if [l : l^p] = p and some element of k is not a p-th power   *)
(* in l; so over a perfect field every element of a function field that is   *)
(* not a p-th power is a separating transcendental, and one exists.          *)
(* ------------------------------------------------------------------------- *)

let SEPARABLE_EXTENSION_FROBENIUS_GENERATED = prove
 (`!(l:B ring) m.
        field l /\ prime(ring_char l) /\ m SUBSET ring_carrier l /\
        finite_extension (subfield_generated l m,l) I /\
        subfield_generated l
          (m UNION IMAGE (\x. ring_pow l x (ring_char l)) (ring_carrier l)) = l
        ==> separable_extension (subfield_generated l m,l) I`,
  REPEAT STRIP_TAC THEN
  (* l = k(m, l^(p^n)) for every n *)
  SUBGOAL_THEN
   `!n. subfield_generated (l:B ring)
          ((m:B->bool) UNION IMAGE (\x. ring_pow l x (ring_char l EXP n))
                         (ring_carrier l)) = l`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[EXP; RING_POW_1] THEN
      REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
      MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
      REWRITE_TAC[SUBSET_REFL] THEN SIMP_TAC[SUBSET; IN_UNION; IN_IMAGE] THEN
      MESON_TAC[RING_POW_1];
      ALL_TAC] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [SYM(check (fun th -> try
        is_eq(concl th) && rand(concl th) = `l:B ring` &&
        can (find_term (fun t -> t = `ring_char(l:B ring) EXP n`))
            (lhand(concl th))
        with Failure _ -> false) th)]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
     [SYM(check (fun th -> try
        is_eq(concl th) && rand(concl th) = `l:B ring` &&
        not(can (find_term (fun t -> t = `ring_char(l:B ring) EXP n`))
                (lhand(concl th))) &&
        not(can (find_term (fun t -> t = `ring_char(l:B ring) EXP SUC n`))
                (lhand(concl th)))
        with Failure _ -> false) th)]) THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`;
                   `\x. ring_pow (l:B ring) x (ring_char l EXP n)`;
                   `(m:B->bool) UNION
                    IMAGE (\x. ring_pow (l:B ring) x (ring_char l))
                          (ring_carrier l)`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_FROBENIUS_ITERATE;
                   FIELD_IMP_INTEGRAL_DOMAIN; FIELD_SUBFIELD_GENERATED;
                   UNION_SUBSET] THEN
      SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_POW];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[IMAGE_UNION; UNION_SUBSET; GSYM IMAGE_o; o_DEF] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN MATCH_MP_TAC RING_POW_IN_SUBFIELD_GENERATED THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_UNION; UNION_SUBSET] THEN
      SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_POW];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_UNION; UNION_SUBSET] THEN CONJ_TAC THENL
       [SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_POW]; ALL_TAC] THEN
      DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:B` THEN
      ASM_SIMP_TAC[GSYM RING_POW_MUL; EXP]];
    ALL_TAC] THEN
  (* l = k(m)(b), b finite; some l^(p^N) lies in the separable closure *)
  SUBGOAL_THEN `field_extension(subfield_generated l (m:B->bool),l) I`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(GEN_REWRITE_RULE I [FINITE_EQ_FINITELY_GENERATED_ALGEBRAIC_EXTENSION]
   (ASSUME `finite_extension (subfield_generated l (m:B->bool),l) I`)) THEN
  REWRITE_TAC[finitely_generated_extension; IMAGE_I] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated l (m:B->bool)`; `l:B ring`]
    SUBFIELD_OF_SEPARABLE_CLOSURE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?n. !y:B. y IN b
              ==> ring_pow l y (ring_char l EXP n y) IN
                  separable_closure (subfield_generated l m,l) I`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l (m:B->bool)`; `l:B ring`;
                   `y:B`] SEPARABLE_ELEMENT_POW_EXISTS) THEN
    ASM_REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED] THEN ANTS_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        REWRITE_RULE[algebraic_extension] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "algebraic_extension"
                         with Failure _ -> false)) THEN
      MATCH_MP_TAC(SET_RULE `!s. s SUBSET t /\ (x:B) IN s ==> x IN t`) THEN
      EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
      REWRITE_TAC[IN_SEPARABLE_CLOSURE] THEN SIMP_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_POW THEN
      MATCH_MP_TAC(SET_RULE `!s. s SUBSET t /\ (x:B) IN s ==> x IN t`) THEN
      EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?N. !y:B. y IN b ==> (n:B->num) y <= N` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`n:B->num`; `b:B->bool`] (prove
     (`!f:(B->num) s. FINITE s ==> ?a. !x. x IN s ==> f(x) <= a`,
      GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      SMT_TAC[LE_CASES; LE_REFL; LE_TRANS]))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x. ring_pow l x (ring_char l EXP N)) (ring_carrier l) SUBSET
    separable_closure (subfield_generated l m,l) (I:B->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
     [SYM(check (fun th -> try
        is_eq(concl th) && rand(concl th) = `l:B ring` &&
        can (find_term (fun t -> t = `b:B->bool`)) (lhand(concl th))
        with Failure _ -> false) th)]) THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`;
                   `\x. ring_pow (l:B ring) x (ring_char l EXP N)`;
                   `ring_carrier(subfield_generated l (m:B->bool)) UNION b`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_FROBENIUS_ITERATE;
                   FIELD_IMP_INTEGRAL_DOMAIN; FIELD_SUBFIELD_GENERATED;
                   UNION_SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IMAGE_UNION; UNION_SUBSET] THEN
    CONJ_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        try lhand(concl th) = `ring_carrier(subfield_generated l (m:B->bool))`
        with Failure _ -> false)) THEN
      ASM_SIMP_TAC[RING_POW_IN_SUBFIELD_GENERATED];
      SUBGOAL_THEN `ring_char(l:B ring) EXP N =
                    ring_char l EXP (n:B->num) y * ring_char l EXP (N - n y)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
          try can (find_term (fun t -> t = `N:num`)) (concl th) &&
              is_forall(concl th) with Failure _ -> false)) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
       [MATCH_MP_TAC(SET_RULE `!s. s SUBSET t /\ (x:B) IN s ==> x IN t`) THEN
        EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_MUL] THEN
      MATCH_MP_TAC IN_SUBRING_POW THEN
      CONJ_TAC THENL [ASM_MESON_TAC[subfield_of]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  (* so l lies in the separable closure *)
  SUBGOAL_THEN
   `ring_carrier l SUBSET
    separable_closure (subfield_generated l (m:B->bool),l) (I:B->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `N:num` o check (fun th ->
      try is_forall(concl th) &&
          fst(dest_var(fst(dest_forall(concl th)))) = "n"
      with Failure _ -> false)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV
      [SYM(AP_TERM `ring_carrier:(B)ring->B->bool` th)]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(subfield_generated l (m:B->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SEPARABLE_EXTENSION_EQ_SEPARABLE_CLOSURE] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[separable_closure; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let FUNCTION_FIELD_SEPARATING_NOT_PTH_POWER = prove
 (`!(k:A ring) (l:B ring) h t0 z.
        perfect_field k /\ prime(ring_char k) /\ field_extension (k,l) h /\
        transcendental_over (k,l) h t0 /\
        finite_extension
         (subfield_generated l (IMAGE h (ring_carrier k) UNION {t0}),l) I /\
        z IN ring_carrier l /\
        ~(?y. y IN ring_carrier l /\ ring_pow l y (ring_char k) = z)
        ==> transcendental_over (k,l) h z /\
            finite_extension
             (subfield_generated l (IMAGE h (ring_carrier k) UNION {z}),l) I /\
            separable_extension
             (subfield_generated l (IMAGE h (ring_carrier k) UNION {z}),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_SUBSET]; ALL_TAC] THEN
  (* l^p is the image of the Frobenius map, so z is not in it *)
  SUBGOAL_THEN
   `~((z:B) IN
      ring_carrier(subfield_generated l
        (IMAGE (\x. ring_pow l x (ring_char(k:A ring))) (ring_carrier l))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l:B ring`;
                   `\x:B. ring_pow (l:B ring) x (ring_char(k:A ring))`;
                   `ring_carrier(l:B ring)`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; SUBFIELD_GENERATED_RING_CARRIER] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_char(l:B ring) = ring_char(k:A ring)`)) THEN
      MATCH_MP_TAC RING_MONOMORPHISM_FROBENIUS THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  (* z is transcendental: else z is separable, so z IN k(z^p) SUBSET l^p *)
  SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) z` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[transcendental_over] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `z:B`]
      PERFECT_FIELD_IMP_SEPARABLE_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~((z:B) IN
        ring_carrier(subfield_generated l
          (IMAGE (\x. ring_pow l x (ring_char(k:A ring))) (ring_carrier l))))`
    THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `!s t. (x:B) IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC
     `ring_carrier(subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION
         {ring_pow l (z:B) (ring_char k)}))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`I:B->B`;
        `subfield_generated l
          (IMAGE (h:A->B) (ring_carrier k) UNION
           {ring_pow l (z:B) (ring_char k)})`;
        `l:B ring`; `z:B`; `1`]
        SEPARABLE_ELEMENT_POW_IN_IMAGE) THEN
      REWRITE_TAC[IMAGE_I; EXP_1; RING_CHAR_SUBFIELD_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SEPARABLE_ELEMENT_INTERMEDIATE THEN
        EXISTS_TAC `h:A->B` THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
        MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
        REWRITE_TAC[UNION_SUBSET; SING_SUBSET; IN_UNION; IN_SING] THEN
        ASM_SIMP_TAC[RING_POW]];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `{z:B}`]
        SUBFIELD_GENERATED_FROBENIUS_IMAGE) THEN
      ASM_REWRITE_TAC[SING_SUBSET; IMAGE_CLAUSES] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      CONJ_TAC THENL [SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_POW]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:B` THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]];
    ALL_TAC] THEN
  (* l is finite over k(z) *)
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {z}),l)
     (I:B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t0:B`; `z:B`]
      FUNCTION_FIELD_FINITE_OVER_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* separable since l = k(z)(l^p), as [l : l^p] = p *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t0:B`]
    EXTENSION_DEGREE_FROBENIUS_IMAGE_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SEPARABLE_EXTENSION_FROBENIUS_GENERATED THEN
  ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l
      (IMAGE (\x. ring_pow l x (ring_char(k:A ring))) (ring_carrier l)))
    SUBSET
    ring_carrier(subfield_generated l
      ((IMAGE (h:A->B) (ring_carrier k) UNION {z}) UNION
       IMAGE (\x. ring_pow l x (ring_char k)) (ring_carrier l)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `IMAGE (\x. ring_pow (l:B ring) x (ring_char(k:A ring))) (ring_carrier l)`;
    `(IMAGE (h:A->B) (ring_carrier k) UNION {z}) UNION
     IMAGE (\x. ring_pow (l:B ring) x (ring_char k)) (ring_carrier l)`;
    `ring_carrier(l:B ring)`] EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!a b. prime(a * b) ==> a = 1 \/ b = 1` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; PRIME_0] THEN
    DISCH_THEN(MP_TAC o SPEC `a:num` o CONJUNCT2 o
      GEN_REWRITE_RULE I [prime]) THEN
    REWRITE_TAC[NUMBER_RULE `(a:num) divides a * b`] THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ARITH_RULE `a = a * 1`] THEN
    ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated l
       (IMAGE (\x. ring_pow l x (ring_char(k:A ring))) (ring_carrier l)),
      subfield_generated l
       ((IMAGE (h:A->B) (ring_carrier k) UNION {z}) UNION
        IMAGE (\x. ring_pow l x (ring_char k)) (ring_carrier l))) I = 1 \/
    extension_degree
     (subfield_generated l
       ((IMAGE h (ring_carrier k) UNION {z}) UNION
        IMAGE (\x. ring_pow l x (ring_char k)) (ring_carrier l)),l) I = 1`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_1; FIELD_EXTENSION_SUBFIELD_GENERATED;
               FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET; IMAGE_I] THEN
  REWRITE_TAC[GSYM SUBFIELD_GENERATED_EQ] THEN
  MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(z:B) IN
    ring_carrier(subfield_generated l
      ((IMAGE (h:A->B) (ring_carrier k) UNION {z}) UNION
       IMAGE (\x. ring_pow l x (ring_char k)) (ring_carrier l)))`
  MP_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    REWRITE_TAC[UNION_SUBSET; SING_SUBSET; IN_UNION; IN_SING] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_POW];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integral closure of k[t] in a function field over a perfect field,    *)
(* for any transcendental t: through a separating p^e-th root of t.          *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL_SEPARABLE_POW = prove
 (`!(k:A ring) (l:B ring) h w n t.
        field_extension (k,l) h /\ transcendental_over (k,l) h w /\
        finite_extension
         (subfield_generated l (IMAGE h (ring_carrier k) UNION {w}),l) I /\
        separable_extension
         (subfield_generated l (IMAGE h (ring_carrier k) UNION {w}),l) I /\
        ~(n = 0) /\ ring_pow l w n = t
        ==> finite_algebra
             (subring_generated l (IMAGE h (ring_carrier k) UNION {t}),
              subring_generated l
               {x | integral_element
                     (subring_generated l (IMAGE h (ring_carrier k) UNION {t}),
                      l) I x})
             I /\
            finite_type_algebra
             (k,subring_generated l
                 {x | integral_element
                       (subring_generated l
                         (IMAGE h (ring_carrier k) UNION {t}),l) I x})
             h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_pow (l:B ring) w n = t`)) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t}),l)
     (I:B->B) /\
    ring_homomorphism
     (subring_generated l (IMAGE h (ring_carrier k) UNION {w}),l) I`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  (* the closure of k[w] *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B`]
    INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* k SUBSET k[t], k SUBSET k[w] and t IN k[w] *)
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) SUBSET
    ring_carrier(subring_generated l (IMAGE h (ring_carrier k) UNION {t})) /\
    IMAGE h (ring_carrier k) SUBSET
    ring_carrier(subring_generated l (IMAGE h (ring_carrier k) UNION {w}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN
    ring_carrier
     (subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {w}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_pow (l:B ring) w n = t`)) THEN
    MATCH_MP_TAC RING_POW_IN_SUBRING_GENERATED THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN
    ring_carrier
     (subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_SING];
    ALL_TAC] THEN
  (* w is integral over k[t], being a root of X^n - t *)
  SUBGOAL_THEN
   `integral_element
     (subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t}),l)
     (I:B->B) w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`;
      `\i:num. if i = 0
               then ring_neg (subring_generated l
                               (IMAGE (h:A->B) (ring_carrier k) UNION {t})) t
               else ring_0 (subring_generated l
                             (IMAGE h (ring_carrier k) UNION {t}))`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_NEG; RING_0];
      ALL_TAC] THEN
    REWRITE_TAC[I_THM; CONJUNCT2 SUBRING_GENERATED] THEN
    SUBGOAL_THEN
     `ring_sum l {i:num | i < n}
        (\i. ring_mul l (if i = 0 then ring_neg l t else ring_0 l)
                        (ring_pow l (w:B) i)) =
      ring_sum l {i:num | i < n}
        (\i. if i = 0 then ring_neg l t else ring_0 l)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN BETA_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[ring_pow] THENL
       [MATCH_MP_TAC RING_MUL_RID THEN ASM_SIMP_TAC[RING_NEG];
        MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[RING_POW]];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LE_1; RING_NEG; RING_ADD_RNEG];
    ALL_TAC] THEN
  (* hence k[w] lies in the integral closure of k[t] *)
  SUBGOAL_THEN
   `ring_carrier
     (subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {w}))
    SUBSET
    {x | integral_element
          (subring_generated l (IMAGE h (ring_carrier k) UNION {t}),l) I x}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    REWRITE_TAC[UNION_SUBSET; SING_SUBSET; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t})`;
      `l:B ring`; `I:B->B`] INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  (* the two integral closures agree *)
  SUBGOAL_THEN
   `{x | integral_element
          (subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t}),l)
          I x} =
    {x | integral_element
          (subring_generated l (IMAGE h (ring_carrier k) UNION {w}),l) I x}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL
       [`subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t})`;
        `l:B ring`; `I:B->B`; `IMAGE (h:A->B) (ring_carrier k) UNION {w}`;
        `x:B`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
      ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED; UNION_SUBSET; SING_SUBSET];
      MATCH_MP_TAC INTEGRAL_CLOSURE_IDEMPOT THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {w})`;
        `l:B ring`; `I:B->B`;
        `{x | integral_element
               (subring_generated l
                 (IMAGE (h:A->B) (ring_carrier k) UNION {t}),l) I x}`;
        `x:B`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
      ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                   INTEGRAL_CLOSURE_SUBRING]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* k[w] is finite over k[t] *)
  SUBGOAL_THEN
   `finite_algebra
     (subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t}),
      subring_generated l (IMAGE h (ring_carrier k) UNION {w})) (I:B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t})`;
      `l:B ring`; `I:B->B`; `{w:B}`]
      FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2; IMAGE_I] THEN
    MATCH_MP_TAC(MESON[]
     `(a:B ring) = b
      ==> finite_algebra (r:B ring,a) (f:B->B) ==> finite_algebra (r,b) f`) THEN
    REWRITE_TAC[SUBRING_GENERATED_UNION_RIGHT] THEN
    SUBGOAL_THEN
     `{w:B} UNION (IMAGE (h:A->B) (ring_carrier k) UNION {t}) =
      t INSERT (IMAGE h (ring_carrier k) UNION {w})`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_INSERT] THEN
    ASM_SIMP_TAC[SET_RULE `(x:B) IN s ==> x INSERT s = s`;
                 SUBRING_GENERATED_BY_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t})`;
    `subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {w})`;
    `subring_generated l
      {x | integral_element
            (subring_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {w}),
             l) I x}`;
    `I:B->B`; `I:B->B`] FINITE_ALGEBRA_TRANS) THEN
  ASM_REWRITE_TAC[I_O_ID]);;

let INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL = prove
 (`!(k:A ring) (l:B ring) h t.
        perfect_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h t /\
        finite_extension
         (subfield_generated l (IMAGE h (ring_carrier k) UNION {t}),l) I
        ==> finite_algebra
             (subring_generated l (IMAGE h (ring_carrier k) UNION {t}),
              subring_generated l
               {x | integral_element
                     (subring_generated l (IMAGE h (ring_carrier k) UNION {t}),
                      l) I x})
             I /\
            finite_type_algebra
             (k,subring_generated l
                 {x | integral_element
                       (subring_generated l
                         (IMAGE h (ring_carrier k) UNION {t}),l) I x})
             h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL_SEPARABLE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  (* char p: a p^e-th root w of t that is not a p-th power, taking *)
  (* [l : k(w)] least                                              *)
  SUBGOAL_THEN
   `?w e. (w:B) IN ring_carrier l /\
          ring_pow l w (ring_char(k:A ring) EXP e) = t /\
          ~(?y. y IN ring_carrier l /\ ring_pow l y (ring_char k) = w)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `?d w e. (w:B) IN ring_carrier l /\
              ring_pow l w (ring_char(k:A ring) EXP e) = t /\
              extension_degree
               (subfield_generated l
                 (IMAGE (h:A->B) (ring_carrier k) UNION {w}),l) I = d`
    MP_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`extension_degree
          (subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {t}),
           l) (I:B->B)`; `t:B`; `0`] THEN
      ASM_SIMP_TAC[EXP; RING_POW_1];
      GEN_REWRITE_TAC LAND_CONV [num_WOP]] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `w:B` (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC))
     ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`w:B`; `e:num`] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_pow l (y:B) (ring_char(k:A ring) EXP (SUC e)) = t`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[EXP; GSYM RING_POW_POW]; ALL_TAC] THEN
    (* y and w are transcendental, since t is *)
    SUBGOAL_THEN
     `transcendental_over (k,l) (h:A->B) y /\
      transcendental_over (k,l) (h:A->B) w`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[transcendental_over] THEN CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `transcendental_over (k,l) (h:A->B) t` THEN
      REWRITE_TAC[transcendental_over] THEN ASM_SMT_TAC[ALGEBRAIC_OVER_POW];
      ALL_TAC] THEN
    (* [l : k(w)] = p [l : k(y)] *)
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `y:B`]
      FUNCTION_FIELD_FINITE_OVER_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`]
      EXTENSION_DEGREE_SUBFIELD_FROBENIUS_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_carrier
       (subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {w}))
      SUBSET
      ring_carrier
       (subfield_generated l (IMAGE h (ring_carrier k) UNION {y}))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET; SING_SUBSET] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          concl th = `ring_pow (l:B ring) y (ring_char(k:A ring)) = w`)) THEN
        MATCH_MP_TAC RING_POW_IN_SUBFIELD_GENERATED THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
        ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET; IN_UNION; IN_SING]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `IMAGE (h:A->B) (ring_carrier k) UNION {w}`;
      `IMAGE (h:A->B) (ring_carrier k) UNION {y}`; `ring_carrier(l:B ring)`]
      EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER;
                    RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `extension_degree
       (subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {y}),l)
       (I:B->B)`) THEN
    MATCH_MP_TAC(TAUT `a /\ b ==> (a ==> ~b) ==> F`) THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `~(extension_degree
           (subfield_generated l (IMAGE (h:A->B) (ring_carrier k) UNION {y}),
            l) (I:B->B) = 0)`
      MP_TAC THENL
       [ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0; FIELD_EXTENSION_SUBFIELD_GENERATED];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `d:num`)) THEN
      SPEC_TAC(`extension_degree
                 (subfield_generated l
                   (IMAGE (h:A->B) (ring_carrier k) UNION {y}),l) (I:B->B)`,
               `m:num`) THEN
      SPEC_TAC(`ring_char(k:A ring)`,`p:num`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m = 1 * m`] THEN
      ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`y:B`; `SUC e`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B`]
    FUNCTION_FIELD_SEPARATING_NOT_PTH_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_CLOSURE_FINITE_TRANSCENDENTAL_SEPARABLE_POW THEN
  MAP_EVERY EXISTS_TAC [`w:B`; `ring_char(k:A ring) EXP e`] THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ]);;
