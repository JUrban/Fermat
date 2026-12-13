(* ========================================================================= *)
(* Galois representations of elliptic curves over Q: the forms R0-R7 below,  *)
(* in the Q-bar setting.                                                     *)
(*                                                                           *)
(* E has rational coefficients a1..a6, h : Q -> k embeds Q into a field k    *)
(* of characteristic 0, Ek = (k,h a1,...,h a6), and the Galois group is      *)
(* galois_group(k0,k) I for the prime field k0 = subfield_generated k        *)
(* {}.                                                                       *)
(*                                                                           *)
(*   R0: RATIONAL_FIELD_EMBEDDING_CHAR_0, RATIONAL_FIELD_HOMOMORPHISM_UNIQUE *)
(*   (on the rationals), RATIONAL_FIELD_HOMOMORPHISM_IMAGE (the prime        *)
(*   field); GALOIS_GROUP_RATIONAL: galois_group(rational_field,k) h =       *)
(*   galois_group(k0,k) I, which turns the general theorems at               *)
(*   (rational_field,k,h) into the *_RATIONAL forms                          *)
(*   R1, R3: Galois automorphisms permute E[n]; changes of variables         *)
(*   commute with the Galois action and give equal matrices                  *)
(*   (EC_GALOIS_REP_COV, EC_TATE_REP_COV); two Tate bases give equivalent    *)
(*   l-adic representations (EC_TATE_REP_EQUIV)                              *)
(*   R5: good primes through integral models,                                *)
(*   q = 2 included, and with ec_good_at; a_q does not depend on the good    *)
(*   model, at every prime (EC_TRACE_MODEL_INVARIANT)                        *)
(*   R6: the l-adic residual (EC_TATE_REP_RESIDUAL) and characteristic       *)
(*   polynomials X^2 - a_q X + q at Frobenius                                *)
(*   R7: ec_galois_unramified_at and ec_galois_irreducible                   *)
(*   with their bridges to                                                   *)
(*   galrep, and det = -1, trace = 0 for an involution that inverts the      *)
(*   roots of unity (EC_GALOIS_REP_INVOLUTION)                               *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectaterep.ml";;
needs "Elliptic/tate.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecgalq_iface = !the_interface;;
let ellport_ecgalq_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The predicates on the Galois action on E[n].                              *)
(* ------------------------------------------------------------------------- *)

let ec_galois_unramified_at = new_definition
 `ec_galois_unramified_at (k:A ring,l:B ring) (h:A->B)
                          (f:B ring,a1,a2,a3,a4,a6) n q <=>
        !v m g R. valuation_lies_over l (v,m) q /\
                  g IN group_carrier
                        (inertia_group(k,l) h (subring_generated l v) m) /\
                  R IN ec_tors (f,a1,a2,a3,a4,a6) n
                  ==> ec_map g R = R`;;

let ec_galois_irreducible = new_definition
 `ec_galois_irreducible (k:A ring,l:B ring) (h:A->B)
                        (f:B ring,a1,a2,a3,a4,a6) n <=>
        ~(ec_tors (f,a1,a2,a3,a4,a6) n = {NONE}) /\
        !s. s subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
            s SUBSET ec_tors (f,a1,a2,a3,a4,a6) n /\
            (!g R. g IN group_carrier(galois_group(k,l) h) /\ R IN s
                   ==> ec_map g R IN s)
            ==> s = {NONE} \/ s = ec_tors (f,a1,a2,a3,a4,a6) n`;;

(* ------------------------------------------------------------------------- *)
(* R0, the Galois group over Q, and the global properties over Q.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* R0: ring homomorphisms from Q. Any one is determined on the rationals     *)
(* (h(m/n) = h(m) / h(n)); into a field it forces characteristic 0, is a     *)
(* monomorphism and has image the prime subfield; one exists into every      *)
(* field of characteristic 0 (Q is the prime subfield of the reals). So the  *)
(* Galois group over Q is the Galois group over the prime subfield.          *)
(* ------------------------------------------------------------------------- *)

let QGA_RATIONAL_FIELD_HOMOMORPHISM_FRAC = prove
 (`!(k:A ring) h.
        ring_homomorphism(rational_field,k) h
        ==> !m n. ~(n = &0)
                  ==> h(real_of_int m / real_of_int n) =
                      ring_div k (ring_of_int k m) (ring_of_int k n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `real_of_int m / real_of_int n =
    ring_div rational_field (ring_of_int rational_field m)
     (ring_of_int rational_field n) /\
    ring_unit rational_field (ring_of_int rational_field n)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RING_OF_INT] THEN
    REWRITE_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_REAL_OF_INT] THEN
    ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_div] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_MUL th) o
      lhand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_OF_INT] THEN MATCH_MP_TAC RING_INV THEN
    REWRITE_TAC[RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]));;

let RATIONAL_FIELD_HOMOMORPHISM_UNIQUE = prove
 (`!(k:A ring) h h'.
        ring_homomorphism(rational_field,k) h /\
        ring_homomorphism(rational_field,k) h'
        ==> !x. rational x ==> h x = h' x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RATIONAL_INT_FRAC; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `m:int`; `n:int`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h':real->A`]
    QGA_RATIONAL_FIELD_HOMOMORPHISM_FRAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    QGA_RATIONAL_FIELD_HOMOMORPHISM_FRAC) THEN
  ASM_SIMP_TAC[]);;

let RATIONAL_FIELD_HOMOMORPHISM_IMAGE = prove
 (`!(k:A ring) h.
        field k /\ ring_homomorphism(rational_field,k) h
        ==> ring_char k = 0 /\
            ring_monomorphism(rational_field,k) h /\
            (!m. h(real_of_int m) = ring_of_int k m) /\
            IMAGE h {x | rational x} =
            ring_carrier(subfield_generated k {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(rational_field,k) (h:real->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[RING_CHAR_RATIONAL_FIELD] THEN MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM RATIONAL_FIELD_OF_INT] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT);
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP QGA_RATIONAL_FIELD_HOMOMORPHISM_FRAC) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; RATIONAL_INT_FRAC] THEN
  MESON_TAC[]);;

let RATIONAL_FIELD_EMBEDDING_CHAR_0 = prove
 (`!k:A ring.
        field k /\ ring_char k = 0
        ==> ?h. ring_monomorphism(rational_field,k) h /\
                !m. h(real_of_int m) = ring_of_int k m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?h:real->A. ring_homomorphism(rational_field,k) h`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
    MATCH_MP_TAC PRIME_SUBFIELD_HOMOMORPHISM_EXISTS THEN
    ASM_REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:real->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
      RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[]]);;

let GALOIS_GROUP_RATIONAL = prove
 (`!(k:A ring) h.
        field k /\ ring_homomorphism(rational_field,k) h
        ==> galois_group(rational_field,k) h =
            galois_group(subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  SIMP_TAC[IMAGE_I; RATIONAL_FIELD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Every element of the Galois group maps E[n] onto itself (its inverse is   *)
(* in the group too), and acts on the n-th roots of unity of l as the power  *)
(* det rho_{E,n}(g).                                                         *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_GROUP_EC_MAP_TORS = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> IMAGE (ec_map g) (ec_tors (l,h a1,h a2,h a3,h a4,h a6) n) =
            ec_tors (l,h a1,h a2,h a3,h a4,h a6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `inverse(g:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
    g o inverse g = I`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `g:B->B`]
      GROUP_MUL_RINV) THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `g:B->B`]
      GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `inverse g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `n:num` o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o SPEC `n:num` o CONJUNCT2) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `R:(B#B)option` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `ec_map (inverse g:B->B) R` THEN
  ASM_SIMP_TAC[EC_MAP_COMPOSE; GRA_EC_MAP_I]);;

let EC_GALOIS_REP_DET_ROOT_OF_UNITY = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n P Q g z.
        field k /\ algebraically_closed_field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~(n = 0) /\ ~(ring_char l divides n) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        g IN group_carrier(galois_group(k,l) h) /\
        z IN ring_carrier l /\ ring_pow l z n = ring_1 l
        ==> g z =
            ring_pow l z
             (num_of_int
               (ring_matrix_det (integer_mod_ring n)
                 (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `n:num`; `P:(B#B)option`; `Q:(B#B)option`;
                 `g:B->B`] EC_GALOIS_REP_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_automorphism l (g:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `n:num`; `w:B`; `g:B->B`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
               ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The global properties of rho_{E,n} and rho_{E,p^infinity} for E over Q:   *)
(* the general theorems at (rational_field,k,h), with the Galois group over  *)
(* Q replaced by the Galois group over the prime subfield. The predicates    *)
(* depend on the base only through the Galois group.                         *)
(* ------------------------------------------------------------------------- *)

let QGA_GALOIS_REP_BASE_EQ = prove
 (`!(k:A ring) (k':C ring) (l:B ring) (h:A->B) (h':C->B).
        galois_group(k,l) h = galois_group(k',l) h'
        ==> (!(H:D group) r.
                galois_rep_finite_level (k,l) h H r <=>
                galois_rep_finite_level (k',l) h' H r) /\
            (!(a:R ring) (r:(B->B)->R^N^N).
                residual_galois_rep (k,l) h a r <=>
                residual_galois_rep (k',l) h' a r) /\
            (!(a:R ring) j (r:(B->B)->R^N^N).
                galois_rep_adic (k,l) h a j r <=>
                galois_rep_adic (k',l) h' a j r) /\
            (!(a:R ring) (r1:(B->B)->R^N^N) r2.
                galois_rep_equiv (k,l) h a r1 r2 <=>
                galois_rep_equiv (k',l) h' a r1 r2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[galois_rep_finite_level; residual_galois_rep;
                  galois_rep_adic; galois_rep_adic_continuous;
                  galois_rep_equiv]);;

let QGA_RATIONAL_CURVE = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> field rational_field /\
            a1 IN ring_carrier rational_field /\
            a2 IN ring_carrier rational_field /\
            a3 IN ring_carrier rational_field /\
            a4 IN ring_carrier rational_field /\
            a6 IN ring_carrier rational_field /\
            ~(ec_disc(rational_field,a1,a2,a3,a4,a6) =
              ring_0 rational_field)`,
  SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES]);;

let EC_GALOIS_REP_HOMOMORPHISM_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 n P Q.
        field k /\ ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ~(n = 0) /\ ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) n (P,Q)
        ==> group_homomorphism
             (galois_group(subfield_generated k {},k) I,
              general_linear_group(integer_mod_ring n))
             (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q)) /\
            galois_rep_finite_level (subfield_generated k {},k) I
             (general_linear_group(integer_mod_ring n))
             (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM th; GSYM(MATCH_MP QGA_GALOIS_REP_BASE_EQ th)]) THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    QGA_RATIONAL_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`]
    EC_GALOIS_REP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`]
    EC_GALOIS_REP_FINITE_LEVEL) THEN
  ASM_SIMP_TAC[]);;

let EC_GALOIS_REP_RESIDUAL_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime p /\ ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> residual_galois_rep (subfield_generated k {},k) I
             (integer_mod_ring p)
             (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP QGA_GALOIS_REP_BASE_EQ th)]) THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    QGA_RATIONAL_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `p:num`;
                 `P:(A#A)option`; `Q:(A#A)option`]
    EC_GALOIS_REP_RESIDUAL) THEN
  ASM_SIMP_TAC[]);;

let EC_GALOIS_REP_DET_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 n P Q g.
        algebraically_closed_field k /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ~(n = 0) /\ ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ring_matrix_det (integer_mod_ring n)
              (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) g) =
            cyclotomic_character k n g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    QGA_RATIONAL_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`; `g:A->A`]
    EC_GALOIS_REP_DET) THEN
  ASM_SIMP_TAC[]);;

let EC_GALOIS_REP_EQUIV_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 n P Q P' Q'.
        field k /\ ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ~(n = 0) /\ ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) n (P',Q')
        ==> galois_rep_equiv (subfield_generated k {},k) I
             (integer_mod_ring n)
             (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q))
             (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P',Q'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP QGA_GALOIS_REP_BASE_EQ th)]) THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    QGA_RATIONAL_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`; `P':(A#A)option`;
                 `Q':(A#A)option`]
    EC_GALOIS_REP_EQUIV) THEN
  ASM_SIMP_TAC[]);;

let EC_TATE_REP_ADIC_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime p /\ ec_tate_bases (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> galois_rep_adic (subfield_generated k {},k) I
             (padic_integer_ring p)
             (ideal_generated (padic_integer_ring p)
                {padic_integer_map p (&p)})
             (ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP QGA_GALOIS_REP_BASE_EQ th)]) THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    QGA_RATIONAL_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `p:num`;
                 `P:num->(A#A)option`; `Q:num->(A#A)option`]
    EC_TATE_REP_ADIC) THEN
  ASM_SIMP_TAC[]);;

let EC_TATE_REP_DET_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 p P Q g.
        algebraically_closed_field k /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime p /\ ec_tate_bases (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ring_matrix_det (padic_integer_ring p)
              (ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) g) =
            ladic_cyclotomic_character k p g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    QGA_RATIONAL_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `p:num`;
                 `P:num->(A#A)option`; `Q:num->(A#A)option`; `g:A->A`]
    EC_TATE_REP_DET) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables and changes of basis.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1. A change of variables over k, carried to l by h: the facts about  *)
(* the transformed coefficients, E[n] onto E'[n] on all points of the        *)
(* curve, and commutation with the Galois action.                            *)
(* ------------------------------------------------------------------------- *)

let QGB_COV_SETTING = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
            b3 IN ring_carrier k /\ b4 IN ring_carrier k /\
            b6 IN ring_carrier k /\
            h a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
            h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
            h a6 IN ring_carrier l /\
            h b1 IN ring_carrier l /\ h b2 IN ring_carrier l /\
            h b3 IN ring_carrier l /\ h b4 IN ring_carrier l /\
            h b6 IN ring_carrier l /\
            h u IN ring_carrier l /\ h r IN ring_carrier l /\
            h s IN ring_carrier l /\ h t IN ring_carrier l /\
            ~(h u = ring_0 l) /\
            ec_cov(l,h a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t) =
            (l,h b1,h b2,h b3,h b4,h b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
    b4 IN ring_carrier k /\ (b6:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_COEFFS) THEN
    ASM_REWRITE_TAC[IN_EC_COVS; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov(l,(h:A->B) a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t) =
    (l,h b1,h b2,h b3,h b4,h b6)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6:A)` THEN
    REWRITE_TAC[ec_cov; PAIR_EQ] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th))))) THEN
    FIND_ASSUM (fun fth -> FIND_ASSUM (fun hth ->
      CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth)))
      `ring_homomorphism(k,l) (h:A->B)`) `field(k:A ring)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:A`]
    RING_MONOMORPHISM_EQ_0) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP (REWRITE_RULE[IMP_CONJ]
      RING_HOMOMORPHISM_IN_CARRIER) th]));;

let QGB_EC_COV_TORS = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\ s IN ring_carrier f /\
        t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6)
        ==> IMAGE (ec_cov_point f (u,r,s,t)) (ec_tors(f,a1,a2,a3,a4,a6) n) =
            ec_tors(f,b1,b2,b3,b4,b6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
    b4 IN ring_carrier f /\ (b6:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_COEFFS) THEN
    ASM_REWRITE_TAC[IN_EC_COVS; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:(A#A)option.
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_curve(f,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p) /\
            ec_cov_point f (u,r,s,t)
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n) =
            group_pow (ec_group(f,b1,b2,b3,b4,b6))
              (ec_cov_point f (u,r,s,t) p) n`
  (LABEL_TAC "pow") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SSA_EC_COV_GROUP_POW THEN
    ASM_REWRITE_TAC[IN_EC_COVS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(A#A)option.
        ec_curve(f,b1,b2,b3,b4,b6) q
        ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                ec_cov_point f (u,r,s,t) p = q`
  (LABEL_TAC "onto") THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `NONE:(A#A)option` THEN
      REWRITE_TAC[ec_curve; ec_cov_point];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    EXISTS_TAC `ec_uncov_point f (u,r,s,t) (SOME(x:A,y))` THEN
    MP_TAC(ISPECL [`f:A ring`; `u:A`; `r:A`; `s:A`; `t:A`; `x:A`; `y:A`]
      EC_COV_UNCOV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1 th] THEN MP_TAC(CONJUNCT1 th)) THEN
    REWRITE_TAC[ec_uncov_point] THEN DISCH_TAC THEN
    W(fun (asl,w) ->
      let x0,y0 = dest_pair(rand(rand w)) in
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `u:A`; `r:A`; `s:A`; `t:A`; x0; y0] EC_COV_CURVE_EQ)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:(A#A)option. ec_cov_point f (u,r,s,t) z = NONE <=> z = NONE`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
                option_DISTINCT];
    ALL_TAC] THEN
  REWRITE_TAC[ec_tors] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `q:(A#A)option` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "pow" (MP_TAC o SPEC `p:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[ec_cov_point];
    STRIP_TAC THEN
    REMOVE_THEN "onto" (MP_TAC o SPEC `q:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "pow" (MP_TAC o SPEC `p:(A#A)option`) THEN
    ASM_REWRITE_TAC[]]);;

let QGB_COV_POINT_GALOIS = prove
 (`!(k:A ring) (l:B ring) h u r s t g c1 c2 c3 c4 c6 R.
        field l /\ ring_homomorphism(k,l) h /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\
        g IN group_carrier(galois_group(k,l) h) /\
        ec_curve(l,c1,c2,c3,c4,c6) R
        ==> ec_cov_point l (h u,h r,h s,h t) (ec_map g R) =
            ec_map g (ec_cov_point l (h u,h r,h s,h t) R)`,
  REPLICATE_TAC 13 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point; ec_map;
              ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (g:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) u IN ring_carrier l /\ h r IN ring_carrier l /\
    h s IN ring_carrier l /\ h t IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:B->B) ((h:A->B) u) = h u /\ g (h r) = h r /\ g (h s) = h s /\
    g (h t) = h t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_FIXES]; ALL_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  FIND_ASSUM (fun fth -> FIND_ASSUM (fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth)))
    `ring_homomorphism(l,l) (g:B->B)`) `field(l:B ring)` THEN
  ASM_REWRITE_TAC[]);;

let EC_COV_GALOIS_EQUIVARIANT = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t n.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> group_isomorphism
             (ec_group(l,h a1,h a2,h a3,h a4,h a6),
              ec_group(l,h b1,h b2,h b3,h b4,h b6))
             (ec_cov_point l (h u,h r,h s,h t)) /\
            IMAGE (ec_cov_point l (h u,h r,h s,h t))
                  (ec_tors (l,h a1,h a2,h a3,h a4,h a6) n) =
            ec_tors (l,h b1,h b2,h b3,h b4,h b6) n /\
            !g R. g IN group_carrier(galois_group(k,l) h) /\
                  ec_curve (l,h a1,h a2,h a3,h a4,h a6) R
                  ==> ec_cov_point l (h u,h r,h s,h t) (ec_map g R) =
                      ec_map g (ec_cov_point l (h u,h r,h s,h t) R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] QGB_COV_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `(h:A->B) u`; `(h:A->B) r`;
                   `(h:A->B) s`; `(h:A->B) t`] EC_COV_GROUP_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC QGB_EC_COV_TORS THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:B->B`; `R:(B#B)option`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:A`; `r:A`; `s:A`;
                   `t:A`; `g:B->B`; `(h:A->B) a1`; `(h:A->B) a2`;
                   `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`;
                   `R:(B#B)option`] QGB_COV_POINT_GALOIS) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2. A group isomorphism between the groups of two nonsingular         *)
(* curves carries bases of E[n] to bases of E'[n] and coordinates to the     *)
(* same coordinates; so the change of variables gives the same matrices.     *)
(* ------------------------------------------------------------------------- *)

let QGB_GROUP_ISO_COMB = prove
 (`!G H (m:A->B) P Q R.
        group_isomorphism(G,H) m /\
        P IN group_carrier G /\ Q IN group_carrier G /\ R IN group_carrier G
        ==> !i j. m R = group_mul H (group_pow H (m P) i)
                                    (group_pow H (m Q) j) <=>
                  R = group_mul G (group_pow G P i) (group_pow G Q j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `group_mul H (group_pow H ((m:A->B) P) i) (group_pow H (m Q) j) =
    m(group_mul G (group_pow G P i) (group_pow G Q j))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GROUP_POW; MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_POW th]);
    EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]]);;

let QGB_GROUP_ISO_TORSION = prove
 (`!G H (m:A->B) R n.
        group_isomorphism(G,H) m /\ R IN group_carrier G
        ==> m R IN group_carrier H /\
            (group_pow H (m R) n = group_id H <=>
             group_pow G R n = group_id G)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (LABEL_TAC "inj"))) ASSUME_TAC) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "inj" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_ID]);;

let QGB_BASIS_ISO_ABS = prove
 (`!G H (m:A->B) n P Q.
        group_isomorphism(G,H) m /\
        P IN group_carrier G /\ group_pow G P n = group_id G /\
        Q IN group_carrier G /\ group_pow G Q n = group_id G /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> ?!c. FST c < n /\ SND c < n /\
                      R = group_mul G (group_pow G P (FST c))
                                      (group_pow G Q (SND c)))
        ==> (m P IN group_carrier H /\
             group_pow H (m P) n = group_id H) /\
            (m Q IN group_carrier H /\
             group_pow H (m Q) n = group_id H) /\
            (!R. R IN group_carrier H /\ group_pow H R n = group_id H
                 ==> ?!c. FST c < n /\ SND c < n /\
                          R = group_mul H (group_pow H (m P) (FST c))
                                          (group_pow H (m Q) (SND c))) /\
            (!R. R IN group_carrier G
                 ==> !c. (FST c < n /\ SND c < n /\
                          m R = group_mul H (group_pow H (m P) (FST c))
                                            (group_pow H (m Q) (SND c))) <=>
                         (FST c < n /\ SND c < n /\
                          R = group_mul G (group_pow G P (FST c))
                                          (group_pow G Q (SND c))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "un")))))) THEN
  SUBGOAL_THEN
   `!R. R IN group_carrier G
        ==> !c. (FST c < n /\ SND c < n /\
                 (m:A->B) R = group_mul H (group_pow H (m P) (FST c))
                                          (group_pow H (m Q) (SND c))) <=>
                (FST c < n /\ SND c < n /\
                 R = group_mul G (group_pow G P (FST c))
                                 (group_pow G Q (SND c)))`
  (LABEL_TAC "iff") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `H:B group`; `m:A->B`; `P:A`; `Q:A`; `R:A`]
      QGB_GROUP_ISO_COMB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `m:A->B`; `P:A`; `n:num`]
    QGB_GROUP_ISO_TORSION) THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `m:A->B`; `Q:A`; `n:num`]
    QGB_GROUP_ISO_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `R':B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?R. R IN group_carrier G /\ (m:A->B) R = R'`
  (X_CHOOSE_THEN `R:A` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
  THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    UNDISCH_TAC `(R':B) IN group_carrier H` THEN SET_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "iff" (MP_TAC o SPEC `R:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `m:A->B`; `R:A`; `n:num`]
    QGB_GROUP_ISO_TORSION) THEN
  ASM_SIMP_TAC[]);;

let QGB_EC_BASIS_ISO = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (f':B ring) b1 b2 b3 b4 b6 m n P Q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        field f' /\
        b1 IN ring_carrier f' /\ b2 IN ring_carrier f' /\
        b3 IN ring_carrier f' /\ b4 IN ring_carrier f' /\
        b6 IN ring_carrier f' /\
        ~(ec_disc(f',b1,b2,b3,b4,b6) = ring_0 f') /\
        group_isomorphism
         (ec_group(f,a1,a2,a3,a4,a6),ec_group(f',b1,b2,b3,b4,b6)) m /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
        ==> ec_torsion_basis (f',b1,b2,b3,b4,b6) n (m P,m Q) /\
            !R. R IN ec_tors (f,a1,a2,a3,a4,a6) n
                ==> ec_torsion_coords (f',b1,b2,b3,b4,b6) n (m P,m Q) (m R) =
                    ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORS_GROUP_POW) THEN
  MP_TAC(ISPECL [`f':B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`] EC_TORS_GROUP_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "tb") THEN DISCH_THEN(LABEL_TAC "ta") THEN
  UNDISCH_TAC
   `ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P:(A#A)option,Q)` THEN
  REWRITE_TAC[ec_torsion_basis] THEN
  USE_THEN "ta" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "tb" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_group(f':B ring,b1,b2,b3,b4,b6)`;
                 `m:(A#A)option->(B#B)option`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`] QGB_BASIS_ISO_ABS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iff")))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN
  REWRITE_TAC[ec_torsion_coords] THEN AP_TERM_TAC THEN ABS_TAC THEN
  REMOVE_THEN "iff" (MP_TAC o SPEC `R:(A#A)option`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let EC_GALOIS_REP_COV = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t n P Q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        ~(n = 0) /\ ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
        ==> ec_torsion_basis (l,h b1,h b2,h b3,h b4,h b6) n
             (ec_cov_point l (h u,h r,h s,h t) P,
              ec_cov_point l (h u,h r,h s,h t) Q) /\
            !g. g IN group_carrier(galois_group(k,l) h)
                ==> ec_galois_rep (l,h b1,h b2,h b3,h b4,h b6) n
                     (ec_cov_point l (h u,h r,h s,h t) P,
                      ec_cov_point l (h u,h r,h s,h t) Q) g =
                    ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] QGB_COV_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `n:num`]
    EC_COV_GALOIS_EQUIVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "eqv"))) THEN
  SUBGOAL_THEN `~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0(k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`;
                   `b4:A`; `b6:A`] EC_COV_DISC_NZ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b1:A`; `b2:A`; `b3:A`;
                 `b4:A`; `b6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `l:B ring`; `(h:A->B) b1`;
                 `(h:A->B) b2`; `(h:A->B) b3`; `(h:A->B) b4`; `(h:A->B) b6`;
                 `ec_cov_point l ((h:A->B) u,h r,h s,h t)`; `n:num`;
                 `P:(B#B)option`; `Q:(B#B)option`] QGB_EC_BASIS_ISO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "crd")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_torsion_basis] o check (fun th ->
    concl th = `ec_torsion_basis (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
                                 (P,Q)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `ec_curve(l,(h:A->B) a1,h a2,h a3,h a4,h a6) P /\
    ec_curve(l,(h:A->B) a1,h a2,h a3,h a4,h a6) Q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(P:(B#B)option) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n` THEN
    UNDISCH_TAC
     `(Q:(B#B)option) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_galois_rep] THEN
  SUBGOAL_THEN
   `ec_map (g:B->B) (ec_cov_point l ((h:A->B) u,h r,h s,h t) P) =
    ec_cov_point l (h u,h r,h s,h t) (ec_map g P) /\
    ec_map (g:B->B) (ec_cov_point l ((h:A->B) u,h r,h s,h t) Q) =
    ec_cov_point l (h u,h r,h s,h t) (ec_map g Q)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "eqv" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "eqv" (K ALL_TAC) THEN
  USE_THEN "crd" (MP_TAC o SPEC `ec_map (g:B->B) P`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "crd" (MP_TAC o SPEC `ec_map (g:B->B) Q`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

let EC_GALOIS_REP_COV_EQUIV = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t n
   P Q P' Q'.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        ~(n = 0) /\ ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        ec_torsion_basis (l,h b1,h b2,h b3,h b4,h b6) n (P',Q')
        ==> galois_rep_equiv (k,l) h (integer_mod_ring n)
             (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q))
             (ec_galois_rep (l,h b1,h b2,h b3,h b4,h b6) n (P',Q'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `n:num`; `P:(B#B)option`;
                 `Q:(B#B)option`] EC_GALOIS_REP_COV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] QGB_COV_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0(k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`;
                   `b4:A`; `b6:A`] EC_COV_DISC_NZ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b1:A`; `b2:A`; `b3:A`;
                 `b4:A`; `b6:A`; `n:num`;
                 `ec_cov_point l ((h:A->B) u,h r,h s,h t) P`;
                 `ec_cov_point l ((h:A->B) u,h r,h s,h t) Q`;
                 `P':(B#B)option`; `Q':(B#B)option`] EC_GALOIS_REP_EQUIV) THEN
  ASM_REWRITE_TAC[galois_rep_equiv] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:int^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  REMOVE_THEN "eq" (MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 3. The change of variables carries systems of Tate bases to          *)
(* systems of Tate bases with the same l-adic matrices.                      *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_COV = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t p P Q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        prime p /\ ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> ec_tate_bases (l,h b1,h b2,h b3,h b4,h b6) p
             (ec_cov_point l (h u,h r,h s,h t) o P,
              ec_cov_point l (h u,h r,h s,h t) o Q) /\
            !g. g IN group_carrier(galois_group(k,l) h)
                ==> ec_tate_rep (l,h b1,h b2,h b3,h b4,h b6) p
                     (ec_cov_point l (h u,h r,h s,h t) o P,
                      ec_cov_point l (h u,h r,h s,h t) o Q) g =
                    ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] QGB_COV_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `0`]
    EC_COV_GALOIS_EQUIVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bas") (LABEL_TAC "pw")) THEN
  SUBGOAL_THEN
   `!m. ec_torsion_basis (l,(h:A->B) b1,h b2,h b3,h b4,h b6) (p EXP m)
         (ec_cov_point l (h u,h r,h s,h t) ((P:num->(B#B)option) m),
          ec_cov_point l (h u,h r,h s,h t) ((Q:num->(B#B)option) m)) /\
        !g. g IN group_carrier(galois_group(k:A ring,l) h)
            ==> ec_galois_rep (l,h b1,h b2,h b3,h b4,h b6) (p EXP m)
                 (ec_cov_point l (h u,h r,h s,h t) (P m),
                  ec_cov_point l (h u,h r,h s,h t) (Q m)) g =
                ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                 (P m,Q m) g`
  (LABEL_TAC "lev") THENL
   [X_GEN_TAC `m:num` THEN MATCH_MP_TAC EC_GALOIS_REP_COV THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[ec_tate_bases; ec_tate_rep; o_THM] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "lev" (fun th -> REWRITE_TAC[th]);
    X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `p EXP SUC m`;
                   `(P:num->(B#B)option) (SUC m)`;
                   `(Q:num->(B#B)option) (SUC m)`] GRC_BASIS_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "pw" (MP_TAC o SPEC `m:num`) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]);
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    REMOVE_THEN "lev" (fun th -> ASM_SIMP_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Part 4. Two systems of Tate bases give conjugate representations over    *)
(* Z_p. The matrices C_m of the coordinates of P m, Q m in the basis P'     *)
(* m, Q' m are compatible, invertible (inverse D_m, the coordinates of P'   *)
(* m, Q' m in P m, Q m) and intertwine the levels; their Z_p lift           *)
(* conjugates the l-adic representations.                                   *)
(* ------------------------------------------------------------------------- *)

let QGB_ZP_EQUIV_CORE = prove
 (`!p (C:num->int^2^2) (D:num->int^2^2) s
    (r1:K->(num->int->bool)^2^2) r2.
        (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (C(SUC m))$i$j rem &(p EXP m) = (C m)$i$j) /\
        (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (D(SUC m))$i$j rem &(p EXP m) = (D m)$i$j) /\
        (!m. ring_matrix_mul (integer_mod_ring (p EXP m)) (C m) (D m) =
             ring_matrix_1 (integer_mod_ring (p EXP m))) /\
        (!g. g IN s
             ==> ?(A:num->int^2^2) (B:num->int^2^2).
                   (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                            ==> (A(SUC m))$i$j rem &(p EXP m) = (A m)$i$j) /\
                   (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                            ==> (B(SUC m))$i$j rem &(p EXP m) = (B m)$i$j) /\
                   r1 g =
                   (lambda i j. \m.
                      ring_coset integer_ring
                       (ideal_pow integer_ring
                         (ideal_generated integer_ring {&p}) m)
                       ((A m)$i$j)) /\
                   r2 g =
                   (lambda i j. \m.
                      ring_coset integer_ring
                       (ideal_pow integer_ring
                         (ideal_generated integer_ring {&p}) m)
                       ((B m)$i$j)) /\
                   !m. ring_matrix_mul (integer_mod_ring (p EXP m))
                         (C m) (A m) =
                       ring_matrix_mul (integer_mod_ring (p EXP m))
                         (B m) (C m))
        ==> ?c. c IN
                group_carrier(general_linear_group(padic_integer_ring p)) /\
                !g. g IN s
                    ==> ring_matrix_mul (padic_integer_ring p) c (r1 g) =
                        ring_matrix_mul (padic_integer_ring p) (r2 g) c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g")))) THEN
  EXISTS_TAC
   `(lambda i j. \m. ring_coset integer_ring
       (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
       (((C:num->int^2^2) m)$i$j)):(num->int->bool)^2^2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GRC_GL_RINV THEN
    EXISTS_TAC
     `(lambda i j. \m. ring_coset integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
         (((D:num->int^2^2) m)$i$j)):(num->int->bool)^2^2` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TRA_ZP_MATRIX THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC TRA_ZP_MATRIX THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`p:num`; `C:num->int^2^2`; `D:num->int^2^2`]
        TRA_ZP_MATRIX_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[TRA_ZP_MATRIX_1]];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    REMOVE_THEN "g" (MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:num->int^2^2` (X_CHOOSE_THEN `B:num->int^2^2`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`p:num`; `C:num->int^2^2`; `A:num->int^2^2`]
      TRA_ZP_MATRIX_MUL) THEN
    MP_TAC(ISPECL [`p:num`; `B:num->int^2^2`; `C:num->int^2^2`]
      TRA_ZP_MATRIX_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[]]);;

let QGB_COORDS_COMPAT = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 p P Q P' Q'.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ prime p /\
        ec_tate_bases (f,a1,a2,a3,a4,a6) p (P,Q) /\
        ec_tate_bases (f,a1,a2,a3,a4,a6) p (P',Q')
        ==> !m i j.
              1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> (ring_mat2
                    (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP SUC m)
                             (P'(SUC m),Q'(SUC m)) (P(SUC m)))))
                    (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP SUC m)
                             (P'(SUC m),Q'(SUC m)) (Q(SUC m)))))
                    (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP SUC m)
                             (P'(SUC m),Q'(SUC m)) (P(SUC m)))))
                    (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP SUC m)
                             (P'(SUC m),Q'(SUC m)) (Q(SUC m)))))
                   :int^2^2)$i$j rem &(p EXP m) =
                  (ring_mat2
                    (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m)
                             (P' m,Q' m) (P m))))
                    (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m)
                             (P' m,Q' m) (Q m))))
                    (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m)
                             (P' m,Q' m) (P m))))
                    (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m)
                             (P' m,Q' m) (Q m))))
                   :int^2^2)$i$j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `i:num`; `j:num`] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ec_tate_bases (f,a1,a2,a3,a4,a6) p (P:num->(A#A)option,Q)` THEN
  REWRITE_TAC[ec_tate_bases] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `SUC m`)
    (MP_TAC o SPEC `m:num`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p") (LABEL_TAC "q")) THEN
  REWRITE_TAC[ec_torsion_basis] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P':num->(A#A)option`; `Q':num->(A#A)option`; `p:num`;
                 `m:num`; `\x:(A#A)option. x`;
                 `(P:num->(A#A)option) (SUC m)`] TRA_COORDS_POW) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P':num->(A#A)option`; `Q':num->(A#A)option`; `p:num`;
                 `m:num`; `\x:(A#A)option. x`;
                 `(Q:num->(A#A)option) (SUC m)`] TRA_COORDS_POW) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
  USE_THEN "p" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "q" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TRA_MAT2_REM] THEN ASM_REWRITE_TAC[INT_OF_NUM_REM]);;

let QGB_LEVEL_INV = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 n P Q P' Q'.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P',Q')
        ==> ring_matrix_mul (integer_mod_ring n)
             (ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') P)))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') Q)))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') P)))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') Q))))
             (ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) P')))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) Q')))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) P')))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) Q')))) =
            ring_matrix_1 (integer_mod_ring n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `P':(A#A)option`; `Q':(A#A)option`; `P:(A#A)option`;
                 `Q:(A#A)option`; `P':(A#A)option`; `Q':(A#A)option`;
                 `\x:(A#A)option. x`; `\x:(A#A)option. x`]
                GRC_MAT2_COORDS_MUL) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `P':(A#A)option`; `Q':(A#A)option`] GRC_COORDS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MATRIX_1_MAT2; INTEGER_MOD_RING_CLAUSES;
                  INT_OF_NUM_REM; FST; SND]);;

let QGB_LEVEL_INTERTWINE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 n P Q P' Q' fr.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P',Q') /\
        group_homomorphism (ec_group(f,a1,a2,a3,a4,a6),
                            ec_group(f,a1,a2,a3,a4,a6)) fr /\
        (!X. X IN ec_tors (f,a1,a2,a3,a4,a6) n
             ==> fr X IN ec_tors (f,a1,a2,a3,a4,a6) n)
        ==> ring_matrix_mul (integer_mod_ring n)
             (ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') P)))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') Q)))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') P)))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') Q))))
             (ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr P))))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr Q))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr P))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) (fr Q))))) =
            ring_matrix_mul (integer_mod_ring n)
             (ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q')
                        (fr P'))))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q')
                        (fr Q'))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q')
                        (fr P'))))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q')
                        (fr Q')))))
             (ring_mat2
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') P)))
               (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') Q)))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') P)))
               (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P',Q') Q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`; `P:(A#A)option`;
                 `Q:(A#A)option`; `P':(A#A)option`; `Q':(A#A)option`;
                 `fr:(A#A)option->(A#A)option`; `\x:(A#A)option. x`]
                GRC_MAT2_COORDS_MUL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`; `P':(A#A)option`;
                 `Q':(A#A)option`; `P':(A#A)option`; `Q':(A#A)option`;
                 `\x:(A#A)option. x`; `fr:(A#A)option->(A#A)option`]
                GRC_MAT2_COORDS_MUL) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

let EC_TATE_REP_EQUIV = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q P' Q'.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P',Q')
        ==> galois_rep_equiv (k,l) h (padic_integer_ring p)
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q))
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P',Q'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `padic_integer_ring p`;
    `ec_tate_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P,Q)`;
    `ec_tate_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P',Q')`]
   GALOIS_REP_EQUIV_INTERTWINING) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC EC_TATE_REP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!m. ~(p EXP m = 0) /\
        ec_torsion_basis (l,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP m)
          ((P:num->(B#B)option) m,(Q:num->(B#B)option) m) /\
        ec_torsion_basis (l,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP m)
          ((P':num->(B#B)option) m,(Q':num->(B#B)option) m)`
  (LABEL_TAC "lev") THENL
   [GEN_TAC THEN ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN
    UNDISCH_TAC
     `ec_tate_bases (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p
        (P:num->(B#B)option,Q)` THEN
    UNDISCH_TAC
     `ec_tate_bases (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p
        (P':num->(B#B)option,Q')` THEN
    REWRITE_TAC[ec_tate_bases] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`;
    `\m. (ring_mat2
          (&(FST(ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6)
                   (p EXP m)
                   ((P':num->(B#B)option) m,(Q':num->(B#B)option) m)
                   ((P:num->(B#B)option) m))))
          (&(FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                   (P' m,Q' m) ((Q:num->(B#B)option) m))))
          (&(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                   (P' m,Q' m) (P m))))
          (&(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                   (P' m,Q' m) (Q m))))):int^2^2`;
    `\m. (ring_mat2
          (&(FST(ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6)
                   (p EXP m)
                   ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)
                   ((P':num->(B#B)option) m))))
          (&(FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                   (P m,Q m) ((Q':num->(B#B)option) m))))
          (&(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                   (P m,Q m) (P' m))))
          (&(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                   (P m,Q m) (Q' m))))):int^2^2`;
    `group_carrier(galois_group(k:A ring,l:B ring) h)`;
    `ec_tate_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P,Q)`;
    `ec_tate_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P',Q')`]
   QGB_ZP_EQUIV_CORE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC QGB_COORDS_COMPAT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC QGB_COORDS_COMPAT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `m:num` THEN
    USE_THEN "lev" (STRIP_ASSUME_TAC o SPEC `m:num`) THEN
    MATCH_MP_TAC QGB_LEVEL_INV THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\m. ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP m)
            ((P:num->(B#B)option) m,(Q:num->(B#B)option) m) (g:B->B)` THEN
    EXISTS_TAC
     `\m. ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP m)
            ((P':num->(B#B)option) m,(Q':num->(B#B)option) m) (g:B->B)` THEN
    REWRITE_TAC[ec_tate_rep] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                   `Q:num->(B#B)option`; `g:B->B`]
      TRA_EC_TATE_REP_COMPAT) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `p:num`; `P':num->(B#B)option`;
                   `Q':num->(B#B)option`; `g:B->B`]
      TRA_EC_TATE_REP_COMPAT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:num` THEN
    USE_THEN "lev" (STRIP_ASSUME_TAC o SPEC `m:num`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
      MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM)
     ASSUME_TAC) THEN
    REWRITE_TAC[ec_galois_rep] THEN
    MATCH_MP_TAC QGB_LEVEL_INTERTWINE THEN ASM_REWRITE_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5. The l-adic representations of E and E' = cov(E) are *)
(* equivalent for any systems of Tate bases. *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_COV_EQUIV = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t p
   P Q P' Q'.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        prime p /\ ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        ec_tate_bases (l,h b1,h b2,h b3,h b4,h b6) p (P',Q')
        ==> galois_rep_equiv (k,l) h (padic_integer_ring p)
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q))
             (ec_tate_rep (l,h b1,h b2,h b3,h b4,h b6) p (P',Q'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`] EC_TATE_REP_COV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] QGB_COV_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0(k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`;
                   `b4:A`; `b6:A`] EC_COV_DISC_NZ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b1:A`; `b2:A`; `b3:A`;
                 `b4:A`; `b6:A`; `p:num`;
                 `ec_cov_point l ((h:A->B) u,h r,h s,h t) o
                  (P:num->(B#B)option)`;
                 `ec_cov_point l ((h:A->B) u,h r,h s,h t) o
                  (Q:num->(B#B)option)`;
                 `P':num->(B#B)option`; `Q':num->(B#B)option`]
    EC_TATE_REP_EQUIV) THEN
  ASM_REWRITE_TAC[galois_rep_equiv] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:(num->int->bool)^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  REMOVE_THEN "eq" (MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The l-adic residual and characteristic polynomials at                     *)
(* Frobenius.                                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: the characteristic polynomial of a 2x2 matrix.                    *)
(* ------------------------------------------------------------------------- *)

let QGE_CHARPOLY_2_RING = prove
 (`!(r:A ring) (s:B ring) h X a b c d.
        ring_homomorphism(r,s) h /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        X IN ring_carrier s
        ==> ring_sub s (ring_mul s (ring_sub s X (h a)) (ring_sub s X (h d)))
                     (ring_mul s (ring_sub s (ring_0 s) (h b))
                                 (ring_sub s (ring_0 s) (h c))) =
            ring_add s (ring_sub s (ring_mul s X X)
                                   (ring_mul s (h(ring_add r a d)) X))
                       (h(ring_sub r (ring_mul r a d) (ring_mul r b c)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]) THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier s /\ h b IN ring_carrier s /\
    h c IN ring_carrier s /\ h d IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  RING_TAC);;

let RING_MATRIX_CHARPOLY_2 = prove
 (`!(r:A ring) (m:A^2^2).
        ring_matrix r m
        ==> ring_matrix_charpoly r m =
            poly_add r
             (poly_sub r (poly_mul r (poly_var r one) (poly_var r one))
                         (poly_mul r (poly_const r (ring_matrix_trace r m))
                                     (poly_var r one)))
             (poly_const r (ring_matrix_det r m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TRA_RING_MATRIX_TRACE_2; TRA_RING_MATRIX_DET_2] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[TRA_RING_MATRIX_2]) THEN
  REWRITE_TAC[ring_matrix_charpoly; ring_charpoly; DIMINDEX_2] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_NUMSEG_2 o lhand o snd) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `\i j. (m:A^2^2)$i$j`]
                   RING_CHARPOLY_ENTRY)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ARITH_EQ] THEN REWRITE_TAC[POLY_CLAUSES] THEN
  MATCH_MP_TAC QGE_CHARPOLY_2_RING THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Z/p is the residue field of Z_p through padic_integer_map.        *)
(* ------------------------------------------------------------------------- *)

let PADIC_INTEGER_RESIDUE_ISOMORPHISM = prove
 (`!p. prime p
      ==> ring_isomorphism
           (integer_mod_ring p,
            quotient_ring (padic_integer_ring p)
             (ideal_generated (padic_integer_ring p)
                {padic_integer_map p (&p)}))
           (\x. ring_coset (padic_integer_ring p)
                  (ideal_generated (padic_integer_ring p)
                     {padic_integer_map p (&p)})
                  (padic_integer_map p x))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `J = ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}` THEN
  ABBREV_TAC `R = quotient_ring (padic_integer_ring p) J` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. ring_coset (padic_integer_ring p) J (padic_integer_map p x) =
        ring_of_int R x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `R:((num->int->bool)->bool)ring`;
                   `ring_coset (padic_integer_ring p) J o padic_integer_map p`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_integer_ring p` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      EXPAND_TAC "R" THEN MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
      EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      REWRITE_TAC[INTEGER_RING_OF_INT; I_THM; o_THM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ISOMORPHIC_RING_CHAR) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INTEGER_MOD_RING_CHAR]) THEN
  SUBGOAL_THEN `ring_monomorphism (integer_mod_ring p,
                                   R:((num->int->bool)->bool)ring)
                                  (ring_of_int R)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_MONOMORPHISM_INTEGER_MOD_RING_OF_INT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM_ALT] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(R:((num->int->bool)->bool)ring)) /\
    CARD(ring_carrier R) = p`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:((num->int->bool)->bool)ring`; `integer_mod_ring p`]
      ISOMORPHIC_RING_CARD) THEN
    MP_TAC(ISPECL [`R:((num->int->bool)->bool)ring`; `integer_mod_ring p`]
      ISOMORPHIC_RING_FINITENESS) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING;
                 PRIME_IMP_NZ];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `!s t:A->bool. s = t ==> t SUBSET s`) THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    SIMP_TAC[ring_homomorphism];
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_int(R:((num->int->bool)->bool)ring)`;
                   `ring_carrier(integer_mod_ring p)`] CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ];
      ASM_SIMP_TAC[CARD_INTEGER_MOD_RING; PRIME_IMP_NZ]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: the l-adic representation modulo p is rho_{E,p} in the basis (P   *)
(* 1,Q 1).                                                                   *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_RESIDUAL = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> ring_matrix_map
             (ring_coset (padic_integer_ring p)
                (ideal_generated (padic_integer_ring p)
                   {padic_integer_map p (&p)}))
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g) =
            ring_matrix_map
             (\x. ring_coset (padic_integer_ring p)
                    (ideal_generated (padic_integer_ring p)
                       {padic_integer_map p (&p)})
                    (padic_integer_map p x))
             (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) p (P 1,Q 1) g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[ring_matrix; DIMINDEX_2] o
    MATCH_MP TRA_EC_TATE_REP_MATRIX) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)} =
    ideal_pow (padic_integer_ring p)
     (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}) 1`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC IDEAL_POW_1 THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  W(fun (asl,w) ->
    let x = rand(lhs w) and y = rand(rhs w) in
    MP_TAC(ISPECL [`p:num`; `1`; x; y] TRB_PADIC_COSET_EQ)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ec_tate_rep; LAMBDA_BETA; DIMINDEX_2] THEN
  REWRITE_TAC[TRA_PADIC_INTEGER_MAP; EXP_1]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: the characteristic polynomials of rho_{E,n} and of the l-adic     *)
(* representation at a Frobenius element over a good prime q.                *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_CHARPOLY_FROBENIUS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q n P Q v m f.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~(n = 0) /\ ~(q divides n) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) n (P,Q) /\
        valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_charpoly (integer_mod_ring n)
              (ec_galois_rep
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) n (P,Q) f) =
            poly_add (integer_mod_ring n)
             (poly_sub (integer_mod_ring n)
               (poly_mul (integer_mod_ring n)
                 (poly_var (integer_mod_ring n) one)
                 (poly_var (integer_mod_ring n) one))
               (poly_mul (integer_mod_ring n)
                 (poly_const (integer_mod_ring n)
                   (ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,
                             A3 rem &q,A4 rem &q,A6 rem &q) rem &n))
                 (poly_var (integer_mod_ring n) one)))
             (poly_const (integer_mod_ring n) (&q rem &n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_GALOIS_REP_FROBENIUS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k)
                                          I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) q
                      (f:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring n)
         (ec_galois_rep
           (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6) n (P,Q) (f:A->A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                   `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `n:num`; `P:(A#A)option`;
                   `Q:(A#A)option`]
      EC_GALOIS_REP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; GENERAL_LINEAR_GROUP; SUBSET;
                FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `f:A->A` o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_2] THEN
  ASM_SIMP_TAC[ec_trace; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ]);;

let EC_TATE_REP_CHARPOLY_FROBENIUS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p q P Q v m f.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ prime q /\
        ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~(q = p) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_charpoly (padic_integer_ring p)
              (ec_tate_rep
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) p (P,Q) f) =
            poly_add (padic_integer_ring p)
             (poly_sub (padic_integer_ring p)
               (poly_mul (padic_integer_ring p)
                 (poly_var (padic_integer_ring p) one)
                 (poly_var (padic_integer_ring p) one))
               (poly_mul (padic_integer_ring p)
                 (poly_const (padic_integer_ring p)
                   (padic_integer_map p
                     (ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,
                               A3 rem &q,A4 rem &q,A6 rem &q))))
                 (poly_var (padic_integer_ring p) one)))
             (poly_const (padic_integer_ring p) (padic_integer_map p (&q)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_TATE_REP_FROBENIUS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k)
                                          I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) q
                      (f:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                 `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`; `f:A->A`]
    TRA_EC_TATE_REP_MATRIX) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_2] THEN
  ASM_SIMP_TAC[ec_trace; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The predicates: bridges, changes of variables and oddness.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: the predicate unramified at q: the inertia groups fix E[n]        *)
(* pointwise iff they map to 1 under rho_{E,n}.                              *)
(* ------------------------------------------------------------------------- *)

let QGD_INERTIA_GALOIS = prove
 (`!(k:A ring) (l:B ring) h b m g.
        g IN group_carrier(inertia_group(k,l) h b m)
        ==> g IN group_carrier(galois_group(k,l) h)`,
  REWRITE_TAC[inertia_group] THEN
  REWRITE_TAC[REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]);;

let EC_GALOIS_UNRAMIFIED_AT_REP = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n P Q q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~(n = 0) /\ ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
        ==> (galois_rep_unramified_at (k,l) h
               (general_linear_group(integer_mod_ring n))
               (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)) q <=>
             ec_galois_unramified_at (k,l) h (l,h a1,h a2,h a3,h a4,h a6)
               n q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_unramified_at; ec_galois_unramified_at;
              GENERAL_LINEAR_GROUP] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k,l) (h:A->B))
        ==> (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g =
             ring_matrix_1 (integer_mod_ring n) <=>
             !R. R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
                 ==> ec_map g R = R)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_GALOIS_REP_KERNEL THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[QGD_INERTIA_GALOIS]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: irreducibility transferred along a bijection between the free     *)
(* module and a subgroup T of an abelian group: equivariant, additive,       *)
(* carrying scalars to powers. G-submodules and G-stable subgroups of T      *)
(* correspond.                                                               *)
(* ------------------------------------------------------------------------- *)

let QGD_IRRED_TRANSFER = prove
 (`!(r:S ring) (GG:K group) (M:V group#(S->V->V)) (act:K->V->V)
    (G:A group) ts (ea:K->A->A) (pt:V->A).
        group_module r GG M act /\ ts subgroup_of G /\
        group_homomorphism(FST M,G) pt /\
        IMAGE pt (group_carrier(FST M)) = ts /\
        (!v w. v IN group_carrier(FST M) /\ w IN group_carrier(FST M) /\
               pt v = pt w
               ==> v = w) /\
        (!g v. g IN group_carrier GG /\ v IN group_carrier(FST M)
               ==> pt(act g v) = ea g (pt v)) /\
        (!c v. c IN ring_carrier r /\ v IN group_carrier(FST M)
               ==> ?m. pt(SND M c v) = group_pow G (pt v) m)
        ==> (irreducible_group_module r GG M act <=>
             ~(ts = {group_id G}) /\
             !s. s subgroup_of G /\ s SUBSET ts /\
                 (!g x. g IN group_carrier GG /\ x IN s ==> ea g x IN s)
                 ==> s = {group_id G} \/ s = ts)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["gm";"tsg";"hom";"img";"inj";"eqv";"sc"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(pt:V->A)(group_id(FST(M:V group#(S->V->V)))) = group_id G`
  ASSUME_TAC THENL
   [USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c v. c IN ring_carrier r /\ v IN group_carrier(FST M)
           ==> SND M c v IN group_carrier(FST(M:V group#(S->V->V)))) /\
    (!g v. g IN group_carrier GG /\ v IN group_carrier(FST M)
           ==> (act:K->V->V) g v IN group_carrier(FST M))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "gm" (STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_SMUL_GEN);
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ts <=> ?v. v IN group_carrier(FST(M:V group#(S->V->V))) /\
                        (pt:V->A) v = x`
  (LABEL_TAC "tsx") THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[irreducible_group_module] THEN
  USE_THEN "gm" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC
   (TAUT `(p <=> p') /\ (q <=> q') ==> (~p /\ q <=> ~p' /\ q')`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[trivial_group] THEN EQ_TAC THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THENL
     [X_GEN_TAC `x:A` THEN USE_THEN "tsx" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[IN_SING] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `v:V` THEN REWRITE_TAC[IN_SING] THEN
    EQ_TAC THENL
     [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]] THEN
    DISCH_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    SUBGOAL_THEN `(pt:V->A) v IN ts` MP_TAC THENL
     [USE_THEN "tsx" (fun th -> REWRITE_TAC[th]) THEN
      EXISTS_TAC `v:V` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `ts = {group_id(G:A group)}` THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_SING]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "L") THEN X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "L" (MP_TAC o SPEC
     `{v | v IN group_carrier(FST(M:V group#(S->V->V))) /\
           (pt:V->A) v IN s}`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[group_submodule; SUBMODULE_GEN] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
        EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`c:S`; `v:V`] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[] THEN
        USE_THEN "sc" (MP_TAC o SPECL [`c:S`; `v:V`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
        MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`g:K`; `v:V`] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN (MP_TAC o GEN_REWRITE_RULE I [EXTENSION])) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN DISCH_THEN(LABEL_TAC "pre") THENL
     [DISJ1_TAC; DISJ2_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[IN_SING] THENL
     [EQ_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `(x:A) IN ts` MP_TAC THENL
         [UNDISCH_TAC `(x:A) IN s` THEN
          UNDISCH_TAC `(s:A->bool) SUBSET ts` THEN SET_TAC[];
          ALL_TAC] THEN
        USE_THEN "tsx" (fun th -> REWRITE_TAC[th]) THEN
        DISCH_THEN(X_CHOOSE_THEN `v:V` (CONJUNCTS_THEN2 ASSUME_TAC
          (SUBST_ALL_TAC o SYM))) THEN
        REMOVE_THEN "pre" (MP_TAC o SPEC `v:V`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
        ASM_REWRITE_TAC[]];
      EQ_TAC THENL
       [UNDISCH_TAC `(s:A->bool) SUBSET ts` THEN SET_TAC[]; ALL_TAC] THEN
      USE_THEN "tsx" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(X_CHOOSE_THEN `v:V` (CONJUNCTS_THEN2 ASSUME_TAC
        (SUBST_ALL_TAC o SYM))) THEN
      REMOVE_THEN "pre" (MP_TAC o SPEC `v:V`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "R") THEN X_GEN_TAC `t:V->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!g v. g IN group_carrier GG /\ v IN t ==> (act:K->V->V) g v IN t`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_submodule (r:S ring) (GG:K group)
                   (M:V group#(S->V->V)) (act:K->V->V) t` THEN
    SIMP_TAC[group_submodule];
    ALL_TAC] THEN
  REMOVE_THEN "R" (MP_TAC o SPEC `IMAGE (pt:V->A) t`) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `FST(M:V group#(S->V->V))` THEN ASM_REWRITE_TAC[];
      USE_THEN "img" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC IMAGE_SUBSET THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN X_GEN_TAC `v:V` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(ea:K->A->A) g ((pt:V->A) v) = pt(act g v)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "eqv" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(v:V) IN t` THEN
        UNDISCH_TAC `t SUBSET group_carrier(FST(M:V group#(S->V->V)))` THEN
        SET_TAC[];
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL [DISJ1_TAC; DISJ2_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `v:V` THEN
  REWRITE_TAC[IN_SING] THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(v:V) IN t` THEN
        UNDISCH_TAC `t SUBSET group_carrier(FST(M:V group#(S->V->V)))` THEN
        SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(pt:V->A) v IN IMAGE pt t` MP_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[IN_SING]];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
      ASM_REWRITE_TAC[]];
    EQ_TAC THENL
     [UNDISCH_TAC `t SUBSET group_carrier(FST(M:V group#(S->V->V)))` THEN
      SET_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN `(pt:V->A) v IN IMAGE pt t` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "tsx" (fun th -> REWRITE_TAC[th]) THEN
      EXISTS_TAC `v:V` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:V` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `v:V = w` (fun th -> ASM_REWRITE_TAC[th]) THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(w:V) IN t` THEN
      UNDISCH_TAC `t SUBSET group_carrier(FST(M:V group#(S->V->V)))` THEN
      SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: the free module of rank 2 over Z/n: its elements are the          *)
(* vectors (x,y) with x, y < n, with addition, scalars and the matrix        *)
(* action.                                                                   *)
(* ------------------------------------------------------------------------- *)

let QGD_INTEGER_MOD_RING_MUL = prove
 (`!n a b. ~(n = 0)
           ==> ring_mul (integer_mod_ring n) a b IN
               ring_carrier (integer_mod_ring n)`,
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  SIMP_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ; INT_OF_NUM_LT;
           LE_1]);;

let QGD_FREE2_CARRIER = prove
 (`!n v. ~(n = 0)
         ==> (v IN group_carrier
                    (FST(free_module (integer_mod_ring n) {i | i < 2})) <=>
              ?x y. x < n /\ y < n /\
                    v = RESTRICTION {i | i < 2}
                          (\i. if i = 0 then &x else &y))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM;
                IN_INTEGER_MOD_RING_CARRIER] THEN
    REWRITE_TAC[GEN_REWRITE_RULE (BINDER_CONV o BINDER_CONV o LAND_CONV) [IN]
                 IN_EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ext")
     (CONJUNCTS_THEN2 (LABEL_TAC "car") (K ALL_TAC))) THEN
    REMOVE_THEN "car"
     (fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
    REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`num_of_int((v:num->int) 0)`; `num_of_int((v:num->int) 1)`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT];
      ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < 2` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
     (ARITH_RULE `i < 2 ==> i = 0 \/ i = 1`)) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; ARITH];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT]]);;

let QGD_FREE2_FORALL = prove
 (`!n P. ~(n = 0)
         ==> ((!v. v IN group_carrier
                       (FST(free_module (integer_mod_ring n) {i | i < 2}))
                   ==> P v) <=>
              (!x y. x < n /\ y < n
                     ==> P(RESTRICTION {i | i < 2}
                             (\i. if i = 0 then &x else &y))))`,
  SIMP_TAC[QGD_FREE2_CARRIER; LEFT_IMP_EXISTS_THM] THEN MESON_TAC[]);;

let QGD_FREE2_MUL = prove
 (`!n x y x' y'.
        group_mul (FST(free_module (integer_mod_ring n) {i | i < 2}))
         (RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y))
         (RESTRICTION {i | i < 2} (\i. if i = 0 then &x' else &y')) =
        RESTRICTION {i | i < 2}
         (\i. if i = 0 then &((x + x') MOD n) else &((y + y') MOD n))`,
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
              INTEGER_MOD_RING_CLAUSES; FST] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_REM]);;

let QGD_FREE2_SMUL = prove
 (`!n m x y.
        SND(free_module (integer_mod_ring n) {i | i < 2}) (&m)
         (RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y)) =
        RESTRICTION {i | i < 2}
         (\i. if i = 0 then &((m * x) MOD n) else &((m * y) MOD n))`,
  REWRITE_TAC[FREE_MODULE; INTEGER_MOD_RING_CLAUSES; SND] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_REM]);;

let QGD_FREE2_ACTION = prove
 (`!n (r:K->int^2^2) g a b c d x y.
        ~(n = 0) /\ r g = ring_mat2 (&a) (&b) (&c) (&d)
        ==> matrix_action (integer_mod_ring n) r g
             (RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y)) =
            RESTRICTION {i | i < 2}
             (\i. if i = 0 then &((a * x + b * y) MOD n)
                  else &((c * x + d * y) MOD n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `i < 2` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[matrix_action; unshift_vector; RESTRICTION; IN_ELIM_THM;
                    DIMINDEX_2]] THEN
  ASM_SIMP_TAC[MATRIX_ACTION_COMPONENT; DIMINDEX_2] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; QGD_INTEGER_MOD_RING_MUL] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
   (ARITH_RULE `i < 2 ==> i = 0 \/ i = 1`)) THEN
  REWRITE_TAC[ARITH; RING_MAT2_COMPONENT; RESTRICTION; IN_ELIM_THM] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: the predicate irreducible: the coordinates (x,y) |-> P^x Q^y of a *)
(* basis of the n-torsion carry submodules to stable subgroups.              *)
(* ------------------------------------------------------------------------- *)

let QGD_IRRED_CORE = prove
 (`!G (P:A) Q n (cd:A->num#num) (GG:K group) (ea:K->A->A) (rho:K->int^2^2).
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
        ~(n = 0) /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> FST(cd R) < n /\ SND(cd R) < n) /\
        (!R. R IN group_carrier G /\ group_pow G R n = group_id G
             ==> group_mul G (group_pow G P (FST(cd R)))
                             (group_pow G Q (SND(cd R))) = R) /\
        (!i j. i < n /\ j < n
               ==> cd(group_mul G (group_pow G P i) (group_pow G Q j)) =
                   (i,j)) /\
        group_homomorphism(GG,general_linear_group(integer_mod_ring n)) rho /\
        (!g. g IN group_carrier GG
             ==> group_homomorphism(G,G) (ea g) /\
                 rho g = ring_mat2 (&(FST(cd(ea g P)))) (&(FST(cd(ea g Q))))
                                   (&(SND(cd(ea g P)))) (&(SND(cd(ea g Q)))))
        ==> (irreducible_group_module (integer_mod_ring n) GG
              (free_module (integer_mod_ring n) {i | i < dimindex(:2)})
              (matrix_action (integer_mod_ring n) rho) <=>
             ~({R | R IN group_carrier G /\ group_pow G R n = group_id G} =
               {group_id G}) /\
             !s. s subgroup_of G /\
                 s SUBSET
                 {R | R IN group_carrier G /\ group_pow G R n = group_id G} /\
                 (!g x. g IN group_carrier GG /\ x IN s ==> ea g x IN s)
                 ==> s = {group_id G} \/
                     s = {R | R IN group_carrier G /\
                              group_pow G R n = group_id G})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["ab";"pc";"qc";"pn";"qn";"nz";"lt";"eq";"un";"rho";"ea"]
   (CONJUNCTS th))) THEN
  REWRITE_TAC[DIMINDEX_2] THEN
  ABBREV_TAC
   `ts = {R:A | R IN group_carrier G /\ group_pow G R n = group_id G}` THEN
  SUBGOAL_THEN
   `!R:A. R IN ts <=> R IN group_carrier G /\ group_pow G R n = group_id G`
  (LABEL_TAC "tsx") THENL
   [EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ts subgroup_of (G:A group)` (LABEL_TAC "tsg") THENL
   [EXPAND_TAC "ts" THEN ASM_SIMP_TAC[SUBGROUP_OF_LOWER_ORDER_ALT];
    ALL_TAC] THEN
  ABBREV_TAC
   `pt = \v:num->int. group_mul G (group_pow G (P:A) (num_of_int(v 0)))
                                  (group_pow G Q (num_of_int(v 1)))` THEN
  SUBGOAL_THEN
   `!x y. (pt:(num->int)->A)
            (RESTRICTION {i | i < 2} (\i. if i = 0 then &x else &y)) =
          group_mul G (group_pow G P x) (group_pow G Q y)`
  (LABEL_TAC "pt") THENL
   [EXPAND_TAC "pt" THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. group_mul G (group_pow G (P:A) x) (group_pow G Q y) IN ts`
  (LABEL_TAC "pq") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    USE_THEN "tsg" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
    USE_THEN "tsg" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "tsx" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC QGD_IRRED_TRANSFER THEN
  EXISTS_TAC `pt:(num->int)->A` THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring n`; `GG:K group`; `rho:K->int^2^2`]
      GROUP_MODULE_MATRIX_ACTION) THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    USE_THEN "nz" (fun th -> REWRITE_TAC[MATCH_MP QGD_FREE2_FORALL th]) THEN
    USE_THEN "pt" (fun th -> REWRITE_TAC[th; QGD_FREE2_MUL]) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`x':num`; `y':num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `x:num`; `y:num`; `x':num`;
                   `y':num`; `1`; `1`] GRC_GROUP_POW_LINEAR) THEN
    ASM_SIMP_TAC[GROUP_POW_1; GROUP_MUL; GROUP_POW; MULT_CLAUSES;
                 FRC_POW_MOD];
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `R:A` THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `v:num->int`
        (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      SPEC_TAC(`v:num->int`,`v:num->int`) THEN
      USE_THEN "nz" (fun th -> REWRITE_TAC[MATCH_MP QGD_FREE2_FORALL th]) THEN
      USE_THEN "pt" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      EXISTS_TAC `RESTRICTION {i | i < 2}
                   (\i. if i = 0 then &(FST((cd:A->num#num) R)):int
                        else &(SND(cd R)))` THEN
      USE_THEN "pt" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "tsx" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
      ASM_SIMP_TAC[QGD_FREE2_CARRIER] THEN
      MAP_EVERY EXISTS_TAC
       [`FST((cd:A->num#num) R)`; `SND((cd:A->num#num) R)`] THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    USE_THEN "nz" (fun th -> REWRITE_TAC[MATCH_MP QGD_FREE2_FORALL th]) THEN
    USE_THEN "pt" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`x':num`; `y':num`] THEN STRIP_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `cd:A->num#num`) THEN
    ASM_SIMP_TAC[PAIR_EQ];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    USE_THEN "nz" (fun th -> REWRITE_TAC[MATCH_MP QGD_FREE2_FORALL th]) THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    REMOVE_THEN "ea" (MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hg") ASSUME_TAC) THEN
    MP_TAC(ISPECL [`n:num`; `rho:K->int^2^2`; `g:K`;
                   `FST((cd:A->num#num)((ea:K->A->A) g P))`;
                   `FST((cd:A->num#num)((ea:K->A->A) g Q))`;
                   `SND((cd:A->num#num)((ea:K->A->A) g P))`;
                   `SND((cd:A->num#num)((ea:K->A->A) g Q))`;
                   `x:num`; `y:num`] QGD_FREE2_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "pt" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`; `n:num`;
                   `FST((cd:A->num#num)((ea:K->A->A) g P))`;
                   `FST((cd:A->num#num)((ea:K->A->A) g Q))`;
                   `SND((cd:A->num#num)((ea:K->A->A) g P))`;
                   `SND((cd:A->num#num)((ea:K->A->A) g Q))`;
                   `x:num`; `y:num`] GRA_COMB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "hg" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_POW]) THEN
    SUBGOAL_THEN
     `group_mul G (group_pow G P (FST((cd:A->num#num)((ea:K->A->A) g P))))
                  (group_pow G Q (SND(cd(ea g P)))) = ea g P /\
      group_mul G (group_pow G P (FST((cd:A->num#num)((ea:K->A->A) g Q))))
                  (group_pow G Q (SND(cd(ea g Q)))) = ea g Q`
    (CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[] THEN
    CONJ_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN
    MATCH_MP_TAC GRA_HOM_TORSION THEN EXISTS_TAC `G:A group` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN X_GEN_TAC `c:int` THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?m. (c:int) = &m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `num_of_int c` THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
      ALL_TAC] THEN
    USE_THEN "nz" (fun th -> REWRITE_TAC[MATCH_MP QGD_FREE2_FORALL th]) THEN
    USE_THEN "pt" (fun th -> REWRITE_TAC[th; QGD_FREE2_SMUL]) THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    EXISTS_TAC `m:num` THEN
    ASM_SIMP_TAC[FRC_POW_MOD; ABELIAN_GROUP_MUL_POW; GROUP_POW;
                 GROUP_POW_POW] THEN
    REWRITE_TAC[MULT_SYM]]);;

let EC_GALOIS_IRREDUCIBLE_REP = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        prime p /\ ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> (galois_rep_irreducible (k,l) h (integer_mod_ring p)
               (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)) <=>
             ec_galois_irreducible (k,l) h (l,h a1,h a2,h a3,h a4,h a6) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p:num`; `P:(B#B)option`;
                 `Q:(B#B)option`] GRA_EC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)`; `P:(B#B)option`;
    `Q:(B#B)option`; `p:num`;
    `ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P,Q)`;
    `galois_group(k:A ring,l:B ring) h`;
    `ec_map:(B->B)->(B#B)option->(B#B)option`;
    `ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) p (P,Q)`]
   QGD_IRRED_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_GALOIS_REP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN REWRITE_TAC[ec_galois_rep] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                     `a3:A`; `a4:A`; `a6:A`; `g:B->B`]
        EC_GALOIS_GROUP_EC_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM o
        CONJUNCT1) THEN
      REWRITE_TAC[group_endomorphism]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p:num`] EC_TORS_GROUP_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `group_id(ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)) = NONE`
  SUBST1_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_irreducible; ec_galois_irreducible] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 5: changes of variables, through EC_COV_GALOIS_EQUIVARIANT: the      *)
(* point map is injective on the curve, and the inverse change of variables  *)
(* gives the other direction.                                                *)
(* ------------------------------------------------------------------------- *)

let QGD_COV_POINT_INJ = prove
 (`!f a1 a2 a3 a4 a6 u r s t (X:(A#A)option) Y.
        field f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) X /\ ec_curve(f,a1,a2,a3,a4,a6) Y
        ==> (ec_cov_point f (u,r,s,t) X = ec_cov_point f (u,r,s,t) Y <=>
             X = Y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Z:(A#A)option.
        ec_curve(f,a1,a2,a3,a4,a6) Z
        ==> ec_uncov_point f (u,r,s,t) (ec_cov_point f (u,r,s,t) Z) = Z`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve] THEN
    CONJ_TAC THENL [REWRITE_TAC[ec_cov_point; ec_uncov_point]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `u:A`; `r:A`; `s:A`; `t:A`; `x:A`; `y:A`]
      EC_COV_UNCOV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ec_uncov_point (f:A ring) (u,r,s,t):(A#A)option->(A#A)option`) THEN
  ASM_SIMP_TAC[]);;

let QGD_COV_SYM = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
            b3 IN ring_carrier k /\ b4 IN ring_carrier k /\
            b6 IN ring_carrier k /\
            ?u' r' s' t'.
                u' IN ring_carrier k /\ r' IN ring_carrier k /\
                s' IN ring_carrier k /\ t' IN ring_carrier k /\
                ~(u' = ring_0 k) /\
                ec_cov(k,b1,b2,b3,b4,b6) (u',r',s',t') = (k,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
    b4 IN ring_carrier k /\ b6 IN ring_carrier (k:A ring)`
  (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ec_cov; PAIR_EQ] o
      check (is_eq o concl)) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_inv k u:A`;
    `ring_neg k (ring_mul k r (ring_pow k (ring_inv k u) 2)):A`;
    `ring_neg k (ring_mul k s (ring_inv k u)):A`;
    `ring_mul k (ring_sub k (ring_mul k r s) t)
                (ring_pow k (ring_inv k u) 3):A`] THEN
  SUBGOAL_THEN `ring_inv k u IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_INV_EQ_0] THEN
  REPEAT(CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC]) THEN
  UNDISCH_TAC
   `ec_cov(k:A ring,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EC_COV_INVERSE THEN ASM_REWRITE_TAC[]);;

let QGD_UNRAMIFIED_COV_IMP = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t n q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        ec_galois_unramified_at (k,l) h (l,h a1,h a2,h a3,h a4,h a6) n q
        ==> ec_galois_unramified_at (k,l) h (l,h b1,h b2,h b3,h b4,h b6) n q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `n:num`]
    EC_COV_GALOIS_EQUIVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "tors") (LABEL_TAC "eqv"))) THEN
  UNDISCH_TAC
   `ec_galois_unramified_at (k,l) (h:A->B) (l,h a1,h a2,h a3,h a4,h a6)
      n q` THEN
  REWRITE_TAC[ec_galois_unramified_at] THEN
  USE_THEN "tors" (SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`v:B->bool`; `m:B->bool`; `g:B->B`; `R:(B#B)option`] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `R0:(B#B)option`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
  SUBGOAL_THEN `ec_curve(l,(h:A->B) a1,h a2,h a3,h a4,h a6) R0`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `R0 IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "eqv" (MP_TAC o SPECL [`g:B->B`; `R0:(B#B)option`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QGD_INERTIA_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`subring_generated l (v:B->bool)`; `m:B->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN ASM_REWRITE_TAC[]);;

let EC_GALOIS_UNRAMIFIED_AT_COV = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t n q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> (ec_galois_unramified_at (k,l) h (l,h b1,h b2,h b3,h b4,h b6)
               n q <=>
             ec_galois_unramified_at (k,l) h (l,h a1,h a2,h a3,h a4,h a6)
               n q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] QGD_COV_SYM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u':A` (X_CHOOSE_THEN `r':A`
   (X_CHOOSE_THEN `s':A` (X_CHOOSE_THEN `t':A` STRIP_ASSUME_TAC))) o
   check (is_exists o concl)) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u':A`; `r':A`; `s':A`; `t':A`; `n:num`; `q:num`]
      QGD_UNRAMIFIED_COV_IMP);
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`; `n:num`; `q:num`]
      QGD_UNRAMIFIED_COV_IMP)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 6: irreducibility under changes of variables.                        *)
(* ------------------------------------------------------------------------- *)

let QGD_IRREDUCIBLE_COV_IMP = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t n.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        ec_galois_irreducible (k,l) h (l,h b1,h b2,h b3,h b4,h b6) n
        ==> ec_galois_irreducible (k,l) h (l,h a1,h a2,h a3,h a4,h a6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `n:num`]
    EC_COV_GALOIS_EQUIVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iso")
   (CONJUNCTS_THEN2 (LABEL_TAC "tors") (LABEL_TAC "eqv"))) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
    h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
    h a6 IN ring_carrier l /\ h u IN ring_carrier l /\
    h r IN ring_carrier l /\ h s IN ring_carrier l /\
    h t IN ring_carrier l /\ ~(h u = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X Y. ec_curve(l,(h:A->B) a1,h a2,h a3,h a4,h a6) X /\
          ec_curve(l,h a1,h a2,h a3,h a4,h a6) Y
          ==> (ec_cov_point l (h u,h r,h s,h t) X =
               ec_cov_point l (h u,h r,h s,h t) Y <=> X = Y)`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC [`X:(B#B)option`; `Y:(B#B)option`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `(h:A->B) u`; `(h:A->B) r`;
                   `(h:A->B) s`; `(h:A->B) t`; `X:(B#B)option`;
                   `Y:(B#B)option`] QGD_COV_POINT_INJ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id(ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)) = NONE`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  UNDISCH_TAC
   `ec_galois_irreducible (k,l) (h:A->B) (l,h b1,h b2,h b3,h b4,h b6) n` THEN
  REWRITE_TAC[ec_galois_irreducible] THEN
  REMOVE_THEN "tors" (SUBST1_TAC o SYM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "irr")) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(IMAGE (ec_cov_point l ((h:A->B) u,h r,h s,h t))
              (ec_tors (l,h a1,h a2,h a3,h a4,h a6) n) = {NONE})` THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES; ec_cov_point];
    ALL_TAC] THEN
  X_GEN_TAC `w:(B#B)option->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!R. R IN w ==> ec_curve(l,(h:A->B) a1,h a2,h a3,h a4,h a6) R`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(w:(B#B)option->bool) SUBSET
      ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n` THEN
    SIMP_TAC[SUBSET; ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  REMOVE_THEN "irr" (MP_TAC o SPEC
   `IMAGE (ec_cov_point l ((h:A->B) u,h r,h s,h t)) w`) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)` THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SIMP_TAC[IMAGE_SUBSET];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
      X_GEN_TAC `R:(B#B)option` THEN DISCH_TAC THEN
      USE_THEN "eqv" (MP_TAC o SPECL [`g:B->B`; `R:(B#B)option`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [DISJ1_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `R:(B#B)option` THEN REWRITE_TAC[IN_SING] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `ec_cov_point l ((h:A->B) u,h r,h s,h t) R IN {NONE}` MP_TAC THENL
       [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_SING] THEN SPEC_TAC(`R:(B#B)option`,`R:(B#B)option`) THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
                  option_DISTINCT];
      DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rhs(concl th) = `NONE:(B#B)option`)) THEN
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]];
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`ec_cov_point l ((h:A->B) u,h r,h s,h t)`;
                   `ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n`]
      INJECTIVE_ON_IMAGE) THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL]]]);;

let EC_GALOIS_IRREDUCIBLE_COV = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t n.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> (ec_galois_irreducible (k,l) h (l,h b1,h b2,h b3,h b4,h b6) n <=>
             ec_galois_irreducible (k,l) h (l,h a1,h a2,h a3,h a4,h a6) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] QGD_COV_SYM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u':A` (X_CHOOSE_THEN `r':A`
   (X_CHOOSE_THEN `s':A` (X_CHOOSE_THEN `t':A` STRIP_ASSUME_TAC))) o
   check (is_exists o concl)) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`; `n:num`]
      QGD_IRREDUCIBLE_COV_IMP);
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u':A`; `r':A`; `s':A`; `t':A`; `n:num`]
      QGD_IRREDUCIBLE_COV_IMP)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 7: oddness: an element inverting the n-th roots of unity has det -1, *)
(* and trace 0 if it is an involution (M^2 = 1 and det M = -1 give tr(M) M = *)
(* 0 by Cayley-Hamilton, and M is invertible).                               *)
(* ------------------------------------------------------------------------- *)

let QGD_MAT2_INVOLUTION_TRACE = prove
 (`!r (m:A^2^2).
        ring_matrix r m /\ ring_matrix_mul r m m = ring_matrix_1 r /\
        ring_matrix_det r m = ring_neg r (ring_1 r)
        ==> ring_matrix_trace r m = ring_0 r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
  SUBST1_TAC(ISPEC `m:A^2^2` RING_MAT2_EXPAND) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  SPEC_TAC(`(m:A^2^2)$2$2`,`d:A`) THEN SPEC_TAC(`(m:A^2^2)$2$1`,`c:A`) THEN
  SPEC_TAC(`(m:A^2^2)$1$2`,`b:A`) THEN SPEC_TAC(`(m:A^2^2)$1$1`,`a:A`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_1_MAT2; RING_MAT2_EQ;
               RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2] THEN
  RING_TAC);;

let QGD_INTEGER_MOD_RING_NEG_1 = prove
 (`!n. ~(n = 0)
       ==> ring_neg (integer_mod_ring n) (ring_1 (integer_mod_ring n)) =
           &(n - 1)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV);
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 rem &n = &1:int` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[INT_POS; INT_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN
  REWRITE_TAC[INT_REM_UNIQUE; INT_ABS_NUM] THEN CONJ_TAC THENL
   [DISJ2_TAC THEN
    MP_TAC(ISPECL [`1`; `n:num`] INT_OF_NUM_LE) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN INT_ARITH_TAC;
    CONV_TAC INTEGER_RULE]);;

let EC_GALOIS_REP_INVOLUTION = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n P Q c.
        field k /\ algebraically_closed_field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~(n = 0) /\ ~(ring_char l divides n) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        c IN group_carrier(galois_group(k,l) h) /\
        (!z. z IN ring_carrier l /\ ring_pow l z n = ring_1 l
             ==> c z = ring_inv l z)
        ==> ring_matrix_det (integer_mod_ring n)
              (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) c) =
            ring_neg (integer_mod_ring n) (ring_1 (integer_mod_ring n)) /\
            (c o c = I
             ==> ring_matrix_trace (integer_mod_ring n)
                   (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) c) =
                 ring_0 (integer_mod_ring n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `n:num`; `P:(B#B)option`; `Q:(B#B)option`]
                EC_GALOIS_REP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring n)
      (ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q) c) =
    ring_neg (integer_mod_ring n) (ring_1 (integer_mod_ring n))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `n:num`; `P:(B#B)option`; `Q:(B#B)option`;
                   `c:B->B`] EC_GALOIS_REP_DET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `n:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`l:B ring`; `n:num`; `z:B`; `c:B->B`;
                   `ring_neg (integer_mod_ring n)
                      (ring_1 (integer_mod_ring n))`]
      CYCLOTOMIC_CHARACTER_UNIQUE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; UNIT_GROUP; IN_ELIM_THM;
                   RING_UNIT_NEG; RING_UNIT_1] THEN
      ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[QGD_INTEGER_MOD_RING_NEG_1; NUM_OF_INT_OF_NUM] THEN
    SUBGOAL_THEN `ring_pow l (z:B) n = ring_1 l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_inv l (z:B)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_POW] THEN
    MP_TAC(ISPECL [`l:B ring`; `z:B`; `1`; `n - 1`] RING_POW_ADD) THEN
    ASM_SIMP_TAC[RING_POW_1; ARITH_RULE `~(n = 0) ==> 1 + (n - 1) = n`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC QGD_MAT2_INVOLUTION_TRACE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`c:B->B`; `c:B->B`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; CONJUNCT2 GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Good primes for E over Q through an integral model.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Integral models; inertia groups and Frobenius elements lie in the         *)
(* Galois group; the data of a model of E over Q with integer                *)
(* coefficients.                                                             *)
(* ------------------------------------------------------------------------- *)

let EC_INTEGRAL_MODEL_EXISTS = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6
        ==> ?A1 A2 A3 A4 A6.
                ec_rational_model (a1,a2,a3,a4,a6)
                 (real_of_int A1,real_of_int A2,real_of_int A3,
                  real_of_int A4,real_of_int A6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP EC_INTEGRAL_MODEL) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`u:real`; `b1:int`; `b2:int`; `b3:int`; `b4:int`; `b6:int`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`b1:int`; `b2:int`; `b3:int`; `b4:int`; `b6:int`] THEN
  REWRITE_TAC[ec_rational_model] THEN
  MAP_EVERY EXISTS_TAC [`u:real`; `&0:real`; `&0:real`; `&0:real`] THEN
  ASM_REWRITE_TAC[RATIONAL_NUM]);;

(* Inertia groups and Frobenius elements lie in the Galois group.            *)

let QGC_FROBENIUS_GALOIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v m q f.
        is_frobenius_at (k,l) h (v,m) q f
        ==> f IN group_carrier(galois_group(k,l) h)`,
  SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM]);;

(* Being unramified depends only on the values on the Galois group.          *)

let QGC_UNRAMIFIED_EQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (H:C group) r r' q.
        (!g. g IN group_carrier(galois_group(k,l) h) ==> r' g = r g)
        ==> (galois_rep_unramified_at (k,l) h H r' q <=>
             galois_rep_unramified_at (k,l) h H r q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[galois_rep_unramified_at] THEN
  ASM_MESON_TAC[QGD_INERTIA_GALOIS]);;

(* A rational model with integer coefficients A1,...,A6 of E over Q: the     *)
(* characteristic, the integer discriminant, the Galois group, the images    *)
(* of the Ai, and the change of variables.                                   *)

let QGC_MODEL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 A1 A2 A3 A4 A6.
        field k /\ ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6)
        ==> ring_char k = 0 /\
            ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
            galois_group(rational_field,k) h =
            galois_group(subfield_generated k {},k) I /\
            h(real_of_int A1) = ring_of_int k A1 /\
            h(real_of_int A2) = ring_of_int k A2 /\
            h(real_of_int A3) = ring_of_int k A3 /\
            h(real_of_int A4) = ring_of_int k A4 /\
            h(real_of_int A6) = ring_of_int k A6 /\
            ?u r s t. rational u /\ rational r /\ rational s /\ rational t /\
                      ~(u = &0) /\
                      ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
                      (rational_field,real_of_int A1,real_of_int A2,
                       real_of_int A3,real_of_int A4,real_of_int A6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_rational_model]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real` (X_CHOOSE_THEN `r:real`
   (X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC)))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`;
                 `t:real`; `real_of_int A1`; `real_of_int A2`;
                 `real_of_int A3`; `real_of_int A4`; `real_of_int A6`]
    EC_COV_DISC_NZ) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  MP_TAC(ISPECL [`rational_field`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT_EQ) THEN
  REWRITE_TAC[RATIONAL_FIELD_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]);;

(* ------------------------------------------------------------------------- *)
(* Transport of bases of E[n] and of Tate bases to a model with integer      *)
(* coefficients, with the same matrices on the Galois group of k over        *)
(* its prime field.                                                          *)
(* ------------------------------------------------------------------------- *)

let QGC_GALOIS_TRANSPORT = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 A1 A2 A3 A4 A6 n P Q.
        field k /\ ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6) /\
        ~(n = 0) /\ ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) n (P,Q)
        ==> ring_char k = 0 /\
            ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
            ?P' Q'.
              ec_torsion_basis
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) n (P',Q') /\
              !g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                  ==> ec_galois_rep
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) n (P',Q') g =
                      ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`] QGC_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
                 `a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                 `real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                 `real_of_int A4`; `real_of_int A6`;
                 `u:real`; `r:real`; `s:real`; `t:real`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_COV) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ec_cov_point k ((h:real->A) u,h r,h s,h t) P`;
    `ec_cov_point k ((h:real->A) u,h r,h s,h t) Q`] THEN
  ASM_REWRITE_TAC[]);;

let QGC_TATE_TRANSPORT = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 A1 A2 A3 A4 A6 p P Q.
        field k /\ ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6) /\
        prime p /\ ec_tate_bases (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> ring_char k = 0 /\
            ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
            ?P' Q'.
              ec_tate_bases
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) p (P',Q') /\
              !g. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                  ==> ec_tate_rep
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) p (P',Q') g =
                      ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`] QGC_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
                 `a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                 `real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                 `real_of_int A4`; `real_of_int A6`;
                 `u:real`; `r:real`; `s:real`; `t:real`; `p:num`;
                 `P:num->(A#A)option`; `Q:num->(A#A)option`]
    EC_TATE_REP_COV) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ec_cov_point k ((h:real->A) u,h r,h s,h t) o (P:num->(A#A)option)`;
    `ec_cov_point k ((h:real->A) u,h r,h s,h t) o (Q:num->(A#A)option)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* R5 for E over Q through a model with integer coefficients.                *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_UNRAMIFIED_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 A1 A2 A3 A4 A6 q n P Q.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6) /\
        prime q /\ ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~(n = 0) /\ ~(q divides n) /\
        ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) n (P,Q)
        ==> galois_rep_unramified_at (subfield_generated k {},k) I
             (general_linear_group(integer_mod_ring n))
             (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q)) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `n:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] QGC_GALOIS_TRANSPORT) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `P':(A#A)option` (X_CHOOSE_THEN `Q':(A#A)option`
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `n:num`; `P':(A#A)option`;
                 `Q':(A#A)option`] EC_GALOIS_REP_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  MATCH_MP_TAC QGC_UNRAMIFIED_EQ THEN ASM_REWRITE_TAC[]);;

let EC_GALOIS_REP_FROBENIUS_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 A1 A2 A3 A4 A6 q n P Q v m f.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6) /\
        prime q /\ ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~(n = 0) /\ ~(q divides n) /\
        ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_trace (integer_mod_ring n)
              (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) f) =
            ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                     A4 rem &q,A6 rem &q) rem &n /\
            ring_matrix_det (integer_mod_ring n)
              (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) f) =
            &q rem &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `n:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] QGC_GALOIS_TRANSPORT) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `P':(A#A)option` (X_CHOOSE_THEN `Q':(A#A)option`
     STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP QGC_FROBENIUS_GALOIS) THEN
  FIRST_X_ASSUM(fun th -> DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `n:num`; `P':(A#A)option`;
                 `Q':(A#A)option`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    EC_GALOIS_REP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[ec_trace; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ]);;

let EC_TATE_REP_UNRAMIFIED_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 A1 A2 A3 A4 A6 p q P Q.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6) /\
        prime p /\ prime q /\
        ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ ~(q = p) /\
        ec_tate_bases (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> galois_rep_unramified_at (subfield_generated k {},k) I
             (general_linear_group(padic_integer_ring p))
             (ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`] QGC_TATE_TRANSPORT) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `P':num->(A#A)option` (X_CHOOSE_THEN
     `Q':num->(A#A)option` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `q:num`; `P':num->(A#A)option`;
                 `Q':num->(A#A)option`] EC_TATE_REP_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  MATCH_MP_TAC QGC_UNRAMIFIED_EQ THEN ASM_REWRITE_TAC[]);;

let EC_TATE_REP_FROBENIUS_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 A1 A2 A3 A4 A6 p q P Q v m f.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6) /\
        prime p /\ prime q /\
        ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ ~(q = p) /\
        ec_tate_bases (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_trace (padic_integer_ring p)
              (ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) f) =
            padic_integer_map p
             (ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                       A4 rem &q,A6 rem &q)) /\
            ring_matrix_det (padic_integer_ring p)
              (ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) f) =
            padic_integer_map p (&q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`] QGC_TATE_TRANSPORT) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `P':num->(A#A)option` (X_CHOOSE_THEN
     `Q':num->(A#A)option` STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP QGC_FROBENIUS_GALOIS) THEN
  FIRST_X_ASSUM(fun th -> DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `q:num`; `P':num->(A#A)option`;
                 `Q':num->(A#A)option`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    EC_TATE_REP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[ec_trace; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* a_q does not depend on the good model; bounds; good primes                *)
(* with ec_good_at.                                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: trivial bounds on point counts.                                   *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_CARD_BOUNDS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> FINITE(ec_curve(f,a1,a2,a3,a4,a6)) /\
            1 <= CARD(ec_curve(f,a1,a2,a3,a4,a6)) /\
            CARD(ec_curve(f,a1,a2,a3,a4,a6)) <= 2 * CARD(ring_carrier f) + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_CARD_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= n + 1`; LE_ADD_RCANCEL] THEN
  GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
  MATCH_MP_TAC NSUM_BOUND THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_add f (ring_mul f a1 x) a3:A`;
    `ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) a6)):A`]
    QUADRATIC_FROBENIUS_ROOTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC; SIMP_TAC[]]);;

let EC_TRACE_ABS_LE = prove
 (`!A1 A2 A3 A4 A6 q.
        prime q
        ==> abs(ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                         A4 rem &q,A6 rem &q)) <= &q`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `~(&q:int = &0) /\ &0:int < &q` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `A1 rem &q`; `A2 rem &q`;
                 `A3 rem &q`; `A4 rem &q`; `A6 rem &q`]
    EC_CURVE_CARD_BOUNDS) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               CARD_INTEGER_MOD_RING; IN_INTEGER_MOD_RING_CARRIER;
               INT_REM_POS; INT_LT_REM] THEN
  REWRITE_TAC[ec_trace] THEN ASM_SIMP_TAC[CARD_INTEGER_MOD_RING] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 2: two models with good reduction at q have the same reduced         *)
(* point count, at every prime q.                                            *)
(* ------------------------------------------------------------------------- *)

(* A change of variables over a field, from the equations u^i b_i = ...      *)
(* in the shape of ec_cov's numerators.                                      *)

let QGF_EC_COV_FIELD = prove
 (`!f a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ring_mul f u b1 = ring_add f a1 (ring_mul f (ring_of_num f 2) s) /\
        ring_mul f (ring_pow f u 2) b2 =
        ring_sub f
         (ring_add f (ring_sub f a2 (ring_mul f s a1))
                     (ring_mul f (ring_of_num f 3) r))
         (ring_pow f s 2) /\
        ring_mul f (ring_pow f u 3) b3 =
        ring_add f (ring_add f a3 (ring_mul f r a1))
                   (ring_mul f (ring_of_num f 2) t) /\
        ring_mul f (ring_pow f u 4) b4 =
        ring_sub f
         (ring_add f
           (ring_sub f
             (ring_add f (ring_sub f a4 (ring_mul f s a3))
                         (ring_mul f (ring_of_num f 2) (ring_mul f r a2)))
             (ring_mul f (ring_add f t (ring_mul f r s)) a1))
           (ring_mul f (ring_of_num f 3) (ring_pow f r 2)))
         (ring_mul f (ring_of_num f 2) (ring_mul f s t)) /\
        ring_mul f (ring_pow f u 6) b6 =
        ring_sub f
         (ring_sub f
           (ring_sub f
             (ring_add f
               (ring_add f (ring_add f a6 (ring_mul f r a4))
                           (ring_mul f (ring_pow f r 2) a2))
               (ring_pow f r 3))
             (ring_mul f t a3))
           (ring_pow f t 2))
         (ring_mul f r (ring_mul f t a1))
        ==> ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN
  (W(fun (asl,w) ->
     let l,z = dest_eq w in
     MP_TAC(ISPECL [`f:A ring`; rand(rator l); z; rand l] NTP_DIV_EQ)) THEN
   ANTS_TAC THENL
    [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                  FIELD_IMP_INTEGRAL_DOMAIN] THEN RING_CARRIER_TAC;
     DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]));;

(* Reduction mod q of a change of variables with u a q-unit and r, s, t      *)
(* q-integral between q-integral models.                                     *)

let QGF_REDUCE_COV = prove
 (`!q a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        prime q /\
        rat_pint q a1 /\ rat_pint q a2 /\ rat_pint q a3 /\
        rat_pint q a4 /\ rat_pint q a6 /\
        rat_pint q b1 /\ rat_pint q b2 /\ rat_pint q b3 /\
        rat_pint q b4 /\ rat_pint q b6 /\
        tate_pcov q (u,r,s,t) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> ~(rat_reduce q u = ring_0(integer_mod_ring q)) /\
            ec_cov(integer_mod_ring q,rat_reduce q a1,rat_reduce q a2,
                   rat_reduce q a3,rat_reduce q a4,rat_reduce q a6)
                  (rat_reduce q u,rat_reduce q r,rat_reduce q s,
                   rat_reduce q t) =
            (integer_mod_ring q,rat_reduce q b1,rat_reduce q b2,
             rat_reduce q b3,rat_reduce q b4,rat_reduce q b6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_pcov] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(rat_reduce q u = ring_0(integer_mod_ring q))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MOD_RING_ZERO; RAT_REDUCE_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`q:num`; `1`; `0`; `u:real`; `inv u:real`]
      RAT_PMULT_MUL) THEN
    ASM_SIMP_TAC[RAT_PMULT_0; ADD_CLAUSES; REAL_MUL_RINV] THEN
    MP_TAC(SPECL [`q:num`; `&1:int`] RAT_PMULT_INT) THEN
    ASM_REWRITE_TAC[int_of_num_th; INT_DIVIDES_ONE; INT_OF_NUM_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC
   `ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
    (rational_field,b1,b2,b3,b4,b6)` THEN
  DISCH_THEN(MP_TAC o
    REWRITE_RULE[ec_cov; PAIR_EQ; RATIONAL_FIELD_CLAUSES]) THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  ASM_SIMP_TAC[GMIN_DIV_EQ; REAL_POW_EQ_0] THEN
  STRIP_TAC THEN
  W(fun (asl,w) ->
    let pth = snd(find (fun (_,th) -> concl th = `prime q`) asl) in
    let facts = filter (fun th -> can (term_match [] `rat_pint q (x:real)`)
                                      (concl th)) (map snd asl) in
    let red th =
      CONV_RULE(BINOP_CONV(fun t ->
        CONJUNCT2(RAT_REDUCE_RULE pth facts (rand t))))
       (AP_TERM `rat_reduce q` th) in
    let eqs = filter (fun th -> is_eq(concl th) &&
                                type_of(lhs(concl th)) = `:real`)
                     (map snd asl) in
    MAP_EVERY (fun th -> ASSUME_TAC(red th)) eqs) THEN
  MATCH_MP_TAC QGF_EC_COV_FIELD THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; RAT_REDUCE_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: a_q does not depend on the good model (every prime q).            *)
(* ------------------------------------------------------------------------- *)

let QGF_GOOD_MODEL_TRACE = prove
 (`!q b1 b2 b3 b4 b6 c1 c2 c3 c4 c6.
        prime q /\
        ec_rational_model (b1,b2,b3,b4,b6) (c1,c2,c3,c4,c6) /\
        ec_good_reduction q (b1,b2,b3,b4,b6) /\
        ec_good_reduction q (c1,c2,c3,c4,c6)
        ==> ec_trace(integer_mod_ring q,rat_reduce q c1,rat_reduce q c2,
                     rat_reduce q c3,rat_reduce q c4,rat_reduce q c6) =
            ec_trace(integer_mod_ring q,rat_reduce q b1,rat_reduce q b2,
                     rat_reduce q b3,rat_reduce q b4,rat_reduce q b6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ec_good_reduction] th)) THEN
  SUBGOAL_THEN `~(q = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_SEMISTABLE_PMINIMAL) THEN
  MP_TAC(SPECL [`q:num`; `c1:real`; `c2:real`; `c3:real`; `c4:real`;
                `c6:real`] KODMIN_SEMISTABLE_PMINIMAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_PMULT_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `1`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ec_rational_model (b1,b2,b3,b4,b6) (c1,c2,c3,c4,c6)` THEN
  REWRITE_TAC[ec_rational_model; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
    EC_PMINIMAL_COV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tate_pcov]) THEN
  MP_TAC(SPECL [`q:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
    QGF_REDUCE_COV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_trace] THEN
  REPLICATE_TAC 3 AP_TERM_TAC THEN
  MP_TAC(SPECL [`q:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCE_GROUP_CARRIER) THEN
  MP_TAC(SPECL [`q:num`; `c1:real`; `c2:real`; `c3:real`; `c4:real`;
                `c6:real`] EC_REDUCE_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  REPLICATE_TAC 2 (DISCH_THEN(SUBST1_TAC o SYM)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    fst(strip_comb(lhs(concl th))) = `ec_cov:(int ring#int#int#int#int#int)
                                           ->int#int#int#int
                                           ->int ring#int#int#int#int#int`))
  THEN
  MATCH_MP_TAC EC_COV_CARD_GROUP THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ;
               RAT_REDUCE_IN_CARRIER]);;

let QGF_DISC_INT = prove
 (`!A1 A2 A3 A4 A6.
        ec_disc(rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
                real_of_int A4,real_of_int A6) =
        real_of_int(ec_disc(integer_ring,A1,A2,A3,A4,A6))`,
  REWRITE_TAC[GSYM RATIONAL_FIELD_OF_INT; GXA_EC_DISC_INT_EQ]);;

let QGF_INT_GOOD_REDUCTION = prove
 (`!q A1 A2 A3 A4 A6.
        prime q
        ==> (ec_good_reduction q
              (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
               real_of_int A6) <=>
             ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[ec_good_reduction; RAT_PINT_INT; QGF_DISC_INT;
               RAT_PMULT_INT]);;

let EC_TRACE_INTEGRAL_MODEL_INVARIANT = prove
 (`!A1 A2 A3 A4 A6 B1 B2 B3 B4 B6 q.
        ec_rational_model
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6)
         (real_of_int B1,real_of_int B2,real_of_int B3,real_of_int B4,
          real_of_int B6) /\
        prime q /\
        ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~(&q divides ec_disc(integer_ring,B1,B2,B3,B4,B6))
        ==> ec_trace(integer_mod_ring q,B1 rem &q,B2 rem &q,B3 rem &q,
                     B4 rem &q,B6 rem &q) =
            ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                     A4 rem &q,A6 rem &q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `real_of_int A1`; `real_of_int A2`;
                `real_of_int A3`; `real_of_int A4`; `real_of_int A6`;
                `real_of_int B1`; `real_of_int B2`; `real_of_int B3`;
                `real_of_int B4`; `real_of_int B6`] QGF_GOOD_MODEL_TRACE) THEN
  ASM_SIMP_TAC[QGF_INT_GOOD_REDUCTION; RAT_REDUCE_INT]);;

let EC_TRACE_MODEL_INVARIANT = prove
 (`!a1 a2 a3 a4 a6 A1 A2 A3 A4 A6 B1 B2 B3 B4 B6 q.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int B1,real_of_int B2,real_of_int B3,real_of_int B4,
          real_of_int B6) /\
        prime q /\
        ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~(&q divides ec_disc(integer_ring,B1,B2,B3,B4,B6))
        ==> ec_trace(integer_mod_ring q,B1 rem &q,B2 rem &q,B3 rem &q,
                     B4 rem &q,B6 rem &q) =
            ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                     A4 rem &q,A6 rem &q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_TRACE_INTEGRAL_MODEL_INVARIANT THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                `real_of_int A4`; `real_of_int A6`]
    EC_RATIONAL_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;

let EC_TRACE_GOOD_MODEL_INVARIANT = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 c1 c2 c3 c4 c6 q.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        ec_rational_model (a1,a2,a3,a4,a6) (c1,c2,c3,c4,c6) /\
        prime q /\ ec_good_reduction q (b1,b2,b3,b4,b6) /\
        ec_good_reduction q (c1,c2,c3,c4,c6)
        ==> ec_trace(integer_mod_ring q,rat_reduce q c1,rat_reduce q c2,
                     rat_reduce q c3,rat_reduce q c4,rat_reduce q c6) =
            ec_trace(integer_mod_ring q,rat_reduce q b1,rat_reduce q b2,
                     rat_reduce q b3,rat_reduce q b4,rat_reduce q b6)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QGF_GOOD_MODEL_TRACE THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: R5 with ec_good_at, through an integral model good at q.          *)
(* ------------------------------------------------------------------------- *)

let QGF_GOOD_AT_INTEGRAL_MODEL = prove
 (`!q a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime q /\ ec_good_at q (a1,a2,a3,a4,a6)
        ==> ?A1 A2 A3 A4 A6.
                ec_rational_model (a1,a2,a3,a4,a6)
                 (real_of_int A1,real_of_int A2,real_of_int A3,
                  real_of_int A4,real_of_int A6) /\
                ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_GLOBAL_MINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_GLOBAL_MINIMAL_INTEGER) THEN
  REWRITE_TAC[INTEGER_AS_REAL_OF_INT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `A1:int`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `A2:int`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `A3:int`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `A4:int`) (X_CHOOSE_TAC `A6:int`))))) THEN
  MAP_EVERY EXISTS_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`q:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `real_of_int A1`; `real_of_int A2`;
                `real_of_int A3`; `real_of_int A4`; `real_of_int A6`]
    EC_PMINIMAL_REDUCTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ec_global_minimal (real_of_int A1,real_of_int A2,real_of_int A3,
                         real_of_int A4,real_of_int A6)` THEN
    REWRITE_TAC[ec_global_minimal] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[QGF_INT_GOOD_REDUCTION]);;

let QGF_TRACE_INTEGRAL_GOOD = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 A1 A2 A3 A4 A6 q.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6) /\
        prime q /\ ec_good_reduction q (b1,b2,b3,b4,b6) /\
        ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
        ==> ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                     A4 rem &q,A6 rem &q) =
            ec_trace(integer_mod_ring q,rat_reduce q b1,rat_reduce q b2,
                     rat_reduce q b3,rat_reduce q b4,rat_reduce q b6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`;
                `real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                `real_of_int A4`; `real_of_int A6`; `q:num`]
    EC_TRACE_GOOD_MODEL_INVARIANT) THEN
  ASM_SIMP_TAC[QGF_INT_GOOD_REDUCTION; RAT_REDUCE_INT]);;

let EC_GALOIS_REP_UNRAMIFIED_GOOD_AT = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 q n P Q.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime q /\ ec_good_at q (a1,a2,a3,a4,a6) /\
        ~(n = 0) /\ ~(q divides n) /\
        ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) n (P,Q)
        ==> galois_rep_unramified_at (subfield_generated k {},k) I
             (general_linear_group(integer_mod_ring n))
             (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q)) q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] QGF_GOOD_AT_INTEGRAL_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `q:num`; `n:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] EC_GALOIS_REP_UNRAMIFIED_RATIONAL) THEN
  ASM_REWRITE_TAC[]);;

let EC_GALOIS_REP_FROBENIUS_GOOD_AT = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 q n P Q v m f.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        prime q /\ ec_good_reduction q (b1,b2,b3,b4,b6) /\
        ~(n = 0) /\ ~(q divides n) /\
        ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_trace (integer_mod_ring n)
              (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) f) =
            ec_trace(integer_mod_ring q,rat_reduce q b1,rat_reduce q b2,
                     rat_reduce q b3,rat_reduce q b4,rat_reduce q b6) rem &n /\
            ring_matrix_det (integer_mod_ring n)
              (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) f) =
            &q rem &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] QGF_GOOD_AT_INTEGRAL_MODEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ec_good_at] THEN
    EXISTS_TAC `(b1,b2,b3,b4,b6):real#real#real#real#real` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`;
                `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`]
    QGF_TRACE_INTEGRAL_GOOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `q:num`; `n:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    EC_GALOIS_REP_FROBENIUS_RATIONAL) THEN
  ASM_REWRITE_TAC[]);;

let EC_TATE_REP_UNRAMIFIED_GOOD_AT = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 p q P Q.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime p /\ prime q /\ ec_good_at q (a1,a2,a3,a4,a6) /\ ~(q = p) /\
        ec_tate_bases (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> galois_rep_unramified_at (subfield_generated k {},k) I
             (general_linear_group(padic_integer_ring p))
             (ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)) q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] QGF_GOOD_AT_INTEGRAL_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `p:num`; `q:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`] EC_TATE_REP_UNRAMIFIED_RATIONAL) THEN
  ASM_REWRITE_TAC[]);;

let EC_TATE_REP_FROBENIUS_GOOD_AT = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 p q P Q v m f.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        prime p /\ prime q /\ ec_good_reduction q (b1,b2,b3,b4,b6) /\
        ~(q = p) /\
        ec_tate_bases (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_trace (padic_integer_ring p)
              (ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) f) =
            padic_integer_map p
             (ec_trace(integer_mod_ring q,rat_reduce q b1,rat_reduce q b2,
                       rat_reduce q b3,rat_reduce q b4,rat_reduce q b6)) /\
            ring_matrix_det (padic_integer_ring p)
              (ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) f) =
            padic_integer_map p (&q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] QGF_GOOD_AT_INTEGRAL_MODEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ec_good_at] THEN
    EXISTS_TAC `(b1,b2,b3,b4,b6):real#real#real#real#real` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`;
                `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`]
    QGF_TRACE_INTEGRAL_GOOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `p:num`; `q:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    EC_TATE_REP_FROBENIUS_RATIONAL) THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecgalq_iface;;
type_invention_error := ellport_ecgalq_tie;;
