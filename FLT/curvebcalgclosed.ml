(* ========================================================================= *)
(* Constant field extensions of a curve over an algebraically closed field   *)
(* (k algebraically closed, k' any extension): l and k' are linearly         *)
(* disjoint over k inside l' = k'(l), and the Gauss norm of a lift of places *)
(* with the L-spaces of lifted divisors.                                     *)
(*                                                                           *)
(* Specialization (ALGCLOSED_FINITE_TYPE_SPECIALIZATION): a finitely         *)
(* generated k-subalgebra R of a field, k algebraically closed, has a        *)
(* k-point not killing a given nonzero r: a maximal ideal of R[1/r] has      *)
(* residue field finite over k (Zariski's lemma in                           *)
(* Algebra/nullstellensatz.ml), hence equal to k.                            *)
(*                                                                           *)
(* Absolute irreducibility (MINIMAL_POLYNOMIAL_TRANSCENDENTAL_BASE_CHANGE):  *)
(* for t transcendental over k', an element algebraic over k(t) has the same *)
(* minimal polynomial over k'(t). A factorization over k'(t) maps            *)
(* coefficientwise, by a specialization fixing k(t) on a finite set of       *)
(* fractions (RATFUNC_BASE_CHANGE_SPECIALIZATION_EXISTS), to a factorization *)
(* over k(t) with the same degrees (POLY_FACTOR_SPECIALIZE).                 *)
(*                                                                           *)
(* Linear disjointness (CURVE_BASE_CHANGE_INDEPENDENT_ALGCLOSED): with t     *)
(* separating and y primitive, l = k(t)(y); j t is transcendental over k',   *)
(* and the powers of j y are independent over k'(j t)                        *)
(* (CURVE_BASE_CHANGE_POWERS_INDEPENDENT). A relation sum c_x j(b_x) = 0     *)
(* with c_x in k' gives, coefficient by coefficient in that basis, relations *)
(* over k(t) that a specialization of the c_x turns into a relation over k   *)
(* (RATFUNC_RELATION_SPECIALIZATION).                                        *)
(*                                                                           *)
(* The Gauss norm (CURVE_BASE_CHANGE_ORD_SUM_RATIONAL, at any place of       *)
(* degree 1 over any k): for u k-independent in k' and g in l, dividing by a *)
(* g x0 of least order, the values of the quotients at v give a nonzero      *)
(* constant of k' and the rest lies in the maximal ideal, so sum u_x j(g_x)  *)
(* has order min ord_v(g_x) at any place over v with the same orders on l.   *)
(* Then the coefficients of an element of L'(lp_* d) lie in L(d)             *)
(* (DEST_FRAG_EXTEND_FRAG_OF_INJ for the lifted divisor).                    *)
(*                                                                           *)
(* The fields k, l, k', l' come with homomorphisms h, h', i, j and !c. c IN  *)
(* ring_carrier k ==> j(h c) = h'(i c), as in curvebasechange.ml; the lift   *)
(* of places is a map lp from sets to sets sending places to places; the     *)
(* lifted divisor lp_* d is frag_extend (\v. frag_of (lp v)) d. Some         *)
(* hypotheses are kept where the proofs do not need them.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 30 theorems of this file are kept.  *)

needs "Algebra/nullstellensatz.ml";;
needs "FLT/curvebasechange.ml";;

(* ------------------------------------------------------------------------- *)
(* Specialization over an algebraically closed field                         *)
(* ------------------------------------------------------------------------- *)

(* A nontrivial finite-type algebra a over an algebraically closed field k   *)
(* has a k-point: a ring map a -> k that is a left inverse of the structure  *)
(* map (internal)                                                            *)
let ALGCLOSED_FINITE_TYPE_ALGEBRA_POINT = prove
 (`!(k:A ring) (a:B ring) (i:A->B).
        algebraically_closed_field k /\ finite_type_algebra (k,a) i /\
        ~(trivial_ring a)
        ==> ?g. ring_homomorphism (a,k) g /\
                !c. c IN ring_carrier k ==> g(i c) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_type_algebra]) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `m:B->bool` o
    GEN_REWRITE_RULE I [GSYM MAXIMAL_IDEAL_EXISTS]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `ring_homomorphism(a,quotient_ring a m) (ring_coset a (m:B->bool)) /\
    field(quotient_ring a (m:B->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; FIELD_QUOTIENT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,quotient_ring a m)
      (ring_coset a (m:B->bool) o (i:A->B))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `a:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism (k,quotient_ring a m)
      (ring_coset a (m:B->bool) o (i:A->B))`
  MP_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_NO_PROPER_ALGEBRAIC_EXTENSION THEN
    ASM_REWRITE_TAC[algebraic_extension] THEN
    X_GEN_TAC `y:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:B ring`; `i:A->B`; `m:B->bool`]
      ZARISKI_LEMMA_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
    REWRITE_TAC[integral_extension] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(B->bool)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(f:(B->bool)->A) o ring_coset a (m:B->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring a (m:B->bool)` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[o_THM]]);;

(* A finitely generated k-subalgebra of a field k', k algebraically          *)
(* closed, has a k-point that does not kill a given nonzero element          *)
(* (internal; the weak Nullstellensatz through Zariski's lemma)              *)
let ALGCLOSED_FINITE_TYPE_SPECIALIZATION = prove
 (`!k k' (i:A->C) s r.
        algebraically_closed_field k /\ field_extension (k,k') i /\
        FINITE s /\ s SUBSET ring_carrier k' /\
        r IN ring_carrier
              (subring_generated k' (IMAGE i (ring_carrier k) UNION s)) /\
        ~(r = ring_0 k')
        ==> ?g. ring_homomorphism
                 (subring_generated k' (IMAGE i (ring_carrier k) UNION s),k)
                 g /\
                (!c. c IN ring_carrier k ==> g(i c) = c) /\
                ~(g r = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(r:C) IN ring_carrier k'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `IMAGE (i:A->C) (ring_carrier k) UNION s`]
      RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (i:A->C) (ring_carrier k) SUBSET ring_carrier k'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (k,k') (i:A->C)` THEN
    SIMP_TAC[ring_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subring_generated k'
      (IMAGE (i:A->C) (ring_carrier k) UNION (ring_inv k' r INSERT s))`;
    `i:A->C`] ALGCLOSED_FINITE_TYPE_ALGEBRA_POINT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TRIVIAL_RING_SUBRING_GENERATED;
                 FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[finite_type_algebra] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[SUBSET_UNION];
      ALL_TAC] THEN
    EXISTS_TAC `ring_inv k' r INSERT (s:C->bool)` THEN
    ASM_REWRITE_TAC[FINITE_INSERT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `IMAGE (i:A->C) (ring_carrier k) UNION (ring_inv k' r INSERT s)` THEN
      REWRITE_TAC[SUBSET_UNION] THEN
      MATCH_MP_TAC SUBRING_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_SIMP_TAC[UNION_SUBSET; INSERT_SUBSET; RING_INV];
      MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN REWRITE_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:C->A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `subring_generated k' (IMAGE (i:A->C) (ring_carrier k) UNION s) =
      subring_generated
       (subring_generated k'
         (IMAGE (i:A->C) (ring_carrier k) UNION (ring_inv k' r INSERT s)))
       (IMAGE (i:A->C) (ring_carrier k) UNION s)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN
      SET_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(r:C) IN ring_carrier
      (subring_generated k'
        (IMAGE (i:A->C) (ring_carrier k) UNION (ring_inv k' r INSERT s))) /\
    ring_inv k' r IN ring_carrier
      (subring_generated k'
        (IMAGE (i:A->C) (ring_carrier k) UNION (ring_inv k' r INSERT s)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `IMAGE (i:A->C) (ring_carrier k) UNION s`;
        `IMAGE (i:A->C) (ring_carrier k) UNION (ring_inv k' r INSERT s)`]
        SUBRING_GENERATED_MONO) THEN
      ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[RING_INV; IN_UNION; IN_INSERT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->A)(ring_inv k' r) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `subring_generated k'
       (IMAGE (i:A->C) (ring_carrier k) UNION (ring_inv k' r INSERT s))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `r:C`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated k'
      (IMAGE (i:A->C) (ring_carrier k) UNION (ring_inv k' r INSERT s))`;
    `k:A ring`; `g:C->A`] RING_HOMOMORPHISM_1) THEN
  MP_TAC(ISPECL
   [`subring_generated k'
      (IMAGE (i:A->C) (ring_carrier k) UNION (ring_inv k' r INSERT s))`;
    `k:A ring`; `g:C->A`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPECL [`r:C`; `ring_inv k' r:C`]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Field identities for fractions                                            *)
(* ------------------------------------------------------------------------- *)

let FIELD_FRACTION_ADD = prove
 (`!f a b c d:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(d = ring_0 f)
        ==> ring_add f (ring_div f a b) (ring_div f c d) =
            ring_div f (ring_add f (ring_mul f a d) (ring_mul f b c))
                       (ring_mul f b d)`,
  FIELD_TAC);;

let FIELD_FRACTION_MUL = prove
 (`!f a b c d:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(d = ring_0 f)
        ==> ring_mul f (ring_div f a b) (ring_div f c d) =
            ring_div f (ring_mul f a c) (ring_mul f b d)`,
  FIELD_TAC);;

let FIELD_FRACTION_NEG = prove
 (`!f a b:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> ring_neg f (ring_div f a b) = ring_div f (ring_neg f a) b`,
  FIELD_TAC);;

let FIELD_FRACTION_EQ = prove
 (`!f a b c d:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(d = ring_0 f)
        ==> (ring_div f a b = ring_div f c d <=>
             ring_mul f a d = ring_mul f b c)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN FIELD_TAC);;

let FIELD_FRACTION_MUL_CANCEL = prove
 (`!f a b:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> ring_div f (ring_mul f b a) b = a`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* A localization: f(a)/f(b) |-> g(a)/g(b) when the kernel of f lies         *)
(* inside that of g                                                          *)
(* ------------------------------------------------------------------------- *)

let FIELD_FRACTION_LOCALIZE = prove
 (`!(s:X ring) (l:D ring) (l':E ring) f g.
        field l /\ field l' /\
        ring_homomorphism(s,l) f /\ ring_homomorphism(s,l') g /\
        (!x. x IN ring_carrier s /\ f x = ring_0 l ==> g x = ring_0 l')
        ==> ring_carrier
             (subring_generated l
               {ring_div l (f a) (f b) | a,b |
                a IN ring_carrier s /\ b IN ring_carrier s /\
                ~(g b = ring_0 l')}) =
            {ring_div l (f a) (f b) | a,b |
             a IN ring_carrier s /\ b IN ring_carrier s /\
             ~(g b = ring_0 l')} /\
            ?q. ring_homomorphism
                 (subring_generated l
                   {ring_div l (f a) (f b) | a,b |
                    a IN ring_carrier s /\ b IN ring_carrier s /\
                    ~(g b = ring_0 l')},l') q /\
                !a b. a IN ring_carrier s /\ b IN ring_carrier s /\
                      ~(g b = ring_0 l')
                      ==> q(ring_div l (f a) (f b)) =
                          ring_div l' (g a) (g b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
   (ASSUME `ring_homomorphism(s,l) (f:X->D)`)) THEN
  MP_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
   (ASSUME `ring_homomorphism(s,l') (g:X->E)`)) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!b. b IN ring_carrier s /\ ~((g:X->E) b = ring_0 l')
                    ==> ~((f:X->D) b = ring_0 l)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d. a IN ring_carrier s /\ b IN ring_carrier s /\
              c IN ring_carrier s /\ d IN ring_carrier s /\
              ~((g:X->E) b = ring_0 l') /\ ~(g d = ring_0 l') /\
              ring_div l ((f:X->D) a) (f b) = ring_div l (f c) (f d)
              ==> ring_div l' (g a) (g b) = ring_div l' (g c) (g d)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l':E ring`; `(g:X->E) a`; `(g:X->E) b`; `(g:X->E) c`;
                   `(g:X->E) d`] FIELD_FRACTION_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:D ring`; `(f:X->D) a`; `(f:X->D) b`; `(f:X->D) c`;
                   `(f:X->D) d`] FIELD_FRACTION_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_sub s (ring_mul s a d) (ring_mul s b c):X`) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; ring_sub; RING_ADD; RING_NEG] THEN
    ASM_SIMP_TAC[GSYM ring_sub; RING_SUB_EQ_0; RING_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `dd = {ring_div l ((f:X->D) a) (f b) | a,b |
                    a IN ring_carrier s /\ b IN ring_carrier s /\
                    ~((g:X->E) b = ring_0 l')}` THEN
  SUBGOAL_THEN `!a b. a IN ring_carrier s /\ b IN ring_carrier s /\
                      ~((g:X->E) b = ring_0 l')
                      ==> ring_div l ((f:X->D) a) (f b) IN dd`
  ASSUME_TAC THENL
   [EXPAND_TAC "dd" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(dd:D->bool) subring_of l` ASSUME_TAC THENL
   [REWRITE_TAC[subring_of; SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    EXPAND_TAC "dd" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `ring_0 l:D = ring_div l (f(ring_0 s:X)) (f(ring_1 s))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_DIV_1; RING_0];
        FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL]];
      SUBGOAL_THEN `ring_1 l:D = ring_div l (f(ring_1 s:X)) (f(ring_1 s))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_DIV_1; RING_1];
        FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL]];
      MAP_EVERY X_GEN_TAC [`a:X`; `b:X`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_neg l (ring_div l ((f:X->D) a) (f b)) =
        ring_div l (f(ring_neg s a)) (f b)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[FIELD_FRACTION_NEG];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG]];
      MAP_EVERY X_GEN_TAC [`a:X`; `b:X`] THEN STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC [`c:X`; `d:X`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_add l (ring_div l ((f:X->D) a) (f b)) (ring_div l (f c) (f d)) =
        ring_div l (f(ring_add s (ring_mul s a d) (ring_mul s b c)))
                   (f(ring_mul s b d))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[FIELD_FRACTION_ADD; RING_MUL; RING_ADD];
        FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_MUL; RING_ADD; FIELD_MUL_EQ_0]];
      MAP_EVERY X_GEN_TAC [`a:X`; `b:X`] THEN STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC [`c:X`; `d:X`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mul l (ring_div l ((f:X->D) a) (f b)) (ring_div l (f c) (f d)) =
        ring_div l (f(ring_mul s a c)) (f(ring_mul s b d))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[FIELD_FRACTION_MUL; RING_MUL];
        FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l dd) = (dd:D->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `?q. !a b. a IN ring_carrier s /\ b IN ring_carrier s /\
                         ~((g:X->E) b = ring_0 l')
                         ==> (q:D->E) (ring_div l ((f:X->D) a) (f b)) =
                             ring_div l' (g a) (g b)`
  (X_CHOOSE_TAC `q:D->E`) THENL
   [EXISTS_TAC `\z:D. @w:E. ?a b. a IN ring_carrier s /\
                          b IN ring_carrier s /\
                          ~((g:X->E) b = ring_0 l') /\
                          z = ring_div l ((f:X->D) a) (f b) /\
                          w = ring_div l' (g a) (g b)` THEN
    MAP_EVERY X_GEN_TAC [`a:X`; `b:X`] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `w:E` THEN BETA_TAC THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `c:X` (X_CHOOSE_THEN `d:X`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN MAP_EVERY EXISTS_TAC [`a:X`; `b:X`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `q:D->E` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED] THEN
  UNDISCH_THEN `ring_carrier(subring_generated l dd) = (dd:D->bool)`
   SUBST1_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  EXPAND_TAC "dd" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_DIV THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN `ring_0 l:D = ring_div l (f(ring_0 s:X)) (f(ring_1 s))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_DIV_1; RING_0];
      ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL; RING_DIV_1]];
    SUBGOAL_THEN `ring_1 l:D = ring_div l (f(ring_1 s:X)) (f(ring_1 s))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_DIV_1; RING_1];
      ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL; RING_DIV_1]];
    MAP_EVERY X_GEN_TAC [`a:X`; `b:X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_neg l (ring_div l ((f:X->D) a) (f b)) =
      ring_div l (f(ring_neg s a)) (f b)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FIELD_FRACTION_NEG];
      ASM_SIMP_TAC[RING_NEG; FIELD_FRACTION_NEG]];
    MAP_EVERY X_GEN_TAC [`a:X`; `b:X`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`c:X`; `d:X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add l (ring_div l ((f:X->D) a) (f b)) (ring_div l (f c) (f d)) =
      ring_div l (f(ring_add s (ring_mul s a d) (ring_mul s b c)))
                 (f(ring_mul s b d))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FIELD_FRACTION_ADD; RING_MUL; RING_ADD];
      ASM_SIMP_TAC[RING_MUL; RING_ADD; FIELD_MUL_EQ_0; FIELD_FRACTION_ADD]];
    MAP_EVERY X_GEN_TAC [`a:X`; `b:X`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`c:X`; `d:X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul l (ring_div l ((f:X->D) a) (f b)) (ring_div l (f c) (f d)) =
      ring_div l (f(ring_mul s a c)) (f(ring_mul s b d))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FIELD_FRACTION_MUL; RING_MUL];
      ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; FIELD_FRACTION_MUL]]]);;

let FIELD_FRACTION_LOCALIZE_EXISTS = prove
 (`!(s:X ring) (l:D ring) (l':E ring) f g.
        field l /\ field l' /\
        ring_homomorphism(s,l) f /\ ring_homomorphism(s,l') g /\
        (!x. x IN ring_carrier s /\ f x = ring_0 l ==> g x = ring_0 l')
        ==> ?d q. ring_carrier(subring_generated l d) = d /\
                  ring_homomorphism(subring_generated l d,l') q /\
                  (!a b. a IN ring_carrier s /\ b IN ring_carrier s /\
                         ~(g b = ring_0 l')
                         ==> ring_div l (f a) (f b) IN d /\
                             q(ring_div l (f a) (f b)) =
                             ring_div l' (g a) (g b)) /\
                  (!x. x IN d
                       ==> ?a b. a IN ring_carrier s /\ b IN ring_carrier s /\
                                 ~(g b = ring_0 l') /\
                                 x = ring_div l (f a) (f b))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FIELD_FRACTION_LOCALIZE)
      THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:D->E`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`{ring_div l ((f:X->D) a) (f b) | a,b |
      a IN ring_carrier s /\ b IN ring_carrier s /\
      ~((g:X->E) b = ring_0 l')}`; `q:D->E`] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Specializing a factorization of an irreducible polynomial                 *)
(* coefficientwise                                                           *)
(* ------------------------------------------------------------------------- *)

let POLY_RING_CARRIER_SUBRING_TRANSFER = prove
 (`!(r1:A ring) r2 (s:V->bool) p.
        ring_0 r1 = ring_0 r2 /\ p IN ring_carrier(poly_ring r1 s) /\
        (!m. p m IN ring_carrier r2)
        ==> p IN ring_carrier(poly_ring r2 s)`,
  REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

let POLY_FACTOR_SPECIALIZE = prove
 (`!(l:D ring) s0 s1 d (q:D->D) g0 a b.
        field l /\
        ring_homomorphism(subring_generated l d,l) q /\
        (!x. x IN ring_carrier(subring_generated l d)
             ==> q x IN ring_carrier(subfield_generated l s0)) /\
        (!x. x IN ring_carrier(subfield_generated l s0)
             ==> x IN ring_carrier(subring_generated l d) /\ q x = x) /\
        ring_irreducible (poly_ring (subfield_generated l s0) (:1)) g0 /\
        a IN ring_carrier(poly_ring (subfield_generated l s1) (:1)) /\
        b IN ring_carrier(poly_ring (subfield_generated l s1) (:1)) /\
        (!m. a m IN ring_carrier(subring_generated l d)) /\
        (!m. b m IN ring_carrier(subring_generated l d)) /\
        ring_mul (poly_ring (subfield_generated l s1) (:1)) a b = g0
        ==> ring_unit (poly_ring (subfield_generated l s1) (:1)) a \/
            ring_unit (poly_ring (subfield_generated l s1) (:1)) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "irr")))) THEN
  SUBGOAL_THEN `field(subfield_generated l (s0:D->bool)) /\
                field(subfield_generated l (s1:D->bool))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (a:(1->num)->D) m IN ring_carrier(subfield_generated l s1) /\
        (b:(1->num)->D) m IN ring_carrier(subfield_generated l s1) /\
        (g0:(1->num)->D) m IN ring_carrier(subfield_generated l s0)`
  ASSUME_TAC THENL [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:D->D) o (g0:(1->num)->D) = g0` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:(1->num)->D) IN ring_carrier(poly_ring (subring_generated l d) (:1)) /\
    (b:(1->num)->D) IN ring_carrier(poly_ring (subring_generated l d) (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC POLY_RING_CARRIER_SUBRING_TRANSFER THEN
    EXISTS_TAC `subfield_generated l (s1:D->bool)` THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((q:D->D) o (a:(1->num)->D)) IN
    ring_carrier(poly_ring (subfield_generated l s0) (:1)) /\
    ((q:D->D) o (b:(1->num)->D)) IN
    ring_carrier(poly_ring (subfield_generated l s0) (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC POLY_RING_CARRIER_SUBRING_TRANSFER THEN
    EXISTS_TAC `l:D ring` THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; o_THM] THEN
    (CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `subring_generated l (d:D->bool)` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (poly_ring l (:1)) a b = (g0:(1->num)->D)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (poly_ring (subfield_generated l s1) (:1)) a b =
      ring_mul (poly_ring l (:1)) a (b:(1->num)->D)`
    MP_TAC THENL
     [MATCH_MP_TAC(el 4 (CONJUNCTS POLY_SUBFIELD_GENERATED_CLAUSES)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring (subfield_generated l s0) (:1))
      ((q:D->D) o a) (q o b) = g0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (poly_ring (subfield_generated l s0) (:1))
        ((q:D->D) o a) (q o b) =
      ring_mul (poly_ring l (:1)) (q o a) (q o b)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(el 4 (CONJUNCTS POLY_SUBFIELD_GENERATED_CLAUSES)) THEN
      ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(SPECL [`a:(1->num)->D`; `b:(1->num)->D`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
      (ISPEC `(:1)` (MATCH_MP RING_HOMOMORPHISM_POLY_RINGS
       (ASSUME `ring_homomorphism(subring_generated l d,l) (q:D->D)`)))))) THEN
    ASM_SIMP_TAC[POLY_SUBRING_GENERATED_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring l (:1)) ((q:D->D) o a) (q o b) = (g0:(1->num)->D)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul (poly_ring (subfield_generated l s0) (:1))
        ((q:D->D) o a) (q o b) = g0` THEN
    MATCH_MP_TAC(MESON[]
     `(x:(1->num)->D) = y ==> x = z ==> y = z`) THEN
    MATCH_MP_TAC(el 4 (CONJUNCTS POLY_SUBFIELD_GENERATED_CLAUSES)) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(poly_ring (l:D ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((g0:(1->num)->D) = poly_0 l)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `~((g0:(1->num)->D) =
        ring_0 (poly_ring (subfield_generated l s0) (:1)))` THEN
    REWRITE_TAC[POLY_SUBFIELD_GENERATED_CLAUSES; POLY_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:(1->num)->D) IN ring_carrier(poly_ring l (:1)) /\
    (b:(1->num)->D) IN ring_carrier(poly_ring l (:1)) /\
    ((q:D->D) o a) IN ring_carrier(poly_ring l (:1)) /\
    ((q:D->D) o b) IN ring_carrier(poly_ring l (:1))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_CARRIER_POLY_SUBRING_GENERATED_SUBSET; SUBSET];
      ASM_SMT_TAC[RING_CARRIER_POLY_SUBRING_GENERATED_SUBSET; SUBSET];
      MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `subring_generated l (d:D->bool)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `subring_generated l (d:D->bool)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((a:(1->num)->D) = poly_0 l) /\ ~((b:(1->num)->D) = poly_0 l) /\
    ~((q:D->D) o a = poly_0 l) /\ ~((q:D->D) o b = poly_0 l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (l:D ring) (:1)`; `a:(1->num)->D`;
                   `b:(1->num)->D`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    MP_TAC(ISPECL [`poly_ring (l:D ring) (:1)`;
                   `(q:D->D) o (a:(1->num)->D)`;
                   `(q:D->D) o (b:(1->num)->D)`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:D ring`; `a:(1->num)->D`; `b:(1->num)->D`]
    POLY_DEG_MUL) THEN
  MP_TAC(ISPECL [`l:D ring`; `(q:D->D) o (a:(1->num)->D)`;
                 `(q:D->D) o (b:(1->num)->D)`] POLY_DEG_MUL) THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL; FIELD_IMP_INTEGRAL_DOMAIN;
               el 6 (CONJUNCTS POLY_CLAUSES)] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated l (d:D->bool)`; `l:D ring`; `q:D->D`;
                 `a:(1->num)->D`] POLY_DEG_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`subring_generated l (d:D->bool)`; `l:D ring`; `q:D->D`;
                 `b:(1->num)->D`] POLY_DEG_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL; POLY_DEG_SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  USE_THEN "irr" (MP_TAC o SPECL [`(q:D->D) o (a:(1->num)->D)`;
                                  `(q:D->D) o (b:(1->num)->D)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p ==> r) /\ (q ==> s) ==> p \/ q ==> r \/ s`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `poly_deg l ((q:D->D) o (a:(1->num)->D)) = 0`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM(ISPECL [`l:D ring`; `s0:D->bool`]
        POLY_DEG_SUBFIELD_GENERATED)] THEN
      MATCH_MP_TAC POLY_DEG_UNIT THEN EXISTS_TAC `(:1)` THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg l (a:(1->num)->D) = 0` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated l (s1:D->bool)`; `(:1)`;
                   `a:(1->num)->D`] POLY_DEG_EQ_0_UNIT) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL; POLY_DEG_SUBFIELD_GENERATED;
                    POLY_SUBFIELD_GENERATED_CLAUSES;
                    CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    MESON_TAC[];
    SUBGOAL_THEN `poly_deg l ((q:D->D) o (b:(1->num)->D)) = 0`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM(ISPECL [`l:D ring`; `s0:D->bool`]
        POLY_DEG_SUBFIELD_GENERATED)] THEN
      MATCH_MP_TAC POLY_DEG_UNIT THEN EXISTS_TAC `(:1)` THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg l (b:(1->num)->D) = 0` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated l (s1:D->bool)`; `(:1)`;
                   `b:(1->num)->D`] POLY_DEG_EQ_0_UNIT) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL; POLY_DEG_SUBFIELD_GENERATED;
                    POLY_SUBFIELD_GENERATED_CLAUSES;
                    CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* k'(t) over k(t): a specialization fixing k(t), defined on any finite set  *)
(* ------------------------------------------------------------------------- *)

let TRANSCENDENTAL_POLY_EXTEND_EQ_0 = prove
 (`!k l (h:A->B) t p.
        transcendental_over (k,l) h t /\
        p IN ring_carrier(poly_ring k (:1)) /\
        poly_extend (k,l) h (\v. t) p = ring_0 l
        ==> p = poly_0 k`,
  REWRITE_TAC[transcendental_over; algebraic_over;
              CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
  MESON_TAC[]);;

let TRANSCENDENTAL_OVER_FIELD_EXTENSION_COMPOSE = prove
 (`!k k' l (i:A->C) (h:C->D) t.
        field_extension (k,k') i /\ field_extension (k',l) h /\
        transcendental_over (k',l) h t
        ==> transcendental_over (k,l) (h o i) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[transcendental_over] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`i:A->C`; `h:C->D`; `k:A ring`; `k':C ring`; `l:D ring`;
                 `t:D`] ALGEBRAIC_OVER_FROM_MONOMORPHIC_IMAGE) THEN
  ASM_MESON_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                FIELD_EXTENSION_IMP_HOMOMORPHISM]);;

let SIMPLE_TRANSCENDENTAL_DENOMINATOR = prove
 (`!k' l (h:C->D) t z.
        field_extension (k',l) h /\ t IN ring_carrier l /\ FINITE z /\
        z SUBSET ring_carrier
                  (subfield_generated l (t INSERT IMAGE h (ring_carrier k')))
        ==> ?Q P. Q IN ring_carrier(poly_ring k' (:1)) /\
                  ~(poly_extend (k',l) h (\v. t) Q = ring_0 l) /\
                  !x. x IN z
                      ==> P x IN ring_carrier(poly_ring k' (:1)) /\
                          x = ring_div l
                               (poly_extend (k',l) h (\v. t) (P x))
                               (poly_extend (k',l) h (\v. t) Q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`l:D ring`; `t INSERT IMAGE (h:C->D) (ring_carrier k')`;
                 `z:D->bool`]
    FINITE_SUBSET_SUBFIELD_GENERATED_DENOMINATOR) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
  MP_TAC(ISPECL [`h:C->D`; `k':C ring`; `l:D ring`; `t:D`]
    IMAGE_POLY_EXTEND_1) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; LEFT_AND_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:D`; `Q:(1->num)->C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
    ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_TAC `P:D->(1->num)->C` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MAP_EVERY EXISTS_TAC [`Q:(1->num)->C`; `P:D->(1->num)->C`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:D` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:D`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FIELD_FRACTION_MUL_CANCEL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    EXPAND_TAC "c" THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring k' (:1):((1->num)->C) ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let RATFUNC_BASE_CHANGE_SPECIALIZATION_EXISTS = prove
 (`!k k' l (i:A->C) (h:C->D) t z.
        algebraically_closed_field k /\ field_extension (k,k') i /\
        field_extension (k',l) h /\ transcendental_over (k',l) h t /\
        FINITE z /\
        z SUBSET ring_carrier
                  (subfield_generated l (t INSERT IMAGE h (ring_carrier k')))
        ==> ?d q. ring_homomorphism(subring_generated l d,l) q /\
                  (!x. x IN ring_carrier(subring_generated l d)
                       ==> q x IN ring_carrier
                            (subfield_generated l
                              (t INSERT IMAGE (h o i) (ring_carrier k)))) /\
                  (!x. x IN ring_carrier
                            (subfield_generated l
                              (t INSERT IMAGE (h o i) (ring_carrier k)))
                       ==> x IN ring_carrier(subring_generated l d) /\
                           q x = x) /\
                  z SUBSET ring_carrier(subring_generated l d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (k':C ring) /\ field (l:D ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (k',l) (h:C->D) /\
    ring_homomorphism (k,l) ((h:C->D) o (i:A->C)) /\
    ring_monomorphism (k,k') (i:A->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_COMPOSE;
                  FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:D) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (k,l) ((h:C->D) o (i:A->C)) t`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TRANSCENDENTAL_OVER_FIELD_EXTENSION_COMPOSE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l:D ring`; `h:C->D`; `t:D`; `z:D->bool`]
    SIMPLE_TRANSCENDENTAL_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(1->num)->C` (X_CHOOSE_THEN `P:D->(1->num)->C`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "rep"))))) THEN
  SUBGOAL_THEN `?m0. ~((Q:(1->num)->C) m0 = ring_0 k')`
  (X_CHOOSE_TAC `m0:1->num`) THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(poly_extend (k',l) (h:C->D) (\v:1. t) (Q:(1->num)->C) = ring_0 l)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `Q = poly_0 (k':C ring) :(1->num)->C` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[POLY_0; FUN_EQ_THM]; ASM_SIMP_TAC[POLY_EXTEND_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?cs. FINITE cs /\ cs SUBSET ring_carrier k' /\
         (!m. ~((Q:(1->num)->C) m = ring_0 k') ==> Q m IN cs) /\
         (!x m. x IN z /\ ~((P:D->(1->num)->C) x m = ring_0 k')
                ==> P x m IN cs)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `IMAGE (Q:(1->num)->C) {m | ~(Q m = ring_0 k')} UNION
      UNIONS (IMAGE (\x. IMAGE ((P:D->(1->num)->C) x)
                           {m | ~(P x m = ring_0 k')}) z)` THEN
    REWRITE_TAC[FINITE_UNION; UNION_SUBSET; FINITE_UNIONS; IN_UNION;
                UNIONS_SUBSET; FORALL_IN_IMAGE; IN_UNIONS; EXISTS_IN_IMAGE;
                SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      UNDISCH_TAC `(Q:(1->num)->C) IN ring_carrier(poly_ring k' (:1))` THEN
      SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM];
      ASM_SIMP_TAC[FINITE_IMAGE];
      X_GEN_TAC `x:D` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_IMAGE THEN
      USE_THEN "rep" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th
        (ASSUME `(x:D) IN z`)))) THEN
      SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM];
      ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER];
      ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER];
      MESON_TAC[];
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`; `cs:C->bool`;
                 `(Q:(1->num)->C) m0`]
    ALGCLOSED_FINITE_TYPE_SPECIALIZATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]; ASM_SIMP_TAC[IN_UNION]];
    DISCH_THEN(X_CHOOSE_THEN `ph:C->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k' (:1)) /\
        (!m. ~(p m = ring_0 k')
             ==> p m IN IMAGE (i:A->C) (ring_carrier k) UNION cs)
        ==> p IN ring_carrier(poly_ring (subring_generated k'
                  (IMAGE (i:A->C) (ring_carrier k) UNION cs)) (:1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_RING_CARRIER_SUBRING_TRANSFER THEN
    EXISTS_TAC `k':C ring` THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    X_GEN_TAC `m:1->num` THEN
    ASM_CASES_TAC `(p:(1->num)->C) m = ring_0 k'` THEN
    ASM_REWRITE_TAC[RING_0_IN_SUBRING_GENERATED] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Q:(1->num)->C) IN ring_carrier(poly_ring (subring_generated k'
                  (IMAGE (i:A->C) (ring_carrier k) UNION cs)) (:1)) /\
    (!x. x IN z
         ==> (P:D->(1->num)->C) x IN ring_carrier(poly_ring
              (subring_generated k'
                  (IMAGE (i:A->C) (ring_carrier k) UNION cs)) (:1))) /\
    (!p. p IN ring_carrier(poly_ring k (:1))
         ==> (i:A->C) o p IN ring_carrier(poly_ring (subring_generated k'
                  (IMAGE (i:A->C) (ring_carrier k) UNION cs)) (:1)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_UNION];
      X_GEN_TAC `x:D` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_UNION] THEN
      USE_THEN "rep" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th
        (ASSUME `(x:D) IN z`))));
      X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[o_THM; IN_UNION] THEN REPEAT STRIP_TAC THEN DISJ1_TAC THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN
        ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (subring_generated k'
       (IMAGE (i:A->C) (ring_carrier k) UNION cs)) (:1), l)
     (poly_extend (k',l) (h:C->D) (\v:1. t))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ISPECL
     [`k':C ring`; `IMAGE (i:A->C) (ring_carrier k) UNION cs`; `l:D ring`]
     POLY_EXTEND_FROM_SUBRING_GENERATED)] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (subring_generated k'
       (IMAGE (i:A->C) (ring_carrier k) UNION cs)) (:1), l)
     (\p. poly_extend (k,l) ((h:C->D) o (i:A->C)) (\v:1. t)
            ((ph:C->A) o p))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\p. poly_extend (k,l) ((h:C->D) o (i:A->C)) (\v:1. t)
             ((ph:C->A) o p)) =
      poly_extend (k,l) (h o i) (\v:1. t) o (\p. ph o p)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_RINGS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(poly_ring (subring_generated k'
          (IMAGE (i:A->C) (ring_carrier k) UNION cs)) (:1)) /\
        poly_extend (k',l) (h:C->D) (\v:1. t) x = ring_0 l
        ==> poly_extend (k,l) ((h:C->D) o (i:A->C)) (\v:1. t)
              ((ph:C->A) o x) = ring_0 l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `x = ring_0(poly_ring (subring_generated k'
            (IMAGE (i:A->C) (ring_carrier k) UNION cs)) (:1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[POLY_SUBRING_GENERATED_CLAUSES;
                  CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
      MP_TAC(ISPECL [`k':C ring`; `l:D ring`; `h:C->D`; `t:D`;
                     `x:(1->num)->C`] TRANSCENDENTAL_POLY_EXTEND_EQ_0) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_CARRIER_POLY_SUBRING_GENERATED_SUBSET; SUBSET];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
        check (fun th -> is_abs(rand(concl th)))) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`poly_ring (subring_generated k'
       (IMAGE (i:A->C) (ring_carrier k) UNION cs)) (:1)`;
    `l:D ring`; `l:D ring`; `poly_extend (k',l) (h:C->D) (\v:1. t)`;
    `\p. poly_extend (k,l) ((h:C->D) o (i:A->C)) (\v:1. t)
           ((ph:C->A) o p)`]
   FIELD_FRACTION_LOCALIZE_EXISTS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:D->bool` (X_CHOOSE_THEN `q:D->D`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "key") (LABEL_TAC "el")))))) THEN
  MAP_EVERY EXISTS_TAC [`dd:D->bool`; `q:D->D`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (subring_generated k'
          (IMAGE (i:A->C) (ring_carrier k) UNION cs)) (:1))
        ==> poly_extend (k,l) ((h:C->D) o (i:A->C)) (\v:1. t)
              ((ph:C->A) o p) IN
            ring_carrier (subfield_generated l
              (t INSERT IMAGE (h o i) (ring_carrier k)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBRING_SUBSET_SUBFIELD_GENERATED) THEN
    MP_TAC(ISPECL [`(h:C->D) o (i:A->C)`; `k:A ring`; `l:D ring`; `t:D`]
      IMAGE_POLY_EXTEND_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `subring_generated k'
                 (IMAGE (i:A->C) (ring_carrier k) UNION cs)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k (:1))
        ==> poly_extend (k',l) (h:C->D) (\v:1. t) ((i:A->C) o p) =
            poly_extend (k,l) (h o i) (\v:1. t) p /\
            (ph:C->A) o ((i:A->C) o p) = p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC POLY_EXTEND_COMPOSE_COEFFS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(poly_extend (k,l) ((h:C->D) o (i:A->C)) (\v:1. t)
       ((ph:C->A) o (Q:(1->num)->C)) = ring_0 l)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:D ring`; `(h:C->D) o (i:A->C)`; `t:D`;
                   `(ph:C->A) o (Q:(1->num)->C)`]
      TRANSCENDENTAL_POLY_EXTEND_EQ_0) THEN
    ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `subring_generated k'
                   (IMAGE (i:A->C) (ring_carrier k) UNION cs)` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FUN_EQ_THM; POLY_0; o_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `m0:1->num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:D` THEN DISCH_TAC THEN
    USE_THEN "el" (MP_TAC o C MATCH_MP (ASSUME `(x:D) IN dd`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->C` (X_CHOOSE_THEN `b:(1->num)->C`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "key" (MP_TAC o SPECL [`a:(1->num)->C`; `b:(1->num)->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_DIV_IN_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    X_GEN_TAC `x:D` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:D ring`;
                   `t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k)`;
                   `x:D`] SUBFIELD_GENERATED_QUOTIENTS) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`(h:C->D) o (i:A->C)`; `k:A ring`; `l:D ring`; `t:D`]
      IMAGE_POLY_EXTEND_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:D` (X_CHOOSE_THEN `b:D`
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `A0:(1->num)->A` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
          ASSUME_TAC))
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `B0:(1->num)->A` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
            ASSUME_TAC))
         STRIP_ASSUME_TAC)))) THEN
    USE_THEN "key" (MP_TAC o SPECL [`(i:A->C) o (A0:(1->num)->A)`;
                                    `(i:A->C) o (B0:(1->num)->A)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (k',l) (h:C->D) (\v:1. t) ((i:A->C) o A0) = a /\
      poly_extend (k',l) h (\v:1. t) (i o B0) = b /\
      (ph:C->A) o ((i:A->C) o A0) = A0 /\ ph o (i o B0) = B0`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:D` THEN DISCH_TAC THEN
    USE_THEN "rep" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:D) IN z`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    USE_THEN "key" (MP_TAC o SPECL [`(P:D->(1->num)->C) x`;
                                    `Q:(1->num)->C`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Minimal polynomials over k(t) stay minimal over k'(t)                     *)
(* ------------------------------------------------------------------------- *)

(* For k algebraically closed and t transcendental over k', an element       *)
(* algebraic over k(t) has the same minimal polynomial over k'(t)            *)
(* (internal; by specializing a factorization)                               *)
let MINIMAL_POLYNOMIAL_TRANSCENDENTAL_BASE_CHANGE = prove
 (`!k k' l (i:A->C) (h:C->D) t y.
        algebraically_closed_field k /\ field_extension (k,k') i /\
        field_extension (k',l) h /\ transcendental_over (k',l) h t /\
        y IN ring_carrier l /\
        algebraic_over
            (subfield_generated l (t INSERT IMAGE (h o i) (ring_carrier k)),l)
                I y
        ==> minimal_polynomial
            (subfield_generated l (t INSERT IMAGE h (ring_carrier k')),l) I y =
            minimal_polynomial
                (subfield_generated l
                 (t INSERT IMAGE (h o i) (ring_carrier k)),l) I y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (l:D ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l
      (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k))) SUBSET
    ring_carrier(subfield_generated l (t INSERT IMAGE h (ring_carrier k')))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN REWRITE_TAC[IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:C->bool) SUBSET t
      ==> (a:D) INSERT IMAGE (f:C->D) s SUBSET a INSERT IMAGE f t`) THEN
    ASM_MESON_TAC[FIELD_EXTENSION_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:D->D`;
                 `subfield_generated l
                   (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k))`;
                 `l:D ring`; `y:D`] MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  ABBREV_TAC
   `g0 = minimal_polynomial
          (subfield_generated l
            (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k)),l)
          I y` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC MINIMAL_POLYNOMIAL_UNIQUE THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `algebraic_over (subfield_generated l
        (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k)),l)
        I (y:D)` THEN
    REWRITE_TAC[algebraic_over; poly_extend; CONJUNCT2 SUBFIELD_GENERATED;
                POLY_SUBFIELD_GENERATED_CLAUSES] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `p:(1->num)->D` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC POLY_RING_CARRIER_SUBRING_TRANSFER THEN
    EXISTS_TAC `subfield_generated l
                 (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k))` THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[SUBSET; POLY_MONOMIAL_IN_CARRIER];
    UNDISCH_TAC
     `monic (subfield_generated l
        (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k)))
        (g0:(1->num)->D)` THEN
    REWRITE_TAC[MONIC_SUBFIELD_GENERATED];
    ALL_TAC;
    UNDISCH_TAC
     `poly_extend (subfield_generated l
        (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k)),l) I
        (\v:1. y) (g0:(1->num)->D) = ring_0 l` THEN
    REWRITE_TAC[poly_extend; CONJUNCT2 SUBFIELD_GENERATED]] THEN
  SUBGOAL_THEN
   `(g0:(1->num)->D) IN ring_carrier(poly_ring
      (subfield_generated l (t INSERT IMAGE (h:C->D) (ring_carrier k')))
      (:1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_RING_CARRIER_SUBRING_TRANSFER THEN
    EXISTS_TAC `subfield_generated l
                 (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k))` THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[SUBSET; POLY_MONOMIAL_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~ring_unit (poly_ring (subfield_generated l
       (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k))) (:1))
      (g0:(1->num)->D)`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  REWRITE_TAC[ring_irreducible] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `~((g0:(1->num)->D) = poly_0 (subfield_generated l
         (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k))))` THEN
    REWRITE_TAC[POLY_SUBFIELD_GENERATED_CLAUSES;
                CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES); poly_0;
                POLY_CONST_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED];
    DISCH_TAC THEN
    SUBGOAL_THEN `poly_deg l (g0:(1->num)->D) = 0` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM(ISPECL
        [`l:D ring`; `t INSERT IMAGE (h:C->D) (ring_carrier k')`]
        POLY_DEG_SUBFIELD_GENERATED)] THEN
      MATCH_MP_TAC POLY_DEG_UNIT THEN EXISTS_TAC `(:1)` THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated l
                     (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k))`;
                   `(:1)`; `g0:(1->num)->D`] POLY_DEG_EQ_0_UNIT) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; POLY_DEG_SUBFIELD_GENERATED;
                 FIELD_SUBFIELD_GENERATED] THEN
    UNDISCH_TAC
     `~((g0:(1->num)->D) = poly_0 (subfield_generated l
         (t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k))))` THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:(1->num)->D`; `b:(1->num)->D`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l:D ring`; `i:A->C`; `h:C->D`;
                 `t:D`;
                 `IMAGE (a:(1->num)->D) {m | ~(a m = ring_0 l)} UNION
                  IMAGE (b:(1->num)->D) {m | ~(b m = ring_0 l)}`]
    RATFUNC_BASE_CHANGE_SPECIALIZATION_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      UNDISCH_TAC
       `(a:(1->num)->D) IN ring_carrier(poly_ring (subfield_generated l
          (t INSERT IMAGE (h:C->D) (ring_carrier k'))) (:1))` THEN
      SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM;
               CONJUNCT2 SUBFIELD_GENERATED];
      MATCH_MP_TAC FINITE_IMAGE THEN
      UNDISCH_TAC
       `(b:(1->num)->D) IN ring_carrier(poly_ring (subfield_generated l
          (t INSERT IMAGE (h:C->D) (ring_carrier k'))) (:1))` THEN
      SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM;
               CONJUNCT2 SUBFIELD_GENERATED];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]];
    DISCH_THEN(X_CHOOSE_THEN `d:D->bool` (X_CHOOSE_THEN `q:D->D`
      STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN
   `!m. (a:(1->num)->D) m IN ring_carrier(subring_generated l d) /\
        (b:(1->num)->D) m IN ring_carrier(subring_generated l d)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:1->num` THEN
    UNDISCH_TAC
     `IMAGE (a:(1->num)->D) {m | ~(a m = ring_0 l)} UNION
      IMAGE (b:(1->num)->D) {m | ~(b m = ring_0 l)} SUBSET
      ring_carrier(subring_generated l d)` THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_CASES_TAC `(a:(1->num)->D) m = ring_0 l` THEN
      ASM_SIMP_TAC[RING_0_IN_SUBRING_GENERATED];
      ASM_CASES_TAC `(b:(1->num)->D) m = ring_0 l` THEN
      ASM_SIMP_TAC[RING_0_IN_SUBRING_GENERATED]];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_FACTOR_SPECIALIZE THEN
  MAP_EVERY EXISTS_TAC
   [`t INSERT IMAGE ((h:C->D) o (i:A->C)) (ring_carrier k)`; `d:D->bool`;
    `q:D->D`; `g0:(1->num)->D`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial and sum lemmas                                                 *)
(* ------------------------------------------------------------------------- *)

(* Evaluating a linear combination of polynomials term by term               *)
let POLY_EXTEND_LINEAR_COMBINATION = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (x0:B) (s:X->bool) (c:X->A)
    (P:X->(1->num)->A).
        ring_homomorphism (r,r') f /\ x0 IN ring_carrier r' /\ FINITE s /\
        (!x. x IN s ==> c x IN ring_carrier r) /\
        (!x. x IN s ==> P x IN ring_carrier (poly_ring r (:1)))
        ==> (\m. ring_sum r s (\x. ring_mul r (c x) (P x m))) IN
            ring_carrier (poly_ring r (:1)) /\
            poly_extend (r,r') f (\v. x0)
             (\m. ring_sum r s (\x. ring_mul r (c x) (P x m))) =
            ring_sum r' s
             (\x. ring_mul r' (f(c x)) (poly_extend (r,r') f (\v. x0) (P x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m. ring_sum r s (\x. ring_mul r ((c:X->A) x)
                                 ((P:X->(1->num)->A) x m))) =
    ring_sum (poly_ring r (:1)) s
     (\x. ring_mul (poly_ring r (:1)) (poly_const r (c x)) (P x))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(:1)`;
                   `\x. ring_mul (poly_ring r (:1))
                         (poly_const r ((c:X->A) x))
                         ((P:X->(1->num)->A) x)`; `s:X->bool`] POLY_SUM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; POLY_CONST]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    MP_TAC(ISPECL [`r:A ring`; `(c:X->A) x`; `(P:X->(1->num)->A) x`]
      POLY_MUL_CONST) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POLYNOMIAL] THEN
      ASM_MESON_TAC[RING_POLYNOMIAL];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `(:1)`; `f:A->B`;
                 `(\v. x0):1->B`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ev") THEN
  USE_THEN "ev" (MP_TAC o ISPECL
   [`\x. ring_mul (poly_ring r (:1)) (poly_const r ((c:X->A) x))
                  ((P:X->(1->num)->A) x)`; `s:X->bool`] o
   MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; POLY_CONST]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "ev" (fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_MUL th) o
      lhand o snd)) THEN
  ASM_SIMP_TAC[POLY_CONST] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC POLY_EXTEND_CONST THEN ASM_SIMP_TAC[]);;

(* Swapping a double sum of products                                         *)
let RING_SUM_SWAP_MUL = prove
 (`!(r:A ring) (s:X->bool) (t:Y->bool) (a:X->A) (e:X->Y->A) (f:Y->A).
        FINITE s /\ FINITE t /\
        (!x. x IN s ==> a x IN ring_carrier r) /\
        (!x z. x IN s /\ z IN t ==> e x z IN ring_carrier r) /\
        (!z. z IN t ==> f z IN ring_carrier r)
        ==> ring_sum r s
             (\x. ring_mul r (a x)
                    (ring_sum r t (\z. ring_mul r (e x z) (f z)))) =
            ring_sum r t
             (\z. ring_mul r (ring_sum r s (\x. ring_mul r (a x) (e x z)))
                             (f z))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\x. ring_sum r t
      (\z. ring_mul r ((a:X->A) x) (ring_mul r ((e:X->Y->A) x z)
                                              ((f:Y->A) z))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `\z. ring_mul r ((e:X->Y->A) x z) ((f:Y->A) z)`;
                   `(a:X->A) x`; `t:Y->bool`] RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:Y` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `\x. ring_mul r ((a:X->A) x) ((e:X->Y->A) x z)`;
                 `(f:Y->A) z`; `s:X->bool`] RING_SUM_RMUL) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]);;

(* j(p(t)) = (i o p)(j t) along the square j(h c) = h'(i c)                  *)
let POLY_EXTEND_COMMUTING_SQUARE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) t p.
        ring_homomorphism (k,l) h /\ ring_homomorphism (k',l') h' /\
        ring_homomorphism (k,k') i /\ ring_homomorphism (l,l') j /\
        (!a. a IN ring_carrier k ==> j(h a) = h'(i a)) /\
        t IN ring_carrier l /\ p IN ring_carrier(poly_ring k (:1))
        ==> j(poly_extend (k,l) h (\v. t) p) =
            poly_extend (k',l') h' (\v. j t) (i o p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `(:1)`;
                 `(\v. t):1->B`; `j:B->D`; `p:(1->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l':D ring`; `i:A->C`; `h':C->D`;
                 `(\v. (j:B->D) t):1->D`; `p:(1->num)->A`]
    POLY_EXTEND_COMPOSE_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
  ASM_REWRITE_TAC[o_THM; IN_UNIV] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Specialization of a relation over k(t)                                    *)
(* ------------------------------------------------------------------------- *)

(* A k'-relation among elements of k(t), j t transcendental over k', gives   *)
(* a k-relation whose coefficient at x0 is nonzero                           *)
let RATFUNC_RELATION_SPECIALIZATION = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) t (W:Y->bool) (s:X->bool)
    (c:X->C) (z:Y->X->B) x0.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!a. a IN ring_carrier k ==> j(h a) = h'(i a)) /\
        t IN ring_carrier l /\ transcendental_over (k',l') h' (j t) /\
        FINITE W /\ FINITE s /\ (!x. x IN s ==> c x IN ring_carrier k') /\
        x0 IN s /\ ~(c x0 = ring_0 k') /\
        (!w x. w IN W /\ x IN s
               ==> z w x IN
                   ring_carrier
                    (subfield_generated l (t INSERT IMAGE h (ring_carrier k))))
        /\
        (!w. w IN W
             ==> ring_sum l' s (\x. ring_mul l' (h'(c x)) (j(z w x))) =
                 ring_0 l')
        ==> ?d. (!x. x IN s ==> d x IN ring_carrier k) /\ ~(d x0 = ring_0 k) /\
                !w. w IN W
                    ==> ring_sum l s (\x. ring_mul l (h(d x)) (z w x)) =
                        ring_0 l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tr")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zin")
      (LABEL_TAC "rel"))))))))))))))) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (l,l') (j:B->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w x. w IN W /\ x IN s ==> (z:Y->X->B) w x IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "zin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`;
                 `IMAGE (\p. (z:Y->X->B) (FST p) (SND p))
                        ((W:Y->bool) CROSS (s:X->bool))`]
    FINITE_SUBSET_SUBFIELD_GENERATED_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FINITE_IMAGE; FINITE_CROSS] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(q0:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?P. !w x. w IN W /\ x IN s
              ==> P w x IN ring_carrier(poly_ring k (:1)) /\
                  poly_extend (k,l) (h:A->B) (\v. t) (P w x) =
                  ring_mul l q0 ((z:Y->X->B) w x)`
  (X_CHOOSE_THEN `P:Y->X->(1->num)->A` (LABEL_TAC "P")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:Y`; `x:X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul l q0 ((z:Y->X->B) w x) IN
      IMAGE (poly_extend (k,l) (h:A->B) (\v. t))
            (ring_carrier(poly_ring k (:1)))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t:B`]
        IMAGE_POLY_EXTEND_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> ring_sum l' s
             (\x. ring_mul l' ((h':C->D)((c:X->C) x))
                   (poly_extend (k',l') h' (\v. (j:B->D) t)
                     ((i:A->C) o (P:Y->X->(1->num)->A) w x))) =
            ring_0 l'`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:Y` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul l' ((j:B->D) q0)
       (ring_sum l' s (\x. ring_mul l' ((h':C->D)((c:X->C) x))
                                    (j((z:Y->X->B) w x))))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
          REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`;
                     `(P:Y->X->(1->num)->A) w x`] POLY_EXTEND_COMMUTING_SQUARE)
                         THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "P" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(w:Y) IN W`) (ASSUME `(x:X) IN s`))]) THEN
      SUBGOAL_THEN
       `(j:B->D)(ring_mul l q0 ((z:Y->X->B) w x)) =
        ring_mul l' (j q0) (j(z w x))`
      SUBST1_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
          check (fun th -> concl th = `ring_homomorphism (l,l') (j:B->D)`))
        THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul r a (ring_mul r b c) =
        ring_mul r b (ring_mul r a (c:D))`) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      USE_THEN "rel" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(w:Y) IN W`)]) THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w m. w IN W
          ==> ring_sum k' s
               (\x. ring_mul k' ((c:X->C) x)
                     ((i:A->C)((P:Y->X->(1->num)->A) w x m))) =
              ring_0 k'`
  (LABEL_TAC "coef") THENL
   [MAP_EVERY X_GEN_TAC [`w:Y`; `m:1->num`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `(j:B->D) t`;
                   `s:X->bool`; `c:X->C`;
                   `\x. (i:A->C) o (P:Y->X->(1->num)->A) w x`]
      POLY_EXTEND_LINEAR_COMBINATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\m. ring_sum k' s (\x. ring_mul k' ((c:X->C) x)
                     ((i:A->C)((P:Y->X->(1->num)->A) w x m)))) =
      ring_0(poly_ring k' (:1))`
    MP_TAC THENL
     [USE_THEN "tr" (MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
        [transcendental_over]) THEN
      MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN DISCH_TAC THEN
      REWRITE_TAC[algebraic_over] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        EXISTS_TAC
         `\m. ring_sum k' s (\x. ring_mul k' ((c:X->C) x)
                     ((i:A->C)((P:Y->X->(1->num)->A) w x m)))` THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[POLY_RING_CLAUSES; POLY_0] THEN
      DISCH_THEN(MP_TAC o C AP_THM `m:1->num`) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`; `IMAGE (c:X->C) s`;
                 `(c:X->C) x0`] ALGCLOSED_FINITE_TYPE_SPECIALIZATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    DISCH_THEN(X_CHOOSE_THEN `g:C->A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `\x. (g:C->A)((c:X->C) x)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!x. x IN s ==> (c:X->C) x IN
         ring_carrier (subring_generated k'
          (IMAGE (i:A->C) (ring_carrier k) UNION IMAGE c s))) /\
    (!a. a IN ring_carrier k ==> i a IN
         ring_carrier (subring_generated k'
          (IMAGE (i:A->C) (ring_carrier k) UNION IMAGE (c:X->C) s)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN s ==> (g:C->A)((c:X->C) x) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN ring_carrier (subring_generated k'
             (IMAGE (i:A->C) (ring_carrier k) UNION IMAGE (c:X->C) s)) /\
          v IN ring_carrier (subring_generated k'
             (IMAGE (i:A->C) (ring_carrier k) UNION IMAGE (c:X->C) s))
          ==> (g:C->A)(ring_mul k' u v) = ring_mul k (g u) (g v)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
      check (fun th -> rand(concl th) = `g:C->A`)) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:Y` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m. ring_sum k s
         (\x. ring_mul k ((g:C->A)((c:X->C) x))
                         ((P:Y->X->(1->num)->A) w x m)) = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:1->num` THEN
    USE_THEN "coef" (MP_TAC o AP_TERM `g:C->A` o
      C MATCH_MP (ASSUME `(w:Y) IN W`) o SPECL [`w:Y`; `m:1->num`]) THEN
    MP_TAC(ISPECL
     [`subring_generated k'
        (IMAGE (i:A->C) (ring_carrier k) UNION IMAGE (c:X->C) s)`;
      `k:A ring`; `g:C->A`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `!x. x IN s
          ==> ring_mul k' ((c:X->C) x) ((i:A->C)((P:Y->X->(1->num)->A) w x m))
              IN ring_carrier (subring_generated k'
                  (IMAGE (i:A->C) (ring_carrier k) UNION IMAGE (c:X->C) s))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(P:Y->X->(1->num)->A) w x m IN ring_carrier k`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_SIMP_TAC[SUBRING_SUBRING_GENERATED];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k':C ring`;
      `IMAGE (i:A->C) (ring_carrier k) UNION IMAGE (c:X->C) s`;
      `s:X->bool`;
      `\x. ring_mul k' ((c:X->C) x) ((i:A->C)((P:Y->X->(1->num)->A) w x m))`]
      RING_SUM_SUBRING_GENERATED_GEN)) THEN
    SUBGOAL_THEN
     `{x | x IN s /\
           ring_mul k' ((c:X->C) x) ((i:A->C)((P:Y->X->(1->num)->A) w x m))
           IN ring_carrier (subring_generated k'
                  (IMAGE (i:A->C) (ring_carrier k) UNION IMAGE (c:X->C) s))} =
      s`
    SUBST1_TAC THENL [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUM th) o rand o snd)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(P:Y->X->(1->num)->A) w x m IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `s:X->bool`;
                 `\x. (g:C->A)((c:X->C) x)`;
                 `(P:Y->X->(1->num)->A) w`] POLY_EXTEND_LINEAR_COMBINATION)
                     THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o SYM o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[GSYM POLY_0] THEN
  REWRITE_TAC[MATCH_MP POLY_EXTEND_0
   (ASSUME `ring_homomorphism (k,l) (h:A->B)`)] THEN
  SUBGOAL_THEN
   `ring_sum l s (\x. ring_mul l ((h:A->B)((g:C->A)((c:X->C) x)))
                    (poly_extend (k,l) h (\v. t)
                      ((P:Y->X->(1->num)->A) w x))) =
    ring_mul l q0 (ring_sum l s (\x. ring_mul l (h(g(c x)))
                                     ((z:Y->X->B) w x)))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "P" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(w:Y) IN W`) (ASSUME `(x:X) IN s`))]) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r a (ring_mul r b c) = ring_mul r b (ring_mul r a (c:B))`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Independence of the powers of j y over k'(j t)                            *)
(* ------------------------------------------------------------------------- *)

(* The powers of j y below [k(t)(y):k(t)] stay independent over k'(j t);     *)
(* also j(k(t)) lies in k'(j t)                                              *)
let CURVE_BASE_CHANGE_POWERS_INDEPENDENT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) t y F0 F1.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!a. a IN ring_carrier k ==> j(h a) = h'(i a)) /\
        t IN ring_carrier l /\ transcendental_over (k',l') h' (j t) /\
        F0 = subfield_generated l (t INSERT IMAGE h (ring_carrier k)) /\
        F1 = subfield_generated l' (j t INSERT IMAGE h' (ring_carrier k')) /\
        y IN ring_carrier l /\ algebraic_over (F0,l) I y
        ==> IMAGE j (ring_carrier F0) SUBSET ring_carrier F1 /\
            ring_independent (F1,l') I
             (IMAGE j {ring_pow l y n | n |
                       n < poly_deg F0 (minimal_polynomial (F0,l) I y)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (l,l') (j:B->D) /\
    ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (F0:B ring) /\ field (F1:D ring) /\
    field_extension (F0,l) (I:B->B) /\ field_extension (F1,l') (I:D->D) /\
    field_extension (F0,l') (j:B->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED;
                 FIELD_EXTENSION_FROM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  SUBGOAL_THEN
   `field (subfield_generated l'
     ((j:B->D) t INSERT IMAGE ((h':C->D) o (i:A->C)) (ring_carrier k))) /\
    field_extension (subfield_generated l'
     ((j:B->D) t INSERT IMAGE ((h':C->D) o (i:A->C)) (ring_carrier k)),l')
     (I:D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `F0' = subfield_generated l'
           ((j:B->D) t INSERT
            IMAGE ((h':C->D) o (i:A->C)) (ring_carrier k))` THEN
  SUBGOAL_THEN
   `ring_carrier F0' = IMAGE (j:B->D) (ring_carrier F0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (j:B->D) (t INSERT IMAGE (h:A->B) (ring_carrier k)) =
      j t INSERT IMAGE ((h':C->D) o (i:A->C)) (ring_carrier k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IMAGE_CLAUSES; GSYM IMAGE_o] THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                   `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[INSERT_SUBSET] THEN ASM_SIMP_TAC[FIELD_EXTENSION_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier F0' SUBSET ring_carrier (F1:D ring)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["F0'"; "F1"] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `s SUBSET t ==> (a:D) INSERT s SUBSET a INSERT t`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    ASM_SMT_TAC[FUN_IN_IMAGE; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ring_carrier F0' SUBSET ring_carrier (F1:D ring)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (F0,F0') (j:B->D)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->D`; `F0:B ring`; `l':D ring`;
                   `ring_carrier(F0':D ring)`]
      FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
    EXPAND_TAC "F0'" THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (F0,F1) (j:B->D)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->D`; `F0:B ring`; `l':D ring`;
                   `ring_carrier(F1:D ring)`]
      FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
    EXPAND_TAC "F1" THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (F0,l') (j:B->D) (j y)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `j:B->D`; `F0:B ring`; `l:B ring`; `l':D ring`;
                   `y:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[I_O_ID; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (F0',l') (I:D->D) ((j:B->D) y) /\
    algebraic_over (F1,l') (I:D->D) ((j:B->D) y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`j:B->D`; `I:D->D`; `F0:B ring`; `F0':D ring`;
                     `l':D ring`; `(j:B->D) y`]
        ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
      ASM_REWRITE_TAC[I_O_ID];
      MP_TAC(ISPECL [`j:B->D`; `I:D->D`; `F0:B ring`; `F1:D ring`;
                     `l':D ring`; `(j:B->D) y`]
        ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
      ASM_REWRITE_TAC[I_O_ID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l':D ring`; `i:A->C`; `h':C->D`;
                 `(j:B->D) t`; `(j:B->D) y`]
    MINIMAL_POLYNOMIAL_TRANSCENDENTAL_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`I:D->D`; `F1:D ring`; `l':D ring`; `(j:B->D) y`]
    RING_INDEPENDENT_MINIMAL_POLYNOMIAL_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] RING_INDEPENDENT_MONO) THEN
  SUBGOAL_THEN
   `poly_deg F0 (minimal_polynomial (F0,l) (I:B->B) y) <=
    poly_deg (F1:D ring) (minimal_polynomial (F0',l') I ((j:B->D) y))`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `n:num` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POW]] THEN
  MP_TAC(ISPECL [`I:D->D`; `F0':D ring`; `l':D ring`; `(j:B->D) y`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = minimal_polynomial (F0',l') (I:D->D) ((j:B->D) y)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(q:(1->num)->D) IN ring_carrier(poly_ring l' (:1)) /\
    (!n. q n IN IMAGE (j:B->D) (ring_carrier F0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`F0':D ring`; `l':D ring`; `I:D->D`; `(:1)`;
                     `q:(1->num)->D`] IN_RING_POLYNOMIAL_CARRIER_COMPOSE) THEN
      ASM_SIMP_TAC[I_O_ID; FIELD_EXTENSION_IMP_HOMOMORPHISM];
      GEN_TAC THEN
      REWRITE_TAC[SYM(ASSUME
       `ring_carrier F0' = IMAGE (j:B->D) (ring_carrier F0)`)] THEN
      ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`F0:B ring`; `l':D ring`; `j:B->D`; `q:(1->num)->D`]
    POLY_PREIMAGE_MONOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_polynomial F0 (p:(1->num)->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p:(1->num)->B = poly_0 F0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`F0:B ring`; `l':D ring`; `j:B->D`; `p:(1->num)->B`]
      POLY_EQ_0_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `~(q:(1->num)->D = poly_0 F0')` THEN
    EXPAND_TAC "F0'" THEN REWRITE_TAC[POLY_0; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (F0,l) (I:B->B) (\v:1. y) (p:(1->num)->B) = ring_0 l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                   `poly_extend (F0,l) (I:B->B) (\v:1. y) (p:(1->num)->B)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[POLY_EXTEND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`F0:B ring`; `l:B ring`; `l':D ring`; `I:B->B`; `(:1)`;
                   `(\v. y):1->B`; `j:B->D`; `p:(1->num)->B`]
      POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[I_O_ID] THEN
    SUBGOAL_THEN `(j:B->D) o (\v:1. y) = (\v. j y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`F0:B ring`; `F0':D ring`; `l':D ring`; `j:B->D`;
                   `I:D->D`; `(\v. (j:B->D) y):1->D`; `p:(1->num)->B`]
      POLY_EXTEND_COMPOSE_COEFFS) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; I_O_ID] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `F0:B ring`; `l:B ring`; `y:B`; `p:(1->num)->B`]
    MINIMAL_POLYNOMIAL_DEG_LE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`F0:B ring`; `l':D ring`; `j:B->D`; `p:(1->num)->B`]
    POLY_DEG_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`l':D ring`;
                 `(j:B->D) t INSERT IMAGE (h':C->D) (ring_carrier k')`;
                 `q:(1->num)->D`] POLY_DEG_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The linear disjointness theorems                                          *)
(* ------------------------------------------------------------------------- *)

(* A separating t with j t transcendental over k', and a primitive y         *)
let CURVE_BASE_CHANGE_ALGCLOSED_SETUP = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l'
        ==> ?t y. t IN ring_carrier l /\
                  transcendental_over (k',l') h' (j t) /\
                  y IN ring_carrier l /\
                  algebraic_over
                   (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                   I y /\
                  subring_generated l
                   (y INSERT IMAGE I
                     (ring_carrier
                       (subfield_generated l
                         (t INSERT IMAGE h (ring_carrier k))))) = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    FUNCTION_FIELD_SEPARATING) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`]
    CURVE_BASE_CHANGE_SEPARATING_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`;
                 `subfield_generated l ((t:B) INSERT IMAGE (h:A->B)
                                                (ring_carrier k))`;
                 `l:B ring`] PRIMITIVE_ELEMENT_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`t:B`; `y:B`] THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension]);;

(* The independence statement for given t and y                              *)
let CURVE_BASE_CHANGE_ALGCLOSED_CORE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (b:X->B) t y.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        t IN ring_carrier l /\ transcendental_over (k',l') h' (j t) /\
        y IN ring_carrier l /\
        algebraic_over
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I y /\
        subring_generated l
         (y INSERT IMAGE I
           (ring_carrier
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k))))) =
        l /\
        (!x. b x IN ring_carrier l) /\
        (!s c. FINITE s /\ (!x. x IN s ==> c x IN ring_carrier k) /\
               ring_sum l s (\x. ring_mul l (h(c x)) (b x)) = ring_0 l
               ==> !x. x IN s ==> c x = ring_0 k)
        ==> !s c. FINITE s /\ (!x. x IN s ==> c x IN ring_carrier k') /\
                  ring_sum l' s (\x. ring_mul l' (h'(c x)) (j(b x))) = ring_0
                      l'
                  ==> !x. x IN s ==> c x = ring_0 k'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o ONCE_REWRITE_RULE[GSYM I_THM] o
    check (fun th -> free_in `b:X->B` (concl th) &&
                     length(fst(strip_forall(concl th))) = 2)) THEN
  MAP_EVERY X_GEN_TAC [`s:X->bool`; `c:X->C`] THEN STRIP_TAC THEN
  X_GEN_TAC `x0:X` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(c:X->C) x0 = ring_0 k'` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (l,l') (j:B->D) /\
    ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (subfield_generated l
           ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))) /\
    field_extension
     (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) (I:B->B) /\
    field (subfield_generated l'
     ((j:B->D) t INSERT IMAGE (h':C->D) (ring_carrier k'))) /\
    field_extension
     (subfield_generated l' (j t INSERT IMAGE h' (ring_carrier k')),l')
     (I:D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`; `y:B`;
                 `subfield_generated l ((t:B) INSERT IMAGE (h:A->B)
                                                (ring_carrier k))`;
                 `subfield_generated l' ((j:B->D) t INSERT IMAGE (h':C->D)
                                                (ring_carrier k'))`]
    CURVE_BASE_CHANGE_POWERS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `F0 = subfield_generated l
          ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  ABBREV_TAC
   `F1 = subfield_generated l'
          ((j:B->D) t INSERT IMAGE (h':C->D) (ring_carrier k'))` THEN
  MP_TAC(ISPECL [`I:B->B`; `F0:B ring`; `l:B ring`; `y:B`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `Ys = {ring_pow l (y:B) n | n |
          n < poly_deg F0 (minimal_polynomial (F0,l) (I:B->B) y)}` THEN
  SUBGOAL_THEN
   `FINITE (Ys:B->bool) /\ Ys SUBSET ring_carrier l /\
    ring_span (F0,l) (I:B->B) Ys = ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Ys" THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `F0:B ring`; `l:B ring`; `y:B`]
        MINIMAL_POLYNOMIAL_POWERS_HAS_SIZE) THEN
      ASM_SIMP_TAC[HAS_SIZE];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[RING_POW];
      MP_TAC(ISPECL [`I:B->B`; `F0:B ring`; `l:B ring`;
                     `minimal_polynomial (F0,l) (I:B->B) y`; `y:B`]
        RING_SIMPLE_ALGEBRAIC_EXTENSION_SPAN) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?beta. !x. (!z. z IN Ys ==> (beta:X->B->B) x z IN ring_carrier F0) /\
               (b:X->B) x = ring_sum l Ys (\z. ring_mul l (beta x z) z)`
  (X_CHOOSE_THEN `beta:X->B->B` (LABEL_TAC "beta")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `x:X` THEN
    MP_TAC(ISPECL [`I:B->B`; `F0:B ring`; `l:B ring`; `Ys:B->bool`]
      RING_SPAN_FINITE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(b:X->B) x` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z. z IN Ys ==> (beta:X->B->B) x z IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN Ys
        ==> ring_sum l' s (\x. ring_mul l' ((h':C->D)((c:X->C) x))
                                ((j:B->D)((beta:X->B->B) x z))) =
            ring_0 l'`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_0 (F1:D ring) = ring_0 l'` ASSUME_TAC THENL
     [EXPAND_TAC "F1" THEN REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`F1:D ring`; `l':D ring`; `I:D->D`; `j:B->D`; `Ys:B->bool`;
      `\z. ring_sum l' s (\x. ring_mul l' ((h':C->D)((c:X->C) x))
                                 ((j:B->D)((beta:X->B->B) x z)))`]
      RING_INDEPENDENT_IMAGE_SUM)) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_SMT_TAC[SUBSET];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_SUBRING_SUM THEN
      EXPAND_TAC "F1" THEN REWRITE_TAC[SUBRING_SUBFIELD_GENERATED] THEN
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN
      REWRITE_TAC[SUBRING_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        UNDISCH_TAC
         `IMAGE (j:B->D) (ring_carrier F0) SUBSET ring_carrier F1` THEN
        EXPAND_TAC "F1" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[]];
      GEN_REWRITE_TAC RAND_CONV [SYM(ASSUME
       `ring_sum l' s (\x. ring_mul l' ((h':C->D)((c:X->C) x))
                                   ((j:B->D)((b:X->B) x))) = ring_0 l'`)] THEN
      MP_TAC(ISPECL [`l':D ring`; `s:X->bool`; `Ys:B->bool`;
                     `\x. (h':C->D)((c:X->C) x)`;
                     `\x z. (j:B->D)((beta:X->B->B) x z)`; `j:B->D`]
        RING_SUM_SWAP_MUL) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      USE_THEN "beta" (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
        [CONJUNCT2(SPEC `x:X` th)]) THEN
      MP_TAC(BETA_RULE(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `Ys:B->bool`;
                     `(beta:X->B->B) x`; `\z:B. z`] RING_HOMOMORPHISM_SUM_MUL))
        THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`;
                 `Ys:B->bool`; `s:X->bool`; `c:X->C`;
                 `\w x. (beta:X->B->B) x w`; `x0:X`]
    RATFUNC_RELATION_SPECIALIZATION) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d:X->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `ring_sum l s (\x. ring_mul l ((h:A->B)((d:X->A) x)) ((b:X->B) x)) =
    ring_0 l`
  ASSUME_TAC THENL
   [ALL_TAC;
    REMOVE_THEN "beta" (K ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:X->bool`; `d:X->A`] o
      REWRITE_RULE[I_THM] o check (fun th ->
        try rator(concl th) = `I:bool->bool` with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x0:X`) THEN ASM_REWRITE_TAC[]] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum l s
     (\x. ring_mul l ((h:A->B)((d:X->A) x))
           (ring_sum l Ys (\z. ring_mul l ((beta:X->B->B) x z) z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "beta" (fun th -> REWRITE_TAC[CONJUNCT2(SPEC `x:X` th)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `s:X->bool`; `Ys:B->bool`;
                 `\x. (h:A->B)((d:X->A) x)`; `beta:X->B->B`; `\z:B. z`]
    RING_SUM_SWAP_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SMT_TAC[SUBSET]);;

let CURVE_BASE_CHANGE_INDEPENDENT_ALGCLOSED = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (b:X->B).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        (!x. b x IN ring_carrier l) /\
        (!s c. FINITE s /\ (!x. x IN s ==> c x IN ring_carrier k) /\
               ring_sum l s (\x. ring_mul l (h(c x)) (b x)) = ring_0 l
               ==> !x. x IN s ==> c x = ring_0 k)
        ==> !s c. FINITE s /\ (!x. x IN s ==> c x IN ring_carrier k') /\
                  ring_sum l' s (\x. ring_mul l' (h'(c x)) (j(b x))) = ring_0
                      l'
                  ==> !x. x IN s ==> c x = ring_0 k'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
                     CURVE_BASE_CHANGE_ALGCLOSED_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                       `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `b:X->B`;
                       `t:B`; `y:B`] CURVE_BASE_CHANGE_ALGCLOSED_CORE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two small lemmas: minima and lifted divisors                              *)
(* ------------------------------------------------------------------------- *)

(* an integer-valued function attains its least value on a finite set *)
let FINITE_INT_MIN_EXISTS = prove
 (`!(f:X->int) s.
        FINITE s /\ ~(s = {}) ==> ?x. x IN s /\ !y. y IN s ==> f x <= f y`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`a:X`; `s:X->bool`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:X->bool = {}` THENL
   [ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[INT_LE_REFL];
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:X` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_INSERT] THEN
    ASM_CASES_TAC `(f:X->int) a <= f b` THENL
     [EXISTS_TAC `a:X` THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[INT_LE_REFL; INT_LE_TRANS];
      EXISTS_TAC `b:X` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[INT_LE_TOTAL]]]);;

(* the push-forward of a divisor along a map injective on its places *)
let DEST_FRAG_EXTEND_FRAG_OF_INJ = prove
 (`!(f:A->B) s d a.
        d IN group_carrier(free_abelian_group s) /\ a IN s /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> dest_frag (frag_extend (\x. frag_of (f x)) d) (f a) =
            dest_frag d a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `d IN group_carrier(free_abelian_group (s:A->bool))` THEN
  SPEC_TAC(`d:A frag`,`d:A frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; DEST_FRAG_0;
              DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `a:A = b` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss norm at a place of degree 1 (any k)                             *)
(* ------------------------------------------------------------------------- *)

(* b4 at a rational place v and a place w of l' with ord_w o j = ord_v *)
let CURVE_BASE_CHANGE_ORD_SUM_RATIONAL = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v w (u:X->C) g.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        ring_homomorphism (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        curve_place (k,l) h v /\ curve_place_degree (k,l) h v = 1 /\
        curve_place (k',l') h' w /\
        (!f. f IN ring_carrier l ==> curve_ord l' w (j f) = curve_ord l v f) /\
        (!x. u x IN ring_carrier k') /\
        (!s c. FINITE s /\ (!x. x IN s ==> c x IN ring_carrier k) /\
               ring_sum k' s (\x. ring_mul k' (i(c x)) (u x)) = ring_0 k'
               ==> !x. x IN s ==> c x = ring_0 k) /\
        (!x. g x IN ring_carrier l) /\ FINITE {x | ~(g x = ring_0 l)} /\
        ~(!x. g x = ring_0 l)
        ==> ~(ring_sum l' {x | ~(g x = ring_0 l)}
               (\x. ring_mul l' (h'(u x)) (j(g x))) = ring_0 l') /\
            !x. ~(g x = ring_0 l)
                ==> curve_ord l' w
                     (ring_sum l' {x | ~(g x = ring_0 l)}
                       (\x. ring_mul l' (h'(u x)) (j(g x)))) <=
                    curve_ord l v (g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "ind" o ONCE_REWRITE_RULE[GSYM I_THM] o
    check (fun th -> try fst(dest_var(fst(dest_forall(concl th)))) = "s"
                     with Failure _ -> false)) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[NOT_FORALL_THM] THEN DISCH_THEN(X_CHOOSE_TAC `x1:X`) THEN
  MP_TAC(ISPECL [`\x. curve_ord l v ((g:X->B) x)`;
                 `{x | ~((g:X->B) x = ring_0 l)}`] FINITE_INT_MIN_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `x1:X` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:X` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "min" o REWRITE_RULE[IN_ELIM_THM]))) THEN
  ABBREV_TAC `S = {x | ~((g:X->B) x = ring_0 l)}` THEN
  SUBGOAL_THEN `~((g:X->B) x0 = ring_0 l) /\ g x0 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x0:X) IN S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `a = (g:X->B) x0` THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\ ring_homomorphism (k,l) (h:A->B) /\
    ring_homomorphism (k',l') (h':C->D) /\ ring_homomorphism (l,l') (j:B->D) /\
    ring_monomorphism (k',l') h' /\ ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`field_extension (k,l) (h:A->B)`; `field_extension (k',l') (h':C->D)`;
      `field_extension (l,l') (j:B->D)`] THEN
    SMT_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k' ==> curve_ord l' w ((h':C->D) c) = &0) /\
    (!c. c IN ring_carrier k' ==> (h' c = ring_0 l' <=> c = ring_0 k')) /\
    (!y. y IN ring_carrier l ==> ((j:B->D) y = ring_0 l' <=> y = ring_0 l))`
  STRIP_ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k':C ring`] CURVE_ORD_CONST) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) (ASSUME t)))
   [`ring_homomorphism (k,l) (h:A->B)`; `ring_homomorphism (k',l') (h':C->D)`;
    `ring_homomorphism (k,k') (i:A->C)`; `ring_homomorphism (l,l') (j:B->D)`]
  THEN
  SUBGOAL_THEN `!x. ring_div l ((g:X->B) x) a IN v` ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN ASM_CASES_TAC `(g:X->B) x = ring_0 l` THENL
     [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
        CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_DIV] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                     `(g:X->B) x`; `a:B`] CURVE_ORD_DIV) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "min" (MP_TAC o C MATCH_MP
        (ASSUME `~((g:X->B) x = ring_0 l)`) o SPEC `x:X`) THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?(c:X->A) (e:X->B).
        (!x. c x IN ring_carrier k) /\ (!x. e x IN ring_carrier l) /\
        (!x. e x = ring_0 l \/ &0 < curve_ord l v (e x)) /\
        (!x. (g:X->B) x = ring_mul l (ring_add l (h(c x)) (e x)) a) /\
        ~(c x0 = ring_0 k)`
  (X_CHOOSE_THEN `c:X->A` (X_CHOOSE_THEN `e:X->B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "gdec") ASSUME_TAC)))))) THENL
   [EXISTS_TAC
     `\x. curve_eval (k,l) (h:A->B) v (ring_div l ((g:X->B) x) a)` THEN
    EXISTS_TAC `\x. ring_sub l (ring_div l ((g:X->B) x) a)
                   ((h:A->B)(curve_eval (k,l) h v (ring_div l (g x) a)))` THEN
    REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_DIV; CURVE_EVAL_IN_CARRIER];
      X_GEN_TAC `x:X` THEN
      SUBGOAL_THEN `ring_div l ((g:X->B) x) a IN ring_carrier l`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:X` o
        check (fun th -> is_forall(concl th) &&
                         rand(snd(dest_forall(concl th))) = `v:B->bool`)) THEN
      ABBREV_TAC `y = ring_div l ((g:X->B) x) a` THEN DISCH_TAC THEN
      ASM_CASES_TAC `y = (h:A->B)(curve_eval (k,l) h v y)` THENL
       [DISJ1_TAC THEN
        POP_ASSUM(fun th ->
          GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
        ASM_SIMP_TAC[RING_SUB_REFL];
        DISJ2_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `y:B`;
                       `curve_eval (k,l) (h:A->B) v y`]
          CURVE_EVAL_EQ_CONST) THEN
        ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]];
      X_GEN_TAC `x:X` THEN
      SUBGOAL_THEN
       `(h:A->B)(curve_eval (k,l) h v (ring_div l ((g:X->B) x) a)) IN
        ring_carrier l /\ ring_div l (g x) a IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER; RING_DIV]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_RULE
       `ring_add (r:B ring) p (ring_sub r q p) = q`] THEN
      REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV; CURVE_EVAL_1; FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. (j:B->D)(g x) =
        ring_mul l'
         (ring_add l' ((h':C->D)((i:A->C)((c:X->A) x))) (j((e:X->B) x)))
         (j a)`
  (LABEL_TAC "jg") THENL
   [X_GEN_TAC `x:X` THEN REMOVE_THEN "gdec" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_ADD;
      MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism (l,l') (j:B->D)`);
      MATCH_MP RING_HOMOMORPHISM_ADD
        (ASSUME `ring_homomorphism (l,l') (j:B->D)`)];
    REMOVE_THEN "gdec" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `(!x. (h':C->D)((i:A->C)((c:X->A) x)) IN ring_carrier l') /\
    (!x. h'((u:X->C) x) IN ring_carrier l') /\
    (!x. (j:B->D)((e:X->B) x) IN ring_carrier l') /\
    j a IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l' S (\x. ring_mul l' ((h':C->D)(u x)) ((j:B->D)(g x))) =
    ring_mul l' (j a)
     (ring_add l'
       (h'(ring_sum k' S (\x. ring_mul k' ((i:A->C)((c:X->A) x)) (u x))))
       (ring_sum l' S (\x. ring_mul l' (h'(u x)) (j((e:X->B) x)))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\x. ring_mul k' ((i:A->C)((c:X->A) x)) ((u:X->C) x)`;
                   `S:X->bool`]
      (MATCH_MP RING_HOMOMORPHISM_SUM
        (ASSUME `ring_homomorphism (k',l') (h':C->D)`))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l' S ((h':C->D) o (\x. ring_mul k' ((i:A->C)((c:X->A) x))
                                      ((u:X->C) x))) =
      ring_sum l' S (\x. ring_mul l' (h'(i(c x))) (h'(u x)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[o_THM; MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism (k',l') (h':C->D)`)];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) (ISPEC `l':D ring` RING_SUM_ADD) o
      rand o rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) (ISPEC `l':D ring` RING_SUM_LMUL) o
      rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_ADD];
                    DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    USE_THEN "jg" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:D ring) p (ring_mul r (ring_add r q t) b) =
      ring_mul r b (ring_add r (ring_mul r q p) (ring_mul r p t))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sum k' S (\x. ring_mul k' ((i:A->C)((c:X->A) x)) ((u:X->C) x)) =
      ring_0 k')`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    REMOVE_THEN "ind" (MP_TAC o SPECL [`S:X->bool`; `c:X->A`] o
      REWRITE_RULE[I_THM]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x0:X`) THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "ind" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                 `\x. ring_mul l' ((h':C->D)((u:X->C) x))
                        ((j:B->D)((e:X->B) x))`;
                 `&0:int`; `S:X->bool`] CURVE_ORD_SUM_GT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    ASM_CASES_TAC `(e:X->B) y = ring_0 l` THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism (l,l') (j:B->D)`); RING_MUL_RZERO];
      ALL_TAC] THEN
    ASM_CASES_TAC `(u:X->C) y = ring_0 k'` THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism (k',l') (h':C->D)`); RING_MUL_LZERO];
      ALL_TAC] THEN
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `(h':C->D)((u:X->C) y)`; `(j:B->D)((e:X->B) y)`]
      CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:X` o
      check (fun th -> is_forall(concl th) &&
                       is_disj(snd(dest_forall(concl th))))) THEN
    REWRITE_TAC[ASSUME `~((e:X->B) y = ring_0 l)`] THEN INT_ARITH_TAC;
    DISCH_TAC] THEN
  ABBREV_TAC
   `U = ring_sum k' S (\x. ring_mul k' ((i:A->C)((c:X->A) x)) ((u:X->C) x))`
  THEN
  ABBREV_TAC
   `R = ring_sum l' S (\x. ring_mul l' ((h':C->D)((u:X->C) x))
                             ((j:B->D)((e:X->B) x)))` THEN
  SUBGOAL_THEN `(U:C) IN ring_carrier k' /\ (R:D) IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "R"] THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `(h':C->D) U IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_add l' ((h':C->D) U) R = ring_0 l') /\
    curve_ord l' w (ring_add l' (h' U) R) = &0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [ASM_SIMP_TAC[RING_ADD_RZERO];
      SUBGOAL_THEN `ring_1 l' IN (w:D->bool)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`]
          CURVE_PLACE_IMP) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                     `R:D`; `U:C`; `ring_1 l':D`]
        CURVE_BASE_CHANGE_ORD_UNIT) THEN
      ASM_SIMP_TAC[RING_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul l' ((j:B->D) a) (ring_add l' ((h':C->D) U) R) = ring_0 l') /\
    curve_ord l' w (ring_mul l' (j a) (ring_add l' (h' U) R)) =
    curve_ord l v a`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_ADD] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `(j:B->D) a`; `ring_add l' ((h':C->D) U) R`]
      CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[INT_ADD_RID];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss norm and L-space theorems                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_BASE_CHANGE_ORD_SUM_LE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) lp v (u:X->C) g.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
               ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
        curve_place (k,l) h v /\
        (!x. u x IN ring_carrier k') /\
        (!s c. FINITE s /\ (!x. x IN s ==> c x IN ring_carrier k) /\
               ring_sum k' s (\x. ring_mul k' (i(c x)) (u x)) = ring_0 k'
               ==> !x. x IN s ==> c x = ring_0 k) /\
        (!x. g x IN ring_carrier l) /\ FINITE {x | ~(g x = ring_0 l)} /\
        ~(!x. g x = ring_0 l)
        ==> ~(ring_sum l' {x | ~(g x = ring_0 l)}
               (\x. ring_mul l' (h'(u x)) (j(g x))) = ring_0 l') /\
            !x. ~(g x = ring_0 l)
                ==> curve_ord l' (lp v)
                     (ring_sum l' {x | ~(g x = ring_0 l)}
                       (\x. ring_mul l' (h'(u x)) (j(g x)))) <=
                    curve_ord l v (g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`; `h':C->D`;
    `i:A->C`; `j:B->D`; `v:B->bool`; `(lp:(B->bool)->D->bool) v`;
    `u:X->C`; `g:X->B`] CURVE_BASE_CHANGE_ORD_SUM_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [curve_over]
      (ASSUME `curve_over (k,l) (h:A->B)`)))) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CURVE_BASE_CHANGE_LSPACE_COEFFS = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) lp d (u:X->C) g.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
               ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
        (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
               lp P = lp Q ==> P = Q) /\
        d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
        (!x. u x IN ring_carrier k') /\
        (!s c. FINITE s /\ (!x. x IN s ==> c x IN ring_carrier k) /\
               ring_sum k' s (\x. ring_mul k' (i(c x)) (u x)) = ring_0 k'
               ==> !x. x IN s ==> c x = ring_0 k) /\
        (!x. g x IN ring_carrier l) /\ FINITE {x | ~(g x = ring_0 l)} /\
        ring_sum l' {x | ~(g x = ring_0 l)}
         (\x. ring_mul l' (h'(u x)) (j(g x))) IN
        curve_lspace (k',l') h' (frag_extend (\v. frag_of (lp v)) d)
        ==> !x. g x IN curve_lspace (k,l) h d`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  X_GEN_TAC `y:X` THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(g:X->B) y = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k',l') (h':C->D) ((lp:(B->bool)->D->bool) v)`
  ASSUME_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]
  THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`; `h':C->D`;
    `i:A->C`; `j:B->D`; `lp:(B->bool)->D->bool`; `v:B->bool`;
    `u:X->C`; `g:X->B`] CURVE_BASE_CHANGE_ORD_SUM_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NOT_FORALL_THM] THEN EXISTS_TAC `y:X` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `y:X`))] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term (fun t ->
    is_const t && fst(dest_const t) = "curve_lspace")) o concl)) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM; RING_SUM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(lp:(B->bool)->D->bool) v`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`lp:(B->bool)->D->bool`;
                 `{w | curve_place (k,l) (h:A->B) w}`;
                 `d:(B->bool)frag`; `v:B->bool`]
    DEST_FRAG_EXTEND_FRAG_OF_INJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MATCH_ACCEPT_TAC(INT_ARITH
   `!a b c:int. &0 <= a + c ==> a <= b ==> &0 <= b + c`));;
