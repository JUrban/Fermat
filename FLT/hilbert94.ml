(* ========================================================================= *)
(* Hilbert's Theorem 94 for odd prime degree: if l is a Galois extension of  *)
(* the number field k of odd prime degree p, unramified at every nonzero     *)
(* prime of O_k, then p divides the class number of k                        *)
(* (NUMBER_FIELD_UNRAMIFIED_PRIME_DEGREE_CLASS_NUMBER). No new constant.     *)
(*                                                                           *)
(* Main results: the Galois group of a Galois extension of prime degree p    *)
(* consists of the iterates s^j, j < p, of any nontrivial s                  *)
(* (GALOIS_GROUP_PRIME_DEGREE); for l Galois over k of odd degree, every     *)
(* complex embedding of l that is real on k is real                          *)
(* (COMPLEX_EMBEDDINGS_GALOIS_ODD_REAL), so l has [l:k] times as many        *)
(* infinite places as k (CARD_INFINITE_PLACES_GALOIS_ODD); the m-th powers   *)
(* of the units, for m killing the roots of unity, have no torsion, finite   *)
(* index and q^r cosets of their q-th powers, r the unit rank                *)
(* (NUMBER_FIELD_UNIT_POWERS, NUMBER_FIELD_UNIT_POWERS_IMAGE); the units of  *)
(* O_l fixed by the Galois group come from O_k                               *)
(* (NUMBER_FIELD_GALOIS_FIXED_UNIT); Hilbert's Theorem 92 for odd prime      *)
(* degree: some unit of O_l of norm 1 is not of the form x / s x with x a    *)
(* unit (NUMBER_FIELD_HILBERT_92_PRIME); valuations at conjugate primes      *)
(* (NUMBER_FIELD_IDEAL_VALUATION_CONJUGATE); a nonzero Galois-stable ideal   *)
(* of O_l is extended from O_k when l is unramified over k at every nonzero  *)
(* prime (NUMBER_FIELD_GALOIS_STABLE_IDEAL_UNRAMIFIED).                      *)
(*                                                                           *)
(* Routes. Hilbert 92 is GROUP_CYCLIC_HERBRAND_NORM_ONE of                   *)
(* FLT/herbrand_quotient.ml for the unit group E of O_l and a generator      *)
(* s of the Galois group, with M = E^m and A the image of the m-th powers of *)
(* the units of O_k; the rank condition [M : M^p] = [A : A^p]^p p^(p-1) is   *)
(* r_l + 1 = p (r_k + 1), from the count of infinite places (odd degree: if  *)
(* g is real on k then cnj o g = g o a with a^2 = 1 in a group of odd order, *)
(* so a = I) and the fundamental units (GROUP_INDEX_POW_INDEPENDENT). Then   *)
(* Hilbert 90 (HILBERT_90_CYCLIC of Library/galois.ml) writes the unit eta   *)
(* of Hilbert 92 as y / s y with y in O_l after scaling, the ideal y O_l is  *)
(* Galois-stable, so it is j O_l for an ideal j of O_k (ramification index   *)
(* 1, transitivity of the Galois group on the primes above a prime,          *)
(* ideal_of_valuations). If p did not divide the class number, j would be    *)
(* principal (NUMBER_FIELD_IDEAL_EXTENSION_PRINCIPAL_COPRIME), j = b O_k,    *)
(* y = h(b) u with u a unit and eta = u / s u, a contradiction.              *)
(*                                                                           *)
(* Use: Kummer's lemma by the self-contained route (Herbrand quotient,       *)
(* Hilbert's Theorems 90, 92 and 94; no class field theory).                 *)
(*                                                                           *)
(* Uses (the needs lines): FLT/herbrand_quotient.ml (indices, Herbrand       *)
(* quotients); Library/galois.ml (Galois groups, HILBERT_90_CYCLIC);         *)
(* Library/ring_groups.ml (unit groups); ANT/infinite_places.ml (complex     *)
(* embeddings, infinite places); ANT/unit_theorem.ml (roots of unity,        *)
(* fundamental units); ANT/dedekind_valuation.ml (ideal_of_valuations);      *)
(* ANT/relative_split.ml, ANT/splitting_types.ml and ANT/nf_decomposition.ml *)
(* (primes above a prime, unramified, the Galois action on primes);          *)
(* ANT/class_group_maps.ml (extension of ideals and class numbers).          *)
(* ========================================================================= *)

needs "Library/galois.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/class_group_maps.ml";;
needs "FLT/herbrand_quotient.ml";;
needs "Library/galois_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Galois groups of prime degree.                                            *)
(* ------------------------------------------------------------------------- *)

(* Powers in the symmetric group and the Galois group are iterates.          *)
let SYMMETRIC_GROUP_POW_ITER = prove
 (`!s (f:A->A). group_pow (symmetric_group s) f = \n. ITER n f`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN BETA_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; SYMMETRIC_GROUP; ITER_POINTLESS]);;

let GALOIS_GROUP_POW_ITER = prove
 (`!(h:A->B) k l f. group_pow (galois_group (k,l) h) f = \n. ITER n f`,
  REWRITE_TAC[galois_group; GROUP_POW_SUBGROUP_GENERATED;
              SYMMETRIC_GROUP_POW_ITER]);;

(* A Galois extension of prime degree p has a cyclic Galois group: for any   *)
(* nontrivial s, the iterates s^j, j < p, with s^p = I.                      *)
let GALOIS_GROUP_PRIME_DEGREE = prove
 (`!(h:A->B) k l p s.
        galois_extension (k,l) h /\ finite_extension (k,l) h /\
        prime p /\ extension_degree (k,l) h = p /\
        s IN group_carrier (galois_group (k,l) h) /\ ~(s = I)
        ==> group_carrier (galois_group (k,l) h) =
            IMAGE (\j. ITER j s) {j | j < p} /\
            (!i j. i < p /\ j < p /\ ITER i s = ITER j s ==> i = j) /\
            ITER p s = I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:num`]
    GALOIS_GROUP_PRIME_DEGREE_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Gal = galois_group (k:A ring,l:B ring) h` THEN
  SUBGOAL_THEN `group_pow Gal (s:B->B) = (\n. ITER n s) /\ group_id Gal = I`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Gal" THEN REWRITE_TAC[GALOIS_GROUP_POW_ITER; GALOIS_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Gal:(B->B)group`; `s:B->B`] CYCLIC_PRIME_ORDER_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Gal:(B->B)group`; `s:B->B`] FINITE_CYCLIC_GROUP_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ITER i (s:B->B) = ITER j s` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `0`]) THEN
    REWRITE_TAC[ITER_POINTLESS] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Infinite places in Galois extensions of odd degree.                       *)
(* ------------------------------------------------------------------------- *)

(* In a Galois extension with a Galois group of odd order, every complex     *)
(* embedding of l that is real on k is real.                                 *)
let COMPLEX_EMBEDDINGS_GALOIS_ODD_REAL = prove
 (`!(h:A->B) k l g.
        number_field l /\ galois_extension (k,l) h /\
        ODD(CARD(group_carrier(galois_group (k,l) h))) /\
        g IN complex_embeddings l /\
        (!x. x IN ring_carrier k ==> real(g(h x)))
        ==> g IN real_embeddings l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group (k,l) (h:A->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[complex_embeddings; IN_ELIM_THM]
    o check (fun th ->
      concl th = `(g:B->complex) IN complex_embeddings l`)) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (k,l) (h:A->B)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN
  MP_TAC(ISPECL [`h:A->B`; `g:B->complex`; `k:A ring`; `l:B ring`;
                 `complex_ring`]
    GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_NORMAL) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; INTEGRAL_DOMAIN_COMPLEX_RING] THEN
  DISCH_THEN(MP_TAC o SPEC `RESTRICTION (ring_carrier l) (cnj o (g:B->complex))`
    o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[BIJ; SURJ]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL; o_THM] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `g:B->complex`] COMPLEX_EMBEDDINGS_CNJ) THEN
      ASM_SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; o_THM; GSYM REAL_CNJ]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l ==> (g:B->complex)(a x) = cnj(g x)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `RESTRICTION (ring_carrier l) ((g:B->complex) o a) =
      RESTRICTION (ring_carrier l) (cnj o g)` THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; o_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
    concl th = `(a:B->B) IN group_carrier(galois_group (k,l) (h:A->B))`)) THEN
  SUBGOAL_THEN `!x:B. a(a x) = x` ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
     [MP_TAC(ISPECL [`l:B ring`; `g:B->complex`]
        COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o
        REWRITE_RULE[ring_monomorphism] o CONJUNCT1) THEN
      ASM_SMT_TAC[PERMUTES_IN_IMAGE; CNJ_CNJ];
      ASM_SMT_TAC[permutes]];
    ALL_TAC] THEN
  SUBGOAL_THEN `a = group_id(galois_group (k,l) (h:A->B))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_ELEMENT_ORDER_EQ_1] THEN
    MP_TAC(ISPECL [`galois_group (k,l) (h:A->B)`; `a:B->B`; `2`]
      GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_POW_ITER;
                    CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    SUBGOAL_THEN `ITER 2 (a:B->B) = a o a` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN
      REWRITE_TAC[num_CONV `2`; num_CONV `1`; ITER];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`galois_group (k,l) (h:A->B)`; `a:B->B`]
      GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_element_order (galois_group (k,l) (h:A->B)) a divides
                 2` THEN
    UNDISCH_TAC `ODD(CARD(group_carrier(galois_group (k,l) (h:A->B))))` THEN
    SPEC_TAC(`CARD(group_carrier(galois_group (k,l) (h:A->B)))`,`n:num`) THEN
    SPEC_TAC(`group_element_order (galois_group (k,l) (h:A->B)) a`,`d:num`) THEN
    REWRITE_TAC[GSYM COPRIME_2; coprime] THEN MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `RESTRICTION (ring_carrier l) ((g:B->complex) o a) =
    RESTRICTION (ring_carrier l) (cnj o g)` THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP); I_O_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]);;

(* Counting embeddings in fibres over those of k.                            *)
let CARD_COMPLEX_REAL_EMBEDDINGS_EXTENSION = prove
 (`!(h:A->B) k l.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h
        ==> CARD(complex_embeddings l) =
            extension_degree (k,l) h * CARD(complex_embeddings k) /\
            (galois_extension (k,l) h /\ ODD(extension_degree (k,l) h)
             ==> CARD(real_embeddings l) =
                 extension_degree (k,l) h * CARD(real_embeddings k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `fib = \gk:A->complex.
            {g:B->complex | g IN complex_embeddings l /\
                            RESTRICTION (ring_carrier k) (g o h) = gk}` THEN
  SUBGOAL_THEN
   `!gk. gk IN complex_embeddings k
          ==> (fib:(A->complex)->(B->complex)->bool) gk HAS_SIZE
              extension_degree (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fib" THEN ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_ABOVE_HAS_SIZE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings l
        ==> RESTRICTION (ring_carrier k) (g o (h:A->B)) IN complex_embeddings k`
  ASSUME_TAC THENL
   [REWRITE_TAC[complex_embeddings; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(g:B->complex) o (h:A->B)` THEN
    SIMP_TAC[RESTRICTION; o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET complex_embeddings k
        ==> UNIONS {(fib:(A->complex)->(B->complex)->bool) gk | gk IN s}
            HAS_SIZE CARD s * extension_degree (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_SIZE_UNIONS THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[HAS_SIZE] THEN
      ASM_MESON_TAC[FINITE_SUBSET; FINITE_COMPLEX_EMBEDDINGS];
      ASM SET_TAC[];
      EXPAND_TAC "fib" THEN SET_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `complex_embeddings l =
      UNIONS {(fib:(A->complex)->(B->complex)->bool) gk |
              gk IN complex_embeddings k}`
    SUBST1_TAC THENL
     [EXPAND_TAC "fib" THEN REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM] THEN
      X_GEN_TAC `g:B->complex` THEN EQ_TAC THENL
       [DISCH_TAC THEN
        EXISTS_TAC
         `{g':B->complex | g' IN complex_embeddings l /\
                           RESTRICTION (ring_carrier k) (g' o (h:A->B)) =
                           RESTRICTION (ring_carrier k) (g o h)}` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        MESON_TAC[]];
      ASM_SMT_TAC[HAS_SIZE; SUBSET_REFL; MULT_SYM]];
    STRIP_TAC THEN
    SUBGOAL_THEN
     `real_embeddings l =
      UNIONS {(fib:(A->complex)->(B->complex)->bool) gk |
              gk IN real_embeddings k}`
    SUBST1_TAC THENL
     [EXPAND_TAC "fib" THEN REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM] THEN
      X_GEN_TAC `g:B->complex` THEN EQ_TAC THENL
       [DISCH_TAC THEN
        EXISTS_TAC
         `{g':B->complex | g' IN complex_embeddings l /\
                           RESTRICTION (ring_carrier k) (g' o (h:A->B)) =
                           RESTRICTION (ring_carrier k) (g o h)}` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        UNDISCH_TAC `(g:B->complex) IN real_embeddings l` THEN
        REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN EXISTS_TAC
         `RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B))` THEN
        ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
        UNDISCH_TAC `ring_homomorphism (k,l) (h:A->B)` THEN
        SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `s:(B->complex)->bool` MP_TAC) THEN
        DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
        DISCH_THEN(X_CHOOSE_THEN `gk:A->complex` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `(g:B->complex) IN s` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        STRIP_TAC THEN MATCH_MP_TAC COMPLEX_EMBEDDINGS_GALOIS_ODD_REAL THEN
        MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
            GALOIS_EXTENSION_EQ_CARD) THEN
          ASM_SMT_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
          X_GEN_TAC `x:A` THEN DISCH_TAC THEN
          UNDISCH_TAC `(gk:A->complex) IN real_embeddings k` THEN
          REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN
          DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
          ASM_SIMP_TAC[RESTRICTION; o_THM]]];
      FIRST_X_ASSUM(MP_TAC o SPEC `real_embeddings (k:A ring)`) THEN
      REWRITE_TAC[real_embeddings; SUBSET_RESTRICT] THEN
      REWRITE_TAC[GSYM real_embeddings] THEN
      SIMP_TAC[HAS_SIZE; MULT_SYM]]]);;

(* For l Galois over k of odd degree, CARD(infinite places of l) = [l:k]     *)
(* CARD(infinite places of k).                                               *)
let CARD_INFINITE_PLACES_GALOIS_ODD = prove
 (`!(h:A->B) k l.
        number_field k /\ number_field l /\ galois_extension (k,l) h /\
        ODD(extension_degree (k,l) h)
        ==> CARD(infinite_places l) =
            extension_degree (k,l) h * CARD(infinite_places k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    CARD_COMPLEX_REAL_EMBEDDINGS_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPEC `k:A ring` CARD_INFINITE_PLACES) THEN
  MP_TAC(ISPEC `l:B ring` CARD_INFINITE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `2 * x = 2 * y ==> x = y`) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC NUM_RING);;

(* ------------------------------------------------------------------------- *)
(* Powers of units, and the units fixed by the Galois group.                 *)
(* ------------------------------------------------------------------------- *)

(* The m-th powers of the units, for m killing the roots of unity, form a    *)
(* torsion-free subgroup M of finite index with [M : M^q] = q^r, r the unit  *)
(* rank.                                                                     *)
let NUMBER_FIELD_UNIT_POWERS = prove
 (`!(l:B ring) m q M.
        number_field l /\ ~(m = 0) /\ ~(q = 0) /\
        (!x. x IN ring_carrier l /\ (?n. 1 <= n /\ ring_pow l x n = ring_1 l)
             ==> ring_pow l x m = ring_1 l) /\
        M = {group_pow (unit_group(ring_of_integers l)) u m | u |
             u IN group_carrier(unit_group(ring_of_integers l))}
        ==> M subgroup_of unit_group(ring_of_integers l) /\
            FINITE {right_coset (unit_group(ring_of_integers l)) M x | x |
                    x IN group_carrier(unit_group(ring_of_integers l))} /\
            (!x n. x IN M /\ 1 <= n /\
                   group_pow (unit_group(ring_of_integers l)) x n = ring_1 l
                   ==> x = ring_1 l) /\
            FINITE {right_coset (unit_group(ring_of_integers l))
                     {group_pow (unit_group(ring_of_integers l)) x q | x IN M}
                     y | y | y IN M} /\
            CARD {right_coset (unit_group(ring_of_integers l))
                   {group_pow (unit_group(ring_of_integers l)) x q | x IN M}
                   y | y | y IN M} =
            q EXP (CARD(infinite_places l) - 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `M:B->bool`)) THEN
  ABBREV_TAC `E = unit_group(ring_of_integers(l:B ring))` THEN
  SUBGOAL_THEN
   `abelian_group (E:B group) /\ group_id E = ring_1 l /\
    (!x:B. x IN group_carrier E <=> ring_unit (ring_of_integers l) x) /\
    (!x:B. x IN group_carrier E ==> x IN ring_carrier l) /\
    (!x:B n. x IN group_carrier E ==> group_pow E x n = ring_pow l x n) /\
    (!x y:B. x IN group_carrier E /\ y IN group_carrier E
             ==> group_mul E x y = ring_mul l x y)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    REWRITE_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP_POW; UNIT_GROUP;
                RING_OF_INTEGERS; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_FUNDAMENTAL_UNITS o
    check (fun th -> concl th = `number_field (l:B ring)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` MP_TAC) THEN
  REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "indep") (LABEL_TAC "rep")))) THEN
  SUBGOAL_THEN `!v:B. v IN t ==> v IN group_carrier E` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* Powers of products of powers *)
  SUBGOAL_THEN
   `!n:B->int.
        group_sum E t (\v. group_zpow E (group_pow E v m) (n v)) =
        group_pow E (group_sum E t (\v. group_zpow E v (n v))) m /\
        group_sum E t (\v. group_zpow E (group_pow E v m) (n v)) =
        group_sum E t (\v. group_zpow E v (&m * n v))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `group_sum E t (\v. group_zpow E (group_pow E v m) ((n:B->int) v)) =
      group_sum E t (\v. group_zpow E v (&m * n v))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_NPOW];
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC ABELIAN_GROUP_SUM_ZPOW_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:B group`; `\v:B. group_pow E v m`; `t:B->bool`; `q:num`;
                 `M:B->bool`] GROUP_INDEX_POW_INDEPENDENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW] THEN CONJ_TAC THENL
     [X_GEN_TAC `n:B->int` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "indep" (MP_TAC o SPEC `\v:B. &m * (n:B->int) v`) THEN
      ANTS_TAC THENL [REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "M" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `y:B` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
        USE_THEN "rep" (MP_TAC o SPEC `u:B`) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `n:B->int`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
            SUBST_ALL_TAC)))) THEN
        EXISTS_TAC `n:B->int` THEN
        TRANS_TAC EQ_TRANS
         `group_pow E (group_sum E t (\v. group_zpow E v ((n:B->int) v))) m`
        THEN CONJ_TAC THENL
         [ALL_TAC;
          FIRST_X_ASSUM(MP_TAC o SPEC `n:B->int` o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `group_pow (E:B group)`)) (concl th) &&
            is_conj(snd(dest_forall(concl th))))) THEN
          MESON_TAC[]] THEN
        SUBGOAL_THEN
         `group_sum E t (\v. group_zpow E v ((n:B->int) v)) IN
          group_carrier E`
        ASSUME_TAC THENL [REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN
         `group_sum E t (\v. group_zpow E v ((n:B->int) v)) IN
          ring_carrier l`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL_POW] THEN
        SUBGOAL_THEN `ring_pow l (z:B) m = ring_1 l` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_POW];
        DISCH_THEN(X_CHOOSE_THEN `n:B->int` SUBST1_TAC) THEN
        EXISTS_TAC `group_sum E t (\v. group_zpow E v ((n:B->int) v))` THEN
        REWRITE_TAC[GROUP_SUM] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n:B->int` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `group_pow (E:B group)`)) (concl th) &&
          is_conj(snd(dest_forall(concl th))))) THEN
        MESON_TAC[]]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
   `!x y:B. x IN group_carrier E /\ y IN group_carrier E
            ==> group_mul E x y = ring_mul l x y`)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
   `!x:B n. x IN group_carrier E ==> group_pow E x n = ring_pow l x n`)) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`E:B group`; `m:num`]
      FINITELY_GENERATED_ABELIAN_GROUP_MOD_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "E" THEN
      ASM_SIMP_TAC[NUMBER_FIELD_UNIT_GROUP_FINITELY_GENERATED];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `S:B->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (right_coset E (M:B->bool)) S` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_mul (E:B group)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:B) IN group_carrier E /\ (y:B) IN group_carrier E`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; GROUP_POW] THEN
    SUBGOAL_THEN
     `group_div E (group_mul E a (group_pow E y m)) a = group_pow E (y:B) m`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`E:B group`; `group_mul E a (group_pow E y m):B`;
                     `a:B`; `group_pow E (y:B) m`] ABELIAN_GROUP_DIV_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; SIMP_TAC[]];
      ALL_TAC] THEN
    EXPAND_TAC "M" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `n:num`] THEN EXPAND_TAC "M" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `x:B = group_pow E u m`)) THEN
  UNDISCH_TAC `group_pow E (group_pow E (u:B) m) n = ring_1 l` THEN
  EXPAND_TAC "E" THEN REWRITE_TAC[UNIT_GROUP_POW; RING_OF_INTEGERS] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ASSUME
   `!x:B. x IN ring_carrier l /\ (?n. 1 <= n /\ ring_pow l x n = ring_1 l)
          ==> ring_pow l x m = ring_1 l`) THEN
  ASM_SIMP_TAC[] THEN EXISTS_TAC `m * n:num` THEN
  ASM_SIMP_TAC[RING_POW_MUL] THEN
  REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; MULT_EQ_0] THEN
  ASM_ARITH_TAC);;

(* The image in O_l of the m-th powers of the units of O_k: [A : A^q] = q^r  *)
(* with r the unit rank of k.                                                *)
let NUMBER_FIELD_UNIT_POWERS_IMAGE = prove
 (`!(k:A ring) (l:B ring) h m q A.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        ~(m = 0) /\ ~(q = 0) /\
        (!x. x IN ring_carrier l /\ (?n. 1 <= n /\ ring_pow l x n = ring_1 l)
             ==> ring_pow l x m = ring_1 l) /\
        A = {group_pow (unit_group(ring_of_integers l)) (h u) m | u |
             u IN group_carrier(unit_group(ring_of_integers k))}
        ==> A subgroup_of unit_group(ring_of_integers l) /\
            FINITE {right_coset (unit_group(ring_of_integers l))
                     {group_pow (unit_group(ring_of_integers l)) x q | x IN A}
                     y | y | y IN A} /\
            CARD {right_coset (unit_group(ring_of_integers l))
                   {group_pow (unit_group(ring_of_integers l)) x q | x IN A}
                   y | y | y IN A} =
            q EXP (CARD(infinite_places k) - 1)`,
  let cardeq = prove
   (`!(s:A->bool) (t:B->bool).
          s =_c t /\ (FINITE s \/ FINITE t)
          ==> FINITE s /\ FINITE t /\ CARD s = CARD t`,
    MESON_TAC[CARD_FINITE_CONG; CARD_EQ_CARD_IMP]) in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `A:B->bool`)) THEN
  SUBGOAL_THEN `ring_monomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k /\ (?n. 1 <= n /\ ring_pow k x n = ring_1 k)
        ==> ring_pow k (x:A) m = ring_1 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ring_monomorphism (k,l) (h:A->B)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_POW; RING_1] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `m:num`)) (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `UK = unit_group(ring_of_integers(k:A ring))` THEN
  ABBREV_TAC `UL = unit_group(ring_of_integers(l:B ring))` THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `q:num`;
                 `{group_pow UK u m | u | u IN group_carrier UK}:A->bool`]
    NUMBER_FIELD_UNIT_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `MK = {group_pow UK u m | u | u IN group_carrier UK}:A->bool` THEN
  SUBGOAL_THEN `group_homomorphism (UK,UL) (h:A->B)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["UK"; "UL"] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (UK:A group) /\ abelian_group (UL:B group)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["UK"; "UL"] THEN REWRITE_TAC[ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X:A->bool. X SUBSET group_carrier UK
                ==> IMAGE (h:A->B) {group_pow UK x q | x IN X} =
                    {group_pow UL x q | x IN IMAGE h X}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
    MATCH_MP_TAC IMAGE_EQ THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`UK:A group`; `UL:B group`; `h:A->B`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) MK = A` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["MK"; "A"] THEN
    REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
    MATCH_MP_TAC IMAGE_EQ THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`UK:A group`; `UL:B group`; `h:A->B`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(MK:A->bool) SUBSET group_carrier UK` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(MK:A->bool) INTER group_kernel (UK,UL:B group) (h:A->B) = {group_id UK}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    SUBGOAL_THEN
     `group_id UK = ring_1 (k:A ring) /\ group_id UL = ring_1 (l:B ring)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["UK"; "UL"] THEN
      REWRITE_TAC[UNIT_GROUP; RING_OF_INTEGERS];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
       [UNDISCH_TAC `(x:A) IN group_carrier UK` THEN EXPAND_TAC "UK" THEN
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
        MESON_TAC[RING_UNIT_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
        ALL_TAC] THEN
      UNDISCH_TAC `ring_monomorphism (k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[RING_1];
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `ring_1 (k:A ring) IN MK /\ ring_1 k IN group_carrier UK`
      STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          concl th = `group_id UK = ring_1 (k:A ring)`)) THEN
        ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_ID];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`UK:A group`; `UL:B group`; `h:A->B`;
                 `{group_pow UK x q | x IN MK}:A->bool`; `MK:A->bool`]
    GROUP_INDEX_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SIMPLE_IMAGE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `UK:A group` THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_POW]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_SETMUL_RID; SUBGROUP_OF_IMP_SUBSET] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [EXPAND_TAC "A" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `UK:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul UK {group_pow UK x q | x IN MK} {group_id UK} =
    {group_pow UK x q | x IN MK}:A->bool`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC GROUP_SETMUL_RID THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[GROUP_POW; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{right_coset UL {group_pow UL x q | x IN A} y | y | y IN A}:
      (B->bool)->bool`;
    `{right_coset UK {group_pow UK x q | x IN MK} y | y | y IN MK}:
      (A->bool)->bool`] cardeq) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert's Theorem 92 for the units.                                       *)
(* ------------------------------------------------------------------------- *)

(* The norm of a unit as a product in the unit group over the iterates of a  *)
(* generator.                                                                *)
let GALOIS_GROUP_UNIT_NORM_ITER = prove
 (`!(h:A->B) k l p s x.
        group_carrier(galois_group (k,l) h) =
        IMAGE (\j. ITER j s) {j | j < p} /\
        (!i j. i < p /\ j < p /\ ITER i s = ITER j s ==> i = j) /\
        ring_unit (ring_of_integers l) x
        ==> group_sum (unit_group(ring_of_integers l)) {j | j < p}
                      (\j. ITER j s x) =
            ring_product l (group_carrier(galois_group (k,l) h)) (\f. f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. j < p ==> ring_unit (ring_of_integers l) (ITER j s x:B)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_RING_OF_INTEGERS_UNIT THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[UNIT_GROUP_SUM; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_RING_OF_INTEGERS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; RING_UNIT_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF]);;

(* Hilbert's Theorem 92 for odd prime degree: in a cyclic extension of odd   *)
(* prime degree p with Galois group generated by s, some unit of O_l of norm *)
(* 1 is not of the form x / s x with x a unit.                               *)
let NUMBER_FIELD_HILBERT_92_PRIME = prove
 (`!(k:A ring) (l:B ring) h p s.
        number_field k /\ number_field l /\ galois_extension (k,l) h /\
        prime p /\ ODD p /\ extension_degree (k,l) h = p /\
        s IN group_carrier (galois_group (k,l) h) /\ ~(s = I)
        ==> ?eta. ring_unit (ring_of_integers l) eta /\
                  ring_product l (group_carrier (galois_group (k,l) h))
                               (\f. f eta) = ring_1 l /\
                  !x. ring_unit (ring_of_integers l) x
                      ==> ~(eta = ring_div l x (s x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:num`; `s:B->B`]
    GALOIS_GROUP_PRIME_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `E = unit_group(ring_of_integers(l:B ring))` THEN
  SUBGOAL_THEN
   `abelian_group (E:B group) /\ group_homomorphism (E,E) (s:B->B) /\
    group_id E = ring_1 l /\
    (!x:B. ring_unit (ring_of_integers l) x <=> x IN group_carrier E)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    REWRITE_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP; RING_OF_INTEGERS;
                IN_ELIM_THM] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* The exponent m killing the roots of unity *)
  MP_TAC(ISPEC `l:B ring` NUMBER_FIELD_ROOTS_OF_UNITY_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l /\ (?n. 1 <= n /\ ring_pow l x n = ring_1 l)
        ==> ring_pow l (x:B) m = ring_1 l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `z:B`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 0) /\ ~(p = 0) /\ 1 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* The torsion-free subgroup M and the subgroup A from k *)
  MP_TAC(ISPECL [`l:B ring`; `m:num`; `p:num`;
                 `{group_pow E u m | u | u IN group_carrier E}:B->bool`]
    NUMBER_FIELD_UNIT_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `m:num`; `p:num`;
                 `{group_pow E ((h:A->B) u) m | u |
                   u IN group_carrier(unit_group(ring_of_integers k))}`]
    NUMBER_FIELD_UNIT_POWERS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `M = {group_pow E u m | u | u IN group_carrier E}:B->bool` THEN
  ABBREV_TAC
   `A = {group_pow E ((h:A->B) u) m | u |
         u IN group_carrier(unit_group(ring_of_integers k))}` THEN
  SUBGOAL_THEN
   `(!x:B. x IN group_carrier E ==> s x IN group_carrier E) /\
    (!x:B n. x IN group_carrier E ==> s(group_pow E x n) = group_pow E (s x) n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `group_homomorphism (E,E) (s:B->B)` THEN
      SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      MP_TAC(ISPECL [`E:B group`; `E:B group`; `s:B->B`]
        GROUP_HOMOMORPHISM_POW) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A. u IN group_carrier(unit_group(ring_of_integers k))
          ==> (h:A->B) u IN group_carrier E /\ u IN ring_carrier k`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:A` THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `ring_unit (ring_of_integers l) ((h:A->B) u)` MP_TAC
      THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `ring_of_integers k:A ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
      ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET]];
    ALL_TAC] THEN
  (* Hypotheses of GROUP_CYCLIC_HERBRAND_NORM_ONE *)
  SUBGOAL_THEN `IMAGE (s:B->B) M SUBSET M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC `u:B` THEN DISCH_TAC THEN EXISTS_TAC `(s:B->B) u` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A:B->bool) SUBSET {x | x IN M /\ s x = x}` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "M"] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:A` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `(h:A->B)`)) (concl th) &&
      is_imp(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [EXISTS_TAC `(h:A->B) u` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC GALOIS_GROUP_FIXES THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group(ring_of_integers k),E) (h:A->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {right_coset E A x | x | x IN {x | x IN M /\ (s:B->B) x = x}}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`unit_group(ring_of_integers(k:A ring))`; `m:num`]
      FINITELY_GENERATED_ABELIAN_GROUP_MOD_POW) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_UNIT_GROUP;
                   NUMBER_FIELD_UNIT_GROUP_FINITELY_GENERATED];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `S:A->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\a. right_coset E A ((h:A->B) a)) S` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier E` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      NUMBER_FIELD_GALOIS_FIXED_UNIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `f:B->B` THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` (SUBST1_TAC o CONJUNCT1)) THEN
      MATCH_MP_TAC ITER_FIXPOINT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:A` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `S:A->bool`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST_ALL_TAC)))) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN group_carrier(unit_group(ring_of_integers k))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(ring_of_integers(k:A ring))`; `E:B group`;
                   `h:A->B`] GROUP_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`unit_group(ring_of_integers(k:A ring))`; `E:B group`;
                   `h:A->B`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) a IN group_carrier E /\ h b IN group_carrier E`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; GROUP_POW] THEN
    SUBGOAL_THEN
     `group_div E (group_mul E ((h:A->B) a) (group_pow E (h b) m)) (h a) =
      group_pow E (h b) m`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`E:B group`;
                     `group_mul E ((h:A->B) a) (group_pow E (h b) m)`;
                     `(h:A->B) a`; `group_pow E ((h:A->B) b) m`]
        ABELIAN_GROUP_DIV_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; SIMP_TAC[]];
      ALL_TAC] THEN
    EXPAND_TAC "A" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The rank condition rank M + 1 = p (rank A + 1) *)
  SUBGOAL_THEN
   `CARD {right_coset (E:B group) {group_pow E x p | x IN M} y | y |
          y IN M} =
    CARD {right_coset E {group_pow E x p | x IN A} y | y | y IN A} EXP p *
    p EXP (p - 1)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      CARD_INFINITE_PLACES_GALOIS_ODD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~(CARD(infinite_places(k:A ring)) = 0)` MP_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; FINITE_INFINITE_PLACES] THEN
      REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
      ALL_TAC] THEN
    SPEC_TAC(`CARD(infinite_places(k:A ring))`,`i:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[NOT_SUC] THEN
    REWRITE_TAC[EXP_EXP; GSYM EXP_ADD; SUC_SUB1] THEN AP_TERM_TAC THEN
    REWRITE_TAC[MULT_SUC] THEN MP_TAC(SPECL [`p:num`; `i:num`] MULT_SYM) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* Apply the abstract Herbrand index theorem *)
  MP_TAC(ISPECL [`E:B group`; `s:B->B`; `p:num`; `M:B->bool`; `A:B->bool`]
    GROUP_CYCLIC_HERBRAND_NORM_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `M:B->bool`)) (concl th) &&
        is_forall(concl th) && is_imp(snd(strip_forall(concl th))) &&
        can (find_term ((=) `1`)) (concl th))) THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `CARD {right_coset (E:B group) {group_pow E x p | x IN M} y | y |
              y IN M} =
        CARD {right_coset E {group_pow E x p | x IN A} y | y | y IN A}
        EXP p * p EXP (p - 1)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `eta:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:num`; `s:B->B`;
                   `eta:B`] GALOIS_GROUP_UNIT_NORM_ITER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `eta:B`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `x:B`; `(s:B->B) x`]
      UNIT_GROUP_RING_OF_INTEGERS_DIV) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Galois-stable ideals in unramified extensions.                            *)
(* ------------------------------------------------------------------------- *)

(* In a Galois extension unramified at all nonzero primes, a nonzero ideal   *)
(* of O_l stable under the Galois group is extended from O_k.                *)
let NUMBER_FIELD_GALOIS_STABLE_IDEAL_UNRAMIFIED = prove
 (`!(h:A->B) k l J.
        number_field k /\ number_field l /\ galois_extension (k,l) h /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> unramified (ring_of_integers k,ring_of_integers l) h P) /\
        ring_ideal (ring_of_integers l) J /\ ~(J = {ring_0 l}) /\
        (!f. f IN group_carrier (galois_group (k,l) h) ==> IMAGE f J = J)
        ==> ?j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                ideal_generated (ring_of_integers l) (IMAGE h j) = J`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_domain(ring_of_integers(k:A ring)) /\
    dedekind_domain(ring_of_integers(l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  (* A choice of prime above each nonzero prime *)
  SUBGOAL_THEN
   `?q. !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            ==> prime_ideal (ring_of_integers l) (q P) /\
                IMAGE (h:A->B) P SUBSET q P`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = \P:A->bool. ideal_valuation (ring_of_integers l) (q P) (J:B->bool)` THEN
  SUBGOAL_THEN
   `FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                ~((e:(A->bool)->num) P = 0)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\Q. {x | x IN ring_carrier(ring_of_integers k) /\
                      (h:A->B) x IN Q})
            {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
                 ~(ideal_valuation (ring_of_integers l) Q J = 0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `J:B->bool`]
        IDEAL_VALUATION_FINITE_SUPPORT) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    EXISTS_TAC `(q:(A->bool)->(B->bool)) P` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `q:(A->bool)->(B->bool)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `~((e:(A->bool)->num) P = 0)` THEN EXPAND_TAC "e" THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                     `(q:(A->bool)->(B->bool)) P`]
        RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `P:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The ideal of O_k with these valuations *)
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `e:(A->bool)->num`]
    IDEAL_OF_VALUATIONS) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC
   `j = ideal_of_valuations (ring_of_integers k) (e:(A->bool)->num)` THEN
  STRIP_TAC THEN EXISTS_TAC `j:A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(ideal_generated (ring_of_integers l) (IMAGE (h:A->B) j) = {ring_0 l})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `j:A->bool`]
      RING_OF_INTEGERS_IDEAL_EXTENSION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`;
                 `ideal_generated (ring_of_integers l) (IMAGE (h:A->B) j)`;
                 `J:B->bool`] DEDEKIND_IDEAL_EQ_VALUATION) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_OF_INTEGERS] THEN
  DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  (* Compare valuations at Q, using the prime P below Q *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                 `Q:B->bool`; `j:A->bool`]
    NUMBER_FIELD_IDEAL_VALUATION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `unramified:(A ring#B ring)->(A->B)->(A->bool)->bool`))
        (concl th))) THEN
  ASM_REWRITE_TAC[unramified] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[MULT_CLAUSES] THEN EXPAND_TAC "e" THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `q:(A->bool)->(B->bool)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((q:(A->bool)->(B->bool)) P = {ring_0 l})` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `P:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                 `(q:(A->bool)->(B->bool)) P`; `Q:B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`;
                 `(q:(A->bool)->(B->bool)) P`; `J:B->bool`]
    NUMBER_FIELD_IDEAL_VALUATION_CONJUGATE) THEN
  ASM_SIMP_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hilbert's Theorem 94 for odd prime degree.                                *)
(* ------------------------------------------------------------------------- *)

(* If l/k is Galois of odd prime degree p and unramified at every nonzero    *)
(* prime of O_k, then p divides the class number of k.                       *)
let NUMBER_FIELD_UNRAMIFIED_PRIME_DEGREE_CLASS_NUMBER = prove
 (`!(k:A ring) (l:B ring) h p.
        number_field k /\ number_field l /\ galois_extension (k,l) h /\
        prime p /\ ~(p = 2) /\ extension_degree (k,l) h = p /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> unramified (ring_of_integers k,ring_of_integers l) h P)
        ==> p divides class_number (ring_of_integers k)`,
  let lemma1 = prove
   (`!f c y z:A.
        field f /\ c IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\ ~(c = ring_0 f) /\ ~(z = ring_0 f)
        ==> ring_div f (ring_mul f c y) (ring_mul f c z) = ring_div f y z`,
    FIELD_TAC)
  and lemma2 = prove
   (`!f z w:A.
        field f /\ z IN ring_carrier f /\ w IN ring_carrier f /\
        ~(z = ring_0 f) /\ ~(w = ring_0 f)
        ==> w = ring_mul f z (ring_inv f (ring_div f z w))`,
    FIELD_TAC) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW]; ALL_TAC] THEN
  SUBGOAL_THEN `ODD p` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:num`]
    GALOIS_GROUP_PRIME_DEGREE_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group (k,l) (h:A->B))
        ==> ?n. f = ITER n (s:B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:num`; `s:B->B`]
      GALOIS_GROUP_PRIME_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated (galois_group (k,l) h) {s:B->B} =
    galois_group (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLIC_PRIME_ORDER_GROUP THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)];
    ALL_TAC] THEN
  (* Facts about the generator s and the units of O_l *)
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier l /\ y IN ring_carrier l
           ==> (s:B->B) (ring_mul l x y) = ring_mul l (s x) (s y)) /\
    (!x. x IN ring_carrier l ==> s x IN ring_carrier l) /\
    (!x. x IN ring_carrier l ==> (s x = ring_0 l <=> x = ring_0 l)) /\
    (!n. s(ring_of_int l n) = ring_of_int l n) /\
    (!x. x IN ring_carrier k ==> s((h:A->B) x) = h x) /\
    (!x. x IN ring_carrier(ring_of_integers l)
         ==> s x IN ring_carrier(ring_of_integers l)) /\
    (!u. ring_unit (ring_of_integers l) u
         ==> ring_unit (ring_of_integers l) (s u) /\
             u IN ring_carrier l /\ ~(u = ring_0 l))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_monomorphism (l,l) (s:B->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
      REWRITE_TAC[GSYM ring_automorphism] THEN
      ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_MUL THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC GALOIS_GROUP_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INT THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`] THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->B`]
        GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `u:B` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_RING_OF_INTEGERS_UNIT THEN
        MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_SUBSET) THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN SET_TAC[];
        DISCH_THEN SUBST_ALL_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          concl th = `ring_unit (ring_of_integers l) (ring_0 l:B)`)) THEN
        PURE_ONCE_REWRITE_TAC[GSYM(CONJUNCT1 RING_OF_INTEGERS)] THEN
        REWRITE_TAC[RING_UNIT_0] THEN
        MATCH_MP_TAC INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_RING_OF_INTEGERS]]];
    ALL_TAC] THEN
  (* Hilbert 92 gives eta, Hilbert 90 writes it as y / s y *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`; `s:B->B`]
    NUMBER_FIELD_HILBERT_92_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->B`; `eta:B`]
    HILBERT_90_CYCLIC) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  (* Scale y into O_l *)
  MP_TAC(ISPECL [`l:B ring`; `y:B`] NUMBER_FIELD_INTEGRAL_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_of_int l d IN ring_carrier l /\
    ~(ring_of_int l d = ring_0 (l:B ring))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INT; RING_OF_INT_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field] o
      check (fun th -> concl th = `number_field (l:B ring)`)) THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INTEGER_RULE `!x:int. &0 divides x <=> x = &0`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_of_int l d) (y:B) IN ring_carrier l /\
    ~(ring_mul l (ring_of_int l d) (y:B) = ring_0 l) /\
    eta = ring_div l (ring_mul l (ring_of_int l d) y)
                     ((s:B->B) (ring_mul l (ring_of_int l d) y))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; lemma1]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `eta = ring_div l y ((s:B->B) y)`)) THEN
  ABBREV_TAC `z = ring_mul l (ring_of_int l d) (y:B)` THEN
  (* The ideal z O_l is Galois-stable *)
  SUBGOAL_THEN
   `IMAGE (s:B->B) (ideal_generated (ring_of_integers l) {z}) =
    ideal_generated (ring_of_integers l) {z}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->B`; `{z:B}`]
      GALOIS_GROUP_IMAGE_IDEAL_GENERATED) THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IMAGE_CLAUSES] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `(s:B->B) z`; `z:B`]
      IDEALS_GENERATED_SING_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_ASSOCIATES; INTEGRAL_DOMAIN_RING_OF_INTEGERS;
                 RING_OF_INTEGERS] THEN
    EXISTS_TAC `ring_inv l (eta:B)` THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_INV o check (fun th ->
        concl th = `ring_unit (ring_of_integers l) (eta:B)`)) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_UNIT_INV];
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        concl th = `eta = ring_div l z ((s:B->B) z)`)) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC lemma2 THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group (k,l) (h:A->B))
        ==> IMAGE f (ideal_generated (ring_of_integers l) {z:B}) =
            ideal_generated (ring_of_integers l) {z}`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ITER:num->(B->B)->B->B`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[ITER_POINTLESS; IMAGE_I; IMAGE_o];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ideal_generated (ring_of_integers l) {z:B} = {ring_0 l})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `z:B`]
      IDEAL_GENERATED_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  (* So it is extended from an ideal j of O_k *)
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `ideal_generated (ring_of_integers l) {z:B}`]
    NUMBER_FIELD_GALOIS_STABLE_IDEAL_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool` STRIP_ASSUME_TAC) THEN
  (* If p does not divide the class number, j is principal *)
  MATCH_MP_TAC(TAUT `(~q ==> F) ==> q`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `coprime(p,class_number (ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_COPRIME_EQ_NONDIVISIBLE]; ALL_TAC] THEN
  SUBGOAL_THEN `principal_ideal (ring_of_integers k) (j:A->bool)` MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `j:A->bool`]
      NUMBER_FIELD_IDEAL_EXTENSION_PRINCIPAL_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[principal_ideal] THEN EXISTS_TAC `z:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST_ALL_TAC o SYM))) THEN
  (* Then z = h(b) u for a unit u, and eta = u / s u *)
  SUBGOAL_THEN
   `ring_homomorphism (ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:A) IN ring_carrier k /\
    (h:A->B) b IN ring_carrier(ring_of_integers l) /\
    h b IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `b:A`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_SUBSET) THEN
    UNDISCH_TAC `(b:A) IN ring_carrier(ring_of_integers k)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term ((=) `ideal_generated (ring_of_integers k) {b:A}`))
        (concl th))) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_IMAGE_IDEAL_GENERATED; SING_SUBSET;
               IMAGE_CLAUSES] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `z:B`; `(h:A->B) b`]
    IDEALS_GENERATED_SING_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_ASSOCIATES; INTEGRAL_DOMAIN_RING_OF_INTEGERS;
               RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(u:B) IN ring_carrier l /\ (s:B->B) u IN ring_carrier l /\
    ~(s u = ring_0 l) /\ ~((h:A->B) b = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN DISCH_TAC THEN UNDISCH_TAC `~(z:B = ring_0 l)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_mul l ((h:A->B) b) u = z`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:B` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_div:B ring->B->B->B`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `ring_mul l ((h:A->B) b) u = z`)) THEN
  ASM_SIMP_TAC[lemma1]);;
