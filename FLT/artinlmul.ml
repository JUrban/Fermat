(* ========================================================================= *)
(* Euler products of abelian Artin L-series: the inertia average of an       *)
(* induced character at a Frobenius power as a sum over the primes of the    *)
(* fixed field, and, for a character psi of the Galois group of an extension *)
(* l/k of number fields, the absolute convergence, the nonvanishing and the  *)
(* Euler products of L(psi,s) for Re s > 1, over the primes of k and grouped *)
(* over the rational primes.                                                 *)
(*                                                                           *)
(* The b3a_* helpers are local copies of local lets of                       *)
(* FLT/inducedinertia.ml.                                                    *)
(*                                                                           *)
(* No new definitions; no overloads, no infix or priority changes.           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "FLT/inducedinertia.ml";;
needs "FLT/localfield_units.ml";;
needs "FLT/artinabelian.ml";;
type_invention_error := true;;

let NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY = prove
 (`!(h:A->B) k l p Q.
        number_field l /\ galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> frobenius_element (k,l) h (ring_of_integers l) Q
              IN group_carrier(galois_group(k,l) h) /\
            IMAGE (frobenius_element (k,l) h (ring_of_integers l) Q) Q = Q /\
            !x. x IN ring_carrier(ring_of_integers l)
                ==> ring_sub l
                      (frobenius_element (k,l) h (ring_of_integers l) Q x)
                      (ring_pow l x (ideal_norm (ring_of_integers k) p))
                    IN Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field k /\ ring_homomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    IDEAL_NORM_RESIDUE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN REWRITE_TAC[frobenius_element] THEN
  CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[]);;

let COMPLEX_CHARACTER_HOM_CLAUSES = prove
 (`!(G:A group) (chi:A->complex).
     group_homomorphism(G,unit_group complex_ring) chi
     ==> (!x y. x IN group_carrier G /\ y IN group_carrier G
                ==> chi(group_mul G x y) = chi x * chi y) /\
         (!x. x IN group_carrier G
              ==> chi(group_inv G x) * chi x = Cx(&1)) /\
         (!x n. x IN group_carrier G
                ==> chi(group_pow G x n) = chi x pow n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> (chi:A->complex)(group_mul G x y) = chi x * chi y) /\
    chi(group_id G) = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(G:A group,unit_group complex_ring) (chi:A->complex)`
    THEN REWRITE_TAC[group_homomorphism; UNIT_GROUP; COMPLEX_RING_CLAUSES] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`group_inv G (x:A)`; `x:A`] th)) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV];
    GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; complex_pow] THEN
    ASM_SIMP_TAC[GROUP_POW]]);;

let NUMBER_FIELD_IDEAL_NORM_ABOVE_PRIME = prove
 (`!(K:B ring) (p:num) (v:B->bool).
        number_field K /\ prime p /\
        prime_ideal (ring_of_integers K) v /\ ring_of_num K p IN v
        ==> ~(v = {ring_0 K}) /\
            FINITE(ring_carrier(quotient_ring (ring_of_integers K) v)) /\
            ideal_norm (ring_of_integers K) v =
            p EXP residue_degree (integer_ring,ring_of_integers K)
                    (ring_of_int K) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  SUBGOAL_THEN `~(v = {ring_0 (K:B ring)})` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_of_num (K:B ring) p IN v` THEN
    ASM_REWRITE_TAC[IN_SING; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers K) (v:B->bool)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_MESON_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers (K:B ring)`; `v:B->bool`]
    IDEAL_NORM_RESIDUE_DEGREE_Q) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (K:B ring)`; `v:B->bool`; `p:num`]
    RING_CHAR_QUOTIENT_RING_DIVIDES) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `quotient_ring (ring_of_integers K) (v:B->bool)`
    INTEGRAL_DOMAIN_CHAR) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING; PRIME_IMP_RING_IDEAL] THEN
  STRIP_TAC THENL
   [UNDISCH_TAC
     `ring_char(quotient_ring (ring_of_integers K) (v:B->bool)) divides p` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME]]);;

(* ------------------------------------------------------------------------- *)
(* The inertia average of the induced character of chi (on a subgroup H of   *)
(* Gal(F/Q)) at the j-th power of a Frobenius at P over p equals the sum,    *)
(* over the primes v of the fixed field of H above p whose residue degree    *)
(* f(v) divides j, of f(v) times the local value of chi at v to the power j  *)
(* / f(v).                                                                   *)
(* ------------------------------------------------------------------------- *)

let INV_CARD_INERTIA_MUL_SUM_INDUCED_FROB_POW_MUL_EQ_FINSUM =
  let b3a_char_sum_subgroup, b3a_swap_conj_sum, b3a_conj_inertia_inter,
    b3a_sum_over_galois_orbit, b3a_galois_orbit_primes_above,
      b3a_inertia_conj_invariant, b3a_orbit_primes_over_p,
        b3a_galois_group_fixed_subring, b3a_prime_below_exists,
          b3a_subring_eq_subfield_generated, b3a_lhs_orbit_sum,
            b3a_fiber_eq_orbit, b3a_orbit_sum_const_fun,
              b3a_primes_over_p_partition, b3a_card_decomposition_residue,
                b3a_residue_degree_prime_subfield, b3a_conj_primes_cards,
                  b3a_fiber_sum_value, b3a_fiber_arith, b3a_fiber_arith_cards,
                    b3a_fiber_term =
   (
    let b3a_char_sum_subgroup = prove
     (`!(G:A group) (chi:A->complex) S.
         group_homomorphism(G,unit_group complex_ring) chi /\
         S subgroup_of G /\ FINITE S
         ==> vsum S chi =
             if !s. s IN S ==> chi s = Cx(&1) then Cx(&(CARD S)) else Cx(&0)`,
      REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
       [TRANS_TAC EQ_TRANS `vsum S (\s:A. Cx(&1))` THEN CONJ_TAC THENL
         [MATCH_MP_TAC VSUM_EQ THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL; COMPLEX_MUL_RID]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
      REWRITE_TAC[NOT_IMP; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `a:A` THEN
      STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
      SUBGOAL_THEN `IMAGE (group_mul G (a:A)) S = S` ASSUME_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN EQ_TAC THENL
         [ASM_MESON_TAC[]; DISCH_TAC] THEN
        EXISTS_TAC `group_mul G (group_inv G a) (y:A)` THEN
        ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_INV;
                      SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN `vsum S (chi:A->complex) = chi a * vsum S chi` MP_TAC THENL
       [ALL_TAC;
        DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_RING
          `x = c * x ==> (c - Cx(&1)) * x = Cx(&0)`)) THEN
        ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0]] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `vsum (IMAGE (group_mul G a) S) (chi:A->complex)` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[GROUP_MUL_LCANCEL; SUBSET]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      UNDISCH_TAC
       `group_homomorphism(G:A group,unit_group complex_ring) (chi:A->complex)`
           THEN
      REWRITE_TAC[group_homomorphism; UNIT_GROUP; COMPLEX_RING_CLAUSES] THEN
      ASM_SMT_TAC[SUBSET]) in
    let b3a_swap_conj_sum = prove
     (`!(G:A group) H ts (chi:A->complex).
         FINITE(group_carrier G) /\ ts SUBSET group_carrier G
         ==> vsum ts (\t. vsum (group_carrier G)
                  (\x. if group_mul G (group_inv G x) (group_mul G t x) IN H
                       then chi(group_mul G (group_inv G x) (group_mul G t x))
                       else Cx(&0))) =
             vsum (group_carrier G)
               (\x. vsum (IMAGE (\t. group_mul G (group_inv G x) (group_mul G t
                   x)) ts
                          INTER H) chi)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `FINITE(ts:A->bool)` ASSUME_TAC THENL
       [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `IMAGE (\t. group_mul G (group_inv G x) (group_mul G t x)) ts INTER H =
        {s | s IN IMAGE (\t. group_mul G (group_inv G x) (group_mul G t x)) ts
          /\
             (s:A) IN H}`
      SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[VSUM_RESTRICT_SET; GSYM COMPLEX_VEC_0] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
        ASM_SMT_TAC[GROUP_MUL_LCANCEL; GROUP_MUL_RCANCEL; GROUP_MUL;
          GROUP_INV;
                      SUBSET];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]) in
    let b3a_conj_inertia_inter = prove
     (`!(l:B ring) H P x.
         number_field l /\
         H subgroup_of galois_group(subfield_generated l {},l) I /\
         prime_ideal (ring_of_integers l) P /\
         x IN group_carrier(galois_group(subfield_generated l {},l) I)
         ==> IMAGE (\t. group_mul
                         (galois_group(subfield_generated l {},l) I)
                         (group_inv
                           (galois_group(subfield_generated l {},l) I)
                             x)
                         (group_mul
                           (galois_group(subfield_generated l {},l) I)
                           t x))
               (group_carrier(inertia_group(subfield_generated l {},l) I
                                (ring_of_integers l) P)) INTER H =
             group_carrier(inertia_group(subring_generated l (fixed_field l
               H),l)
                             I (ring_of_integers l) (IMAGE (inverse x) P))`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                     `l:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD)
                       THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!b Q. inertia_group(subring_generated l (fixed_field l H),l) (I:B->B) b
           Q =
              inertia_group(subfield_generated l (fixed_field l H),l) I b Q`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[inertia_group; galois_group] THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF;
                     CARRIER_SUBFIELD_GENERATED_SUBFIELD];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `inverse x IN
        group_carrier(galois_group(subfield_generated l {},l) (I:B->B))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_ideal (ring_of_integers l) (IMAGE (inverse (x:B->B))
          P:B->bool)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_IDEAL;
         PRIME_IMP_RING_IDEAL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                     `l:B ring`; `ring_of_integers l:B ring`;
                     `fixed_field l (H:(B->B)->bool)`;
                     `IMAGE (inverse (x:B->B)) P:B->bool`]
                         INERTIA_GROUP_INTERMEDIATE) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS]
          THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                     `l:B ring`; `ring_of_integers l:B ring`; `inverse x:B->B`;
                     `P:B->bool`] INERTIA_GROUP_CONJUGATE) THEN
      REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `inverse(inverse x) = (x:B->B)` SUBST1_TAC THENL
       [UNDISCH_TAC
         `x IN group_carrier
                (galois_group(subfield_generated l {},l) (I:B->B))` THEN
        SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
        MESON_TAC[PERMUTES_INVERSE_INVERSE];
        REWRITE_TAC[o_ASSOC]]) in
    let b3a_sum_over_galois_orbit = prove
     (`!(h:A->B) k l P (ph:(B->bool)->complex).
         FINITE(group_carrier(galois_group(k,l) h))
         ==> vsum (group_carrier(galois_group(k,l) h))
                  (\x. ph(IMAGE (inverse x) P)) =
             Cx(&(CARD {f | f IN group_carrier(galois_group(k,l) h) /\
                            IMAGE f P = P})) *
             vsum (IMAGE (\f. IMAGE f P) (group_carrier(galois_group(k,l) h)))
                 ph`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(!x. x IN group_carrier(galois_group(k,l) (h:A->B))
             ==> inverse x IN group_carrier(galois_group(k,l) h)) /\
        (!x y. x IN group_carrier(galois_group(k,l) h) /\
               y IN group_carrier(galois_group(k,l) h)
               ==> x o y IN group_carrier(galois_group(k,l) h)) /\
        (!x. x IN group_carrier(galois_group(k,l) h)
             ==> x permutes ring_carrier l)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GALOIS_GROUP_INVERSE] THEN CONJ_TAC THENL
         [MESON_TAC[GROUP_MUL; CONJUNCT2 GALOIS_GROUP];
          SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM]];
        ALL_TAC] THEN
      ABBREV_TAC `Gc = group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
      SUBGOAL_THEN `!x:B->B. x IN Gc
         ==> inverse(inverse x) = x /\ x o inverse x = I /\ inverse x o x = I`
      ASSUME_TAC THENL
       [ASM_MESON_TAC[PERMUTES_INVERSE_INVERSE; PERMUTES_INVERSES_o]; ALL_TAC]
           THEN
      MP_TAC(ISPECL [`\x:B->B. IMAGE (inverse x) (P:B->bool)`;
                     `\x:B->B. (ph:(B->bool)->complex) (IMAGE (inverse x) P)`;
                     `Gc:(B->B)->bool`] VSUM_IMAGE_GEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `IMAGE (\x:B->B. IMAGE (inverse x) (P:B->bool)) Gc =
                    IMAGE (\f. IMAGE f P) Gc` SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
        X_GEN_TAC `y:B->bool` THEN
        EQ_TAC THEN STRIP_TAC THENL
         [EXISTS_TAC `inverse(x:B->B)` THEN ASM_SIMP_TAC[];
          EXISTS_TAC `inverse(x:B->B)` THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_IMAGE] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `f0:B->B` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `vsum {x | x IN Gc /\ IMAGE (inverse x) (P:B->bool) = IMAGE f0 P}
             (\x:B->B. (ph:(B->bool)->complex) (IMAGE f0 P))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_CONST; FINITE_RESTRICT; COMPLEX_CMUL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `{x | x IN Gc /\ IMAGE (inverse x) (P:B->bool) = IMAGE f0 P} =
        IMAGE (\d. inverse(f0 o d)) {f | f IN Gc /\ IMAGE f P = P}`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM]
         THEN
        X_GEN_TAC `x:B->B` THEN
        EQ_TAC THENL
         [STRIP_TAC THEN EXISTS_TAC `inverse(f0:B->B) o inverse(x:B->B)` THEN
          ASM_SIMP_TAC[o_ASSOC; I_O_ID] THEN
          REWRITE_TAC[IMAGE_o] THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[GSYM IMAGE_o] THEN ASM_SIMP_TAC[IMAGE_I];
          STRIP_TAC THEN ASM_SIMP_TAC[] THEN
          REWRITE_TAC[IMAGE_o] THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`d1:B->B`; `d2:B->B`] THEN STRIP_TAC THEN
      UNDISCH_TAC `inverse((f0:B->B) o (d1:B->B)) = inverse(f0 o (d2:B->B))`
        THEN
      DISCH_THEN(MP_TAC o AP_TERM `inverse:(B->B)->(B->B)`) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `(o) (inverse(f0:B->B)):(B->B)->(B->B)`) THEN
      ASM_SIMP_TAC[o_ASSOC; I_O_ID]) in
    let b3a_galois_orbit_primes_above = prove
     (`!(h:A->B) k l p P.
         number_field l /\ galois_extension(k,l) h /\
         prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
         prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
         ==> IMAGE (\f. IMAGE f P) (group_carrier(galois_group(k,l) h)) =
             {Q | prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q}`,
      REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `Q:B->bool` THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `f:B->B`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                       `ring_of_integers l:B ring`; `f:B->B`; `P:B->bool`]
          GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
        REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS]
          THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET] THEN
        STRIP_TAC THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXISTS_TAC `(h:A->B) a` THEN
        UNDISCH_TAC `f IN group_carrier(galois_group(k,l) (h:A->B))` THEN
        REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; PRIME_IMP_RING_IDEAL;
                        RING_IDEAL_IMP_SUBSET; SUBSET];
          ASM_SMT_TAC[SUBSET; FUN_IN_IMAGE]];
        STRIP_TAC THEN
        MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                       `P:B->bool`; `Q:B->bool`]
          NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]) in
    let b3a_inertia_conj_invariant = prove
     (`!(h:A->B) k l b (chi:(B->B)->complex) Q g.
         group_homomorphism(galois_group(k,l) h,unit_group complex_ring) chi /\
         FINITE(group_carrier(galois_group(k,l) h)) /\
         subring_generated l (ring_carrier b) = b /\
         (!f. f IN group_carrier(galois_group(k,l) h)
              ==> IMAGE f (ring_carrier b) SUBSET ring_carrier b) /\
         ring_ideal b Q /\ g IN group_carrier(galois_group(k,l) h)
         ==> CARD(group_carrier(inertia_group(k,l) h b (IMAGE g Q))) =
             CARD(group_carrier(inertia_group(k,l) h b Q)) /\
             ((!s. s IN group_carrier(inertia_group(k,l) h b (IMAGE g Q))
                   ==> chi s = Cx(&1)) <=>
              (!s. s IN group_carrier(inertia_group(k,l) h b Q)
                   ==> chi s = Cx(&1)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B ring`; `g:B->B`;
                     `Q:B->bool`] INERTIA_GROUP_CONJUGATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `(!x. x IN group_carrier(galois_group(k,l) (h:A->B))
             ==> inverse x IN group_carrier(galois_group(k,l) h)) /\
        (!x y. x IN group_carrier(galois_group(k,l) h) /\
               y IN group_carrier(galois_group(k,l) h)
               ==> x o y IN group_carrier(galois_group(k,l) h)) /\
        (!x. x IN group_carrier(galois_group(k,l) h)
             ==> x permutes ring_carrier l) /\
        group_carrier(inertia_group(k,l) h b Q) SUBSET
        group_carrier(galois_group(k,l) h)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GALOIS_GROUP_INVERSE; inertia_group;
                    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
        CONJ_TAC THENL
         [MESON_TAC[GROUP_MUL; CONJUNCT2 GALOIS_GROUP];
          SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM]];
        ALL_TAC] THEN
      SUBGOAL_THEN `(g:B->B) o inverse g = I /\ inverse g o g = I`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[PERMUTES_INVERSES_o]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_IMAGE_INJ THEN
        CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[FINITE_SUBSET]] THEN
        MAP_EVERY X_GEN_TAC [`s:B->B`; `t:B->B`] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM
          `\u:B->B. inverse(g:B->B) o u o g`) THEN
        BETA_TAC THEN REWRITE_TAC[o_ASSOC] THEN ASM_REWRITE_TAC[I_O_ID] THEN
        REWRITE_TAC[GSYM o_ASSOC] THEN ASM_REWRITE_TAC[I_O_ID];
        ALL_TAC] THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN BETA_TAC THEN
      SUBGOAL_THEN
       `!s. s IN group_carrier(galois_group(k,l) (h:A->B))
            ==> (chi:(B->B)->complex)(g o s o inverse g) = chi s`
      ASSUME_TAC THENL
       [X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
        UNDISCH_TAC
         `group_homomorphism(galois_group(k,l) (h:A->B),unit_group complex_ring)
            (chi:(B->B)->complex)` THEN
        REWRITE_TAC[group_homomorphism; UNIT_GROUP; COMPLEX_RING_CLAUSES;
                    CONJUNCT2 GALOIS_GROUP] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `(chi:(B->B)->complex) g * chi(inverse g) = Cx(&1)`
        MP_TAC THENL
         [TRANS_TAC EQ_TRANS `(chi:(B->B)->complex)((g:B->B) o inverse g)` THEN
          CONJ_TAC THENL
           [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
            ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MATCH_MP_TAC(MESON[]
       `(!s:B->B. p0 s ==> (a0 s <=> b0 s))
        ==> ((!s. p0 s ==> a0 s) <=> (!s. p0 s ==> b0 s))`) THEN
      X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `s IN group_carrier(galois_group(k,l) (h:A->B))`
       (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM SET_TAC[]) in
    let b3a_orbit_primes_over_p = prove
     (`!(l:B ring) p P.
         number_field l /\
         galois_extension(subfield_generated l {},l) I /\
         prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P
         ==> IMAGE (\f. IMAGE f P)
               (group_carrier(galois_group(subfield_generated l {},l)
                   I)) =
             {Q | prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q}`,
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      SUBGOAL_THEN
       `ring_of_int (ring_of_integers l) = ring_of_int (l:B ring) /\
        ring_of_num (ring_of_integers l) = ring_of_num l /\
        ring_0 (ring_of_integers l) = ring_0 l`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[ring_of_integers; RING_OF_INT_SUBRING_GENERATED;
                    RING_OF_NUM_SUBRING_GENERATED; SUBRING_GENERATED];
        ALL_TAC] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `Q:B->bool` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `f:B->B`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                       `l:B ring`; `ring_of_integers l:B ring`; `f:B->B`;
                       `P:B->bool`] GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
        REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS]
          THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET] THEN
        STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `ring_of_num l p:B` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `f IN group_carrier
                (galois_group(subfield_generated l {},l) (I:B->B))` THEN
        REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
        MESON_TAC[RING_HOMOMORPHISM_RING_OF_NUM; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
        STRIP_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`; `p:num`]
        RING_OF_INT_IN_PRIME_IDEAL) THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`; `p:num`]
        RING_OF_INT_IN_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN
       `!x. x IN ring_carrier(subfield_generated l {}) /\
            x IN ring_carrier(ring_of_integers l)
            ==> ?n. x = ring_of_int (l:B ring) n`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `{}:B->bool`]
          RING_OF_INTEGERS_SUBFIELD_GENERATED) THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER;
                     NUMBER_FIELD_IMP_FIELD] THEN
        REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(Q = {ring_0(ring_of_integers l):B})` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `ring_of_num l p IN {ring_0 l:B}` THEN
        ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_NUM_EQ_0] THEN
        ASM_MESON_TAC[PRIME_IMP_NZ; DIVIDES_ZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                     `l:B ring`; `ring_of_integers l:B ring`; `P:B->bool`;
                     `Q:B->bool`] GALOIS_GROUP_TRANSITIVE_PRIME_IDEALS) THEN
      REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
      ASM_SIMP_TAC[DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL;
        DEDEKIND_RING_OF_INTEGERS;
                   I_THM] THEN
      ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN ASM_CASES_TAC
       `x IN ring_carrier(subfield_generated (l:B ring) {})` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(Q:B->bool) SUBSET ring_carrier(ring_of_integers l) /\
                    (P:B->bool) SUBSET ring_carrier(ring_of_integers l)`
      MP_TAC THENL [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET];
                    REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[]]) in
    let b3a_galois_group_fixed_subring = prove
     (`!(l:B ring) (H:(B->B)->bool).
         number_field l /\
         H subgroup_of galois_group(subfield_generated l {},l) I
         ==> galois_group(subring_generated l (fixed_field l H),l) I =
             subgroup_generated
               (galois_group(subfield_generated l {},l) I) H`,
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                     `l:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD)
                       THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `galois_group(subring_generated l (fixed_field l H),l) (I:B->B) =
        galois_group(subfield_generated l (fixed_field l H),l) I`
      SUBST1_TAC THENL
       [REWRITE_TAC[galois_group] THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF;
                     CARRIER_SUBFIELD_GENERATED_SUBFIELD];
        ALL_TAC] THEN
      REWRITE_TAC[GROUPS_EQ] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBGROUP_GENERATED; GALOIS_GROUP]) in
    let b3a_prime_below_exists = prove
     (`!(l:B ring) (e:B->bool) (v:B->bool).
         e subfield_of l /\
         prime_ideal (ring_of_integers (subring_generated l e)) v
         ==> ?Q. prime_ideal (ring_of_integers l) Q /\
                 {x | x IN ring_carrier(ring_of_integers(subring_generated l e))
                     /\
                      x IN Q} = v`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(subring_generated l e,l) (I:B->B)`
      ASSUME_TAC THENL
       [REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_homomorphism(ring_of_integers(subring_generated l e),l) (I:B->B)`
      ASSUME_TAC THENL
       [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o LAND_CONV) [ring_of_integers]
           THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers(subring_generated l e):B ring`;
                     `ring_of_integers l:B ring`; `I:B->B`; `v:B->bool`]
             INTEGRAL_EXTENSION_LYING_OVER) THEN
      REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS] THEN CONJ_TAC THENL
       [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers(subring_generated l e):B ring`;
                       `l:B ring`; `I:B->B`;
                       `ring_carrier(ring_of_integers l):B->bool`; `y:B`]
               INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
        REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS_INTEGRAL_ELEMENT] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        ASM_SMT_TAC[ring_homomorphism; RING_HOMOMORPHISM_RING_OF_INTEGERS];
        X_GEN_TAC `x:B` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
        SUBGOAL_THEN
         `ring_0(ring_of_integers l) =
          ring_0(ring_of_integers(subring_generated l e)):B`
        SUBST1_TAC THENL
         [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED];
          ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; ring_ideal]]]) in
    let b3a_subring_eq_subfield_generated = prove
     (`!(l:B ring) (e:B->bool).
         e subfield_of l ==> subring_generated l e = subfield_generated l e`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[RINGS_EQ] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF;
                   CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      REWRITE_TAC[SUBRING_GENERATED; SUBFIELD_GENERATED]) in
    let b3a_lhs_orbit_sum = prove
     (`!(l:B ring) (H:(B->B)->bool) (chi:(B->B)->complex) (p:num) (P:B->bool).
         number_field l /\
         galois_extension(subfield_generated l {},l) I /\
         H subgroup_of galois_group(subfield_generated l {},l) I /\
         group_homomorphism
           (subgroup_generated (galois_group(subfield_generated l {},l) I)
              H,unit_group complex_ring) chi /\
         prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P
         ==> vsum (group_carrier
                   (inertia_group(subfield_generated l {},l) I
                      (ring_of_integers l) P))
              (\tu. inv(Cx(&(CARD H))) *
                     vsum (group_carrier
                            (galois_group(subfield_generated l {},l) I))
                       (\x. if group_mul
                                (galois_group(subfield_generated l {},l)
                                    I)
                                (group_inv
                                  (galois_group(subfield_generated l {},l) I)
                                  x)
                                (group_mul
                                  (galois_group(subfield_generated l {},l) I)
                                  tu x) IN H
                            then chi(group_mul
                                (galois_group(subfield_generated l {},l)
                                    I)
                                (group_inv
                                  (galois_group(subfield_generated l {},l) I)
                                  x)
                                (group_mul
                                  (galois_group(subfield_generated l {},l) I)
                                  tu x))
                            else Cx(&0))) =
             inv(Cx(&(CARD H))) *
             (Cx(&(CARD {f | f IN group_carrier
                              (galois_group(subfield_generated l {},l)
                                  I) /\
                             IMAGE f P = P})) *
              vsum {Q | prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN
                  Q}
                (\Q. if !s. s IN group_carrier
                              (inertia_group(subring_generated l (fixed_field l
                                  H),l)
                                 I (ring_of_integers l) Q)
                            ==> chi s = Cx(&1)
                     then Cx(&(CARD(group_carrier
                              (inertia_group(subring_generated l (fixed_field l
                                  H),l)
                                 I (ring_of_integers l) Q))))
                     else Cx(&0)))`,
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      SUBGOAL_THEN
       `FINITE(group_carrier
          (galois_group(subfield_generated l {},l) (I:B->B)))`
      ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_carrier(inertia_group(subfield_generated l {},l) (I:B->B)
                        (ring_of_integers l) P) SUBSET
        group_carrier(galois_group(subfield_generated l {},l) I)`
      ASSUME_TAC THENL
       [REWRITE_TAC[inertia_group] THEN
        SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; subgroup_of];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `FINITE(group_carrier(inertia_group(subfield_generated l {},l)
                 (I:B->B) (ring_of_integers l) P))`
      ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[b3a_swap_conj_sum] THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                     `l:B ring`; `P:B->bool`;
       `\Q. if !s. s IN group_carrier
                     (inertia_group(subring_generated l (fixed_field l H),l)
                        (I:B->B) (ring_of_integers l) Q)
                   ==> (chi:(B->B)->complex) s = Cx(&1)
            then Cx(&(CARD(group_carrier
                     (inertia_group(subring_generated l (fixed_field l H),l)
                        I (ring_of_integers l) Q))))
            else Cx(&0)`] b3a_sum_over_galois_orbit) THEN
      ASM_SIMP_TAC[b3a_orbit_primes_over_p] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[b3a_conj_inertia_inter] THEN
      MATCH_MP_TAC b3a_char_sum_subgroup THEN
      EXISTS_TAC `subgroup_generated
         (galois_group(subfield_generated l {},l) (I:B->B)) H` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GSYM b3a_galois_group_fixed_subring] THEN
      REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(galois_group(subring_generated l (fixed_field l
          H),l)
                    (I:B->B))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[b3a_galois_group_fixed_subring;
                     CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        ASM_SMT_TAC[FINITE_SUBSET; subgroup_of];
        SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; subgroup_of]]) in
    let b3a_fiber_eq_orbit = prove
     (`!(l:B ring) (e:B->bool) (v:B->bool) (Q0:B->bool).
         number_field l /\ e subfield_of l /\
         galois_extension(subfield_generated l e,l) I /\
         prime_ideal (ring_of_integers(subfield_generated l e)) v /\
         ~(v = {ring_0 l}) /\
         prime_ideal (ring_of_integers l) Q0 /\ v SUBSET Q0
         ==> {Q | prime_ideal (ring_of_integers l) Q /\
                  {x | x IN ring_carrier(ring_of_integers(subfield_generated l
                      e)) /\
                       x IN Q} = v} =
             IMAGE (\f. IMAGE f Q0)
               (group_carrier(galois_group(subfield_generated l e,l) I))`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(subfield_generated l e,l) (I:B->B)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[GSYM b3a_subring_eq_subfield_generated] THEN
        REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_0(subfield_generated l e) = ring_0 (l:B ring) /\
        ring_0(ring_of_integers(subfield_generated l e)) = ring_0 l`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED; SUBFIELD_GENERATED];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l e:B ring`; `l:B ring`;
                     `v:B->bool`; `Q0:B->bool`] b3a_galois_orbit_primes_above)
                         THEN
      ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN SUBST1_TAC THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `Q:B->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THENL
       [UNDISCH_TAC
         `{x | x IN ring_carrier(ring_of_integers(subfield_generated l e)) /\
               x IN Q} = (v:B->bool)` THEN SET_TAC[];
        MP_TAC(ISPECL [`subfield_generated l e:B ring`; `l:B ring`; `I:B->B`;
                       `v:B->bool`] NUMBER_FIELD_PRIMES_ABOVE) THEN
        ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; IMAGE_I; I_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]) in
    let b3a_orbit_sum_const_fun = prove
     (`!(l:B ring) (k:B ring) (Q0:B->bool) (ps:(B->bool)->complex).
         FINITE(group_carrier(galois_group(k,l) I)) /\
         (!g. g IN group_carrier(galois_group(k,l) I) ==> ps(IMAGE g Q0) = ps
           Q0)
         ==> Cx(&(CARD {f | f IN group_carrier(galois_group(k,l) I) /\
                            IMAGE f Q0 = Q0})) *
             vsum (IMAGE (\f. IMAGE f Q0) (group_carrier(galois_group(k,l) I)))
               ps =
             Cx(&(CARD(group_carrier(galois_group(k,l) I)))) * ps Q0`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`I:B->B`; `k:B ring`; `l:B ring`; `Q0:B->bool`;
                     `\Q:B->bool. Cx(&1)`] b3a_sum_over_galois_orbit) THEN
      ASM_SIMP_TAC[VSUM_CONST; FINITE_IMAGE; COMPLEX_CMUL; COMPLEX_MUL_RID] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `vsum (IMAGE (\f. IMAGE f Q0) (group_carrier(galois_group(k,l)
         (I:B->B))))
          (ps:(B->bool)->complex) =
        vsum (IMAGE (\f. IMAGE f Q0) (group_carrier(galois_group(k,l) I)))
          (\Q. ps Q0)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[FORALL_IN_IMAGE]; ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_CONST; FINITE_IMAGE; COMPLEX_CMUL] THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC]) in
    let b3a_primes_over_p_partition = prove
     (`!(l:B ring) (e:B->bool) (p:num) (P:B->bool) (ps:(B->bool)->complex).
         number_field l /\ e subfield_of l /\
         galois_extension(subfield_generated l {},l) I /\
         prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P
         ==> vsum {Q | prime_ideal (ring_of_integers l) Q /\ ring_of_num l p
           IN Q}
               ps =
             vsum {v | prime_ideal (ring_of_integers(subfield_generated l e))
               v /\
                       ring_of_num (subfield_generated l e) p IN v}
               (\v. vsum {Q | prime_ideal (ring_of_integers l) Q /\
                              {x | x IN ring_carrier
                                         (ring_of_integers(subfield_generated l
                                             e)) /\
                                   x IN Q} = v} ps)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN
      SUBGOAL_THEN
       `FINITE {Q | prime_ideal (ring_of_integers l) Q /\
                    ring_of_num l p IN (Q:B->bool)}`
      ASSUME_TAC THENL
       [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
        MP_TAC(ISPECL [`l:B ring`; `p:num`; `P:B->bool`]
          b3a_orbit_primes_over_p) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC FINITE_IMAGE THEN ASM_MESON_TAC[FINITE_GALOIS_GROUP];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_homomorphism(subfield_generated l e,l) (I:B->B)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[GSYM b3a_subring_eq_subfield_generated] THEN
        REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_of_num l p IN
        ring_carrier(ring_of_integers(subfield_generated l e):B ring)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers(subfield_generated l e):B ring`;
         `p:num`]
          RING_OF_NUM) THEN
        REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED;
                    RING_OF_NUM_SUBFIELD_GENERATED];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!Q. prime_ideal (ring_of_integers (l:B ring)) Q /\ ring_of_num l p IN Q
            ==> prime_ideal (ring_of_integers(subfield_generated l e))
                  {x | x IN ring_carrier(ring_of_integers(subfield_generated l
                      e)) /\
                       x IN Q}`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`subfield_generated l e:B ring`; `l:B ring`; `I:B->B`;
                       `Q:B->bool`] NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
        ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; I_THM] THEN
        MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
        CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `ring_of_num l p IN {ring_0(ring_of_integers l):B}` THEN
        REWRITE_TAC[ring_of_integers; SUBRING_GENERATED] THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
        ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_NUM_EQ_0] THEN
        ASM_MESON_TAC[PRIME_IMP_NZ; DIVIDES_ZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`\Q:B->bool. {x | x IN ring_carrier
                            (ring_of_integers(subfield_generated l e)) /\
                          x IN Q}`;
        `ps:(B->bool)->complex`;
        `{Q | prime_ideal (ring_of_integers l) Q /\
              ring_of_num l p IN (Q:B->bool)}`] VSUM_IMAGE_GEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      MATCH_MP_TAC(MESON[VSUM_EQ]
       `!s t (f:(B->bool)->complex) g.
          s = t /\ (!y. y IN t ==> f y = g y) ==> vsum s f = vsum t g`) THEN
      CONJ_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `v:B->bool` THEN
        REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC) THEN
          FIRST_X_ASSUM SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
          REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
          STRIP_TAC THEN
          MP_TAC(ISPECL [`l:B ring`; `e:B->bool`; `v:B->bool`]
            b3a_prime_below_exists) THEN
          ASM_SIMP_TAC[b3a_subring_eq_subfield_generated] THEN
          DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC) THEN
          EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `ring_of_num l p IN (v:B->bool)` THEN
          UNDISCH_TAC
           `{x | x IN ring_carrier(ring_of_integers(subfield_generated l e)) /\
                 x IN Q} = (v:B->bool)` THEN
          SET_TAC[]];
        X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `Q:B->bool` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        UNDISCH_TAC `ring_of_num l p IN (v:B->bool)` THEN SET_TAC[]]) in
    let b3a_card_decomposition_residue = prove
     (`!(l:B ring) (e:B->bool) (Q:B->bool).
         number_field l /\
         finite_extension(subfield_generated l e,l) I /\
         galois_extension(subfield_generated l e,l) I /\
         prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
         ==> CARD(group_carrier
                   (decomposition_group(subfield_generated l e,l) I Q)) =
             CARD(group_carrier
                   (inertia_group(subfield_generated l e,l) I
                      (ring_of_integers l) Q)) *
             residue_degree(ring_of_integers(subfield_generated l e),
                            ring_of_integers l) I Q`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_0(ring_of_integers l) = ring_0(l:B ring)` ASSUME_TAC
      THENL [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]; ALL_TAC] THEN
      SUBGOAL_THEN
       `{a:B | a IN ring_carrier(subfield_generated l e) /\
               I a IN ring_carrier(ring_of_integers l)} =
        ring_carrier(ring_of_integers(subfield_generated l e))`
      ASSUME_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED; I_THM] THEN SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l e:B ring`; `l:B ring`;
                     `ring_of_integers l:B ring`; `Q:B->bool`]
             CARD_DECOMPOSITION_GROUP) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS;
                      GSYM residue_degree] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT; PRIME_IMP_RING_IDEAL;
                   DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL;
                       DEDEKIND_RING_OF_INTEGERS]) in
    let b3a_residue_degree_prime_subfield = prove
     (`!(l:B ring) (Q:B->bool).
         field l
         ==> residue_degree(ring_of_integers(subfield_generated l {}),
                            ring_of_integers l) I Q =
             residue_degree(integer_ring,ring_of_integers l) (ring_of_int l) Q`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[residue_degree] THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; INTEGER_RING] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; o_THM; I_THM; IN_UNIV] THEN
      MESON_TAC[]) in
    let b3a_conj_primes_cards = prove
     (`!(l:B ring) (p:num) (P:B->bool) (Q0:B->bool).
         number_field l /\
         galois_extension(subfield_generated l {},l) I /\
         prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P
           /\
         prime_ideal (ring_of_integers l) Q0 /\ ring_of_num l p IN Q0
         ==> CARD {f | f IN group_carrier
                         (galois_group(subfield_generated l {},l) I) /\
                       IMAGE f Q0 = Q0} =
             CARD {f | f IN group_carrier
                         (galois_group(subfield_generated l {},l) I) /\
                       IMAGE f P = P} /\
             CARD(group_carrier(inertia_group(subfield_generated l {},l) I
                                  (ring_of_integers l) Q0)) =
             CARD(group_carrier(inertia_group(subfield_generated l {},l) I
                                  (ring_of_integers l) P))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      SUBGOAL_THEN
       `FINITE(group_carrier
          (galois_group(subfield_generated l {},l) (I:B->B)))`
      ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `p:num`; `P:B->bool`] b3a_orbit_primes_over_p)
          THEN
      MP_TAC(ISPECL [`l:B ring`; `p:num`; `Q0:B->bool`]
        b3a_orbit_primes_over_p) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN
       `FINITE {Q | prime_ideal (ring_of_integers l) Q /\
                    ring_of_num l p IN (Q:B->bool)}`
      ASSUME_TAC THENL [ASM_SMT_TAC[FINITE_IMAGE]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                       `l:B ring`; `P:B->bool`; `\Q:B->bool. Cx(&1)`]
          b3a_sum_over_galois_orbit) THEN
        MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                       `l:B ring`; `Q0:B->bool`; `\Q:B->bool. Cx(&1)`]
          b3a_sum_over_galois_orbit) THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL; COMPLEX_MUL_RID] THEN
        REWRITE_TAC[GSYM CX_MUL; CX_INJ; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
        SUBGOAL_THEN
         `~(CARD {Q | prime_ideal (ring_of_integers l) Q /\
                      ring_of_num l p IN (Q:B->bool)} = 0)`
        MP_TAC THENL
         [ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
          EXISTS_TAC `P:B->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
          SMT_TAC[EQ_MULT_RCANCEL]];
        SUBGOAL_THEN
         `?g:B->B. g IN group_carrier
                     (galois_group(subfield_generated l {},l) I) /\
                   Q0 = IMAGE g P`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC
           `IMAGE (\f. IMAGE f P)
              (group_carrier
                (galois_group(subfield_generated l {},l) (I:B->B))) =
            {Q | prime_ideal (ring_of_integers l) Q /\
                 ring_of_num l p IN (Q:B->bool)}` THEN
          REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
          DISCH_THEN(MP_TAC o SPEC `Q0:B->bool`) THEN ASM_REWRITE_TAC[] THEN
          SMT_TAC[];
          ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
        MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                       `l:B ring`; `ring_of_integers l:B ring`;
                       `\x:B->B. group_id(unit_group complex_ring)`;
                       `P:B->bool`; `g:B->B`] b3a_inertia_conj_invariant) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS;
                        GROUP_HOMOMORPHISM_TRIVIAL] THEN
        ANTS_TAC THENL [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL]; SIMP_TAC[]]]) in
    let b3a_fiber_sum_value = prove
     (`!(l:B ring) (e:B->bool) (chi:(B->B)->complex) (v:B->bool) (Q0:B->bool).
         number_field l /\ e subfield_of l /\
         galois_extension(subfield_generated l e,l) I /\
         FINITE(group_carrier(galois_group(subfield_generated l e,l) I)) /\
         group_homomorphism(galois_group(subfield_generated l e,l) I,
                            unit_group complex_ring) chi /\
         prime_ideal (ring_of_integers(subfield_generated l e)) v /\
         ~(v = {ring_0 l}) /\
         prime_ideal (ring_of_integers l) Q0 /\
         {x | x IN ring_carrier(ring_of_integers(subfield_generated l e)) /\
              x IN Q0} = v
         ==> Cx(&(CARD {f | f IN group_carrier
                                  (galois_group(subfield_generated l e,l) I) /\
                            IMAGE f Q0 = Q0})) *
             vsum {Q | prime_ideal (ring_of_integers l) Q /\
                       {x | x IN ring_carrier
                                  (ring_of_integers(subfield_generated l e)) /\
                            x IN Q} = v}
               (\Q. if !s. s IN group_carrier
                              (inertia_group(subfield_generated l e,l) I
                                 (ring_of_integers l) Q)
                           ==> chi s = Cx(&1)
                    then Cx(&(CARD(group_carrier
                              (inertia_group(subfield_generated l e,l) I
                                 (ring_of_integers l) Q))))
                    else Cx(&0)) =
             Cx(&(CARD(group_carrier(galois_group(subfield_generated l e,l)
                 I)))) *
             (if !s. s IN group_carrier
                            (inertia_group(subfield_generated l e,l) I
                               (ring_of_integers l) Q0)
                     ==> chi s = Cx(&1)
              then Cx(&(CARD(group_carrier
                              (inertia_group(subfield_generated l e,l) I
                                 (ring_of_integers l) Q0))))
              else Cx(&0)) /\
             ((!Q. prime_ideal (ring_of_integers l) Q /\ v SUBSET Q
                   ==> !g. g IN group_carrier
                                  (inertia_group(subfield_generated l e,l) I
                                     (ring_of_integers l) Q)
                           ==> chi g = Cx(&1)) <=>
              (!s. s IN group_carrier
                          (inertia_group(subfield_generated l e,l) I
                             (ring_of_integers l) Q0)
                   ==> chi s = Cx(&1)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(v:B->bool) SUBSET Q0` ASSUME_TAC THENL
       [UNDISCH_TAC
         `{x | x IN ring_carrier(ring_of_integers(subfield_generated l e)) /\
               x IN Q0} = (v:B->bool)` THEN SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_ideal (ring_of_integers l) (Q0:B->bool)` ASSUME_TAC
      THENL [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_0(subfield_generated l e) = ring_0 (l:B ring)`
      ASSUME_TAC THENL [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
      MP_TAC(GEN `g:B->B` (ISPECL
       [`I:B->B`; `subfield_generated l e:B ring`; `l:B ring`;
        `ring_of_integers l:B ring`; `chi:(B->B)->complex`; `Q0:B->bool`;
        `g:B->B`] b3a_inertia_conj_invariant)) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS]
          THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `e:B->bool`; `v:B->bool`; `Q0:B->bool`]
        b3a_fiber_eq_orbit) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
       [W(fun (asl,w) ->
          let ps = rand(rand(lhs w)) in
          MP_TAC(SPEC ps (ISPECL [`l:B ring`; `subfield_generated l e:B ring`;
                                  `Q0:B->bool`] b3a_orbit_sum_const_fun))) THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`I:B->B`; `subfield_generated l e:B ring`; `l:B ring`;
                       `v:B->bool`; `Q0:B->bool`] b3a_galois_orbit_primes_above)
                           THEN
        ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_TAC THEN EQ_TAC THENL
         [DISCH_THEN(MP_TAC o SPEC `Q0:B->bool`) THEN ASM_REWRITE_TAC[];
          DISCH_TAC THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
          SUBGOAL_THEN
           `(Q:B->bool) IN IMAGE (\f. IMAGE f Q0)
              (group_carrier(galois_group(subfield_generated l e,l) I))`
          MP_TAC THENL
           [ASM_REWRITE_TAC[IN_ELIM_THM];
            REWRITE_TAC[IN_IMAGE] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
            DISCH_THEN(X_CHOOSE_THEN `f0:B->B`
              (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
            ASM_SMT_TAC[]]]]) in
    let b3a_fiber_arith = prove
     (`!(nI:num) (nG:num) (nIK:num) (fK:num) (fv:num) (b:bool) (s:complex).
         ~(nI = 0) /\ ~(nG = 0) /\ ~(nIK = 0) /\ ~(fK = 0) /\
         Cx(&(nIK * fK)) * s = Cx(&nG) * (if b then Cx(&nIK) else Cx(&0))
         ==> inv(Cx(&nI)) * (inv(Cx(&nG)) * (Cx(&(nI * fK * fv)) * s)) =
             Cx(&fv) * (if b then Cx(&1) else Cx(&0))`,
      REPEAT GEN_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
      MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
       [`Cx(&fv)`,`d:complex`; `Cx(&fK)`,`c:complex`; `Cx(&nIK)`,`k:complex`;
        `Cx(&nG)`,`g:complex`; `Cx(&nI)`,`a:complex`] THEN
      COND_CASES_TAC THEN CONV_TAC COMPLEX_FIELD) in
    let b3a_fiber_arith_cards = prove
     (`!(nI:num) (nG:num) (nIK:num) (fK:num) (fv:num) (nD:num) (nDK:num)
        (b:bool) (s:complex).
         ~(nI = 0) /\ ~(nG = 0) /\ ~(nIK = 0) /\ ~(nDK = 0) /\
         nD = nI * fK * fv /\ nDK = nIK * fK /\
         Cx(&nDK) * s = Cx(&nG) * (if b then Cx(&nIK) else Cx(&0))
         ==> inv(Cx(&nI)) * (inv(Cx(&nG)) * (Cx(&nD) * s)) =
             Cx(&fv) * (if b then Cx(&1) else Cx(&0))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
      MATCH_MP_TAC b3a_fiber_arith THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[MULT_CLAUSES]) in
    let b3a_fiber_term = prove
     (`!(l:B ring) (e:B->bool) (chi:(B->B)->complex) (p:num) (P:B->bool)
        (v:B->bool).
         number_field l /\ e subfield_of l /\
         galois_extension(subfield_generated l {},l) I /\
         finite_extension(subfield_generated l e,l) I /\
         galois_extension(subfield_generated l e,l) I /\
         FINITE(group_carrier(galois_group(subfield_generated l e,l) I)) /\
         group_homomorphism(galois_group(subfield_generated l e,l) I,
                            unit_group complex_ring) chi /\
         prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P
           /\
         prime_ideal (ring_of_integers(subfield_generated l e)) v /\
         ring_of_num (subfield_generated l e) p IN v
         ==> inv(Cx(&(CARD(group_carrier
                   (inertia_group(subfield_generated l {},l) I
                      (ring_of_integers l) P))))) *
             (inv(Cx(&(CARD(group_carrier
                      (galois_group(subfield_generated l e,l) I))))) *
              (Cx(&(CARD {f | f IN group_carrier
                               (galois_group(subfield_generated l {},l)
                                   I) /\
                              IMAGE f P = P})) *
               vsum {Q | prime_ideal (ring_of_integers l) Q /\
                         {x | x IN ring_carrier
                                    (ring_of_integers(subfield_generated l e))
                                      /\
                              x IN Q} = v}
                 (\Q. if !s. s IN group_carrier
                                (inertia_group(subfield_generated l e,l) I
                                   (ring_of_integers l) Q)
                             ==> chi s = Cx(&1)
                      then Cx(&(CARD(group_carrier
                                (inertia_group(subfield_generated l e,l) I
                                   (ring_of_integers l) Q))))
                      else Cx(&0)))) =
             Cx(&(residue_degree
                    (integer_ring,ring_of_integers(subfield_generated l e))
                    (ring_of_int(subfield_generated l e)) v)) *
             (if !Q. prime_ideal (ring_of_integers l) Q /\ v SUBSET Q
                     ==> !g. g IN group_carrier
                                (inertia_group(subfield_generated l e,l) I
                                   (ring_of_integers l) Q)
                             ==> chi g = Cx(&1)
              then Cx(&1) else Cx(&0))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
       [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
      SUBGOAL_THEN
       `FINITE(group_carrier
          (galois_group(subfield_generated l {},l) (I:B->B)))`
      ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!(G:(B->B)group) s. FINITE(group_carrier G)
            ==> ~(CARD(group_carrier(subgroup_generated G s)) = 0)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated (G:(B->B)group)
          s))`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_SUBGROUP_GENERATED;
           subgroup_of];
          ALL_TAC] THEN
        UNDISCH_TAC
         `CARD(group_carrier(subgroup_generated (G:(B->B)group) s)) = 0` THEN
        ASM_SIMP_TAC[CARD_EQ_0] THEN
        MESON_TAC[GROUP_ID; MEMBER_NOT_EMPTY; NOT_IN_EMPTY];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_0(subfield_generated l e) = ring_0 (l:B ring) /\
        ring_0(ring_of_integers(subfield_generated l e)) = ring_0 l /\
        ring_0(ring_of_integers l) = ring_0 l`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED; SUBFIELD_GENERATED];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_of_num l p = ring_0 (l:B ring))` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
        ASM_MESON_TAC[PRIME_IMP_NZ; DIVIDES_ZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_of_num l p IN (v:B->bool)` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_of_num (subfield_generated l e) p IN (v:B->bool)` THEN
        REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(v = {ring_0 (l:B ring)})` ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_SING; NOT_IN_EMPTY]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `e:B->bool`; `v:B->bool`]
        b3a_prime_below_exists) THEN
      ASM_SIMP_TAC[b3a_subring_eq_subfield_generated] THEN
      DISCH_THEN(X_CHOOSE_THEN `Q0:B->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(v:B->bool) SUBSET Q0 /\ ring_of_num l p IN Q0`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `ring_of_num l p IN (v:B->bool)` THEN
        UNDISCH_TAC
         `{x | x IN ring_carrier(ring_of_integers(subfield_generated l e)) /\
               x IN Q0} = (v:B->bool)` THEN
        SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(Q0 = {ring_0 (l:B ring)})` ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_SING; NOT_IN_EMPTY]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_homomorphism(subfield_generated l e,l) (I:B->B)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[GSYM b3a_subring_eq_subfield_generated] THEN
        REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `e:B->bool`; `chi:(B->B)->complex`;
                     `v:B->bool`; `Q0:B->bool`] b3a_fiber_sum_value) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      SUBGOAL_THEN
       `CARD {f | f IN group_carrier
                    (galois_group(subfield_generated l e,l) (I:B->B)) /\
                  IMAGE f Q0 = Q0} =
        CARD(group_carrier(inertia_group(subfield_generated l e,l) I
                             (ring_of_integers l) Q0)) *
        residue_degree(ring_of_integers(subfield_generated l e),
                       ring_of_integers l) I Q0`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `e:B->bool`; `Q0:B->bool`]
          b3a_card_decomposition_residue) THEN
        ASM_REWRITE_TAC[DECOMPOSITION_GROUP];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `CARD {f | f IN group_carrier
                    (galois_group(subfield_generated l {},l) (I:B->B))
                      /\
                  IMAGE f P = P} =
        CARD(group_carrier(inertia_group(subfield_generated l {},l) I
                             (ring_of_integers l) P)) *
        residue_degree(ring_of_integers(subfield_generated l e),
                       ring_of_integers l) I Q0 *
        residue_degree (integer_ring,ring_of_integers(subfield_generated l e))
          (ring_of_int(subfield_generated l e)) v`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `p:num`; `P:B->bool`; `Q0:B->bool`]
          b3a_conj_primes_cards) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
        MP_TAC(ISPECL [`l:B ring`; `{}:B->bool`; `Q0:B->bool`]
          b3a_card_decomposition_residue) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[DECOMPOSITION_GROUP;
          MATCH_MP b3a_residue_degree_prime_subfield
            (ASSUME `field(l:B ring)`)] THEN
        DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC NUMBER_FIELD_RESIDUE_DEGREE_TOWER_Q THEN
        ASM_SIMP_TAC[IMAGE_I; FIELD_SUBFIELD_GENERATED];
        ALL_TAC] THEN
      MATCH_MP_TAC b3a_fiber_arith_cards THEN
      MAP_EVERY EXISTS_TAC
       [`CARD(group_carrier(inertia_group(subfield_generated l e,l) (I:B->B)
                              (ring_of_integers l) Q0))`;
        `residue_degree(ring_of_integers(subfield_generated l e),
                        ring_of_integers l) (I:B->B) Q0`;
        `CARD {f | f IN group_carrier
                     (galois_group(subfield_generated l e,l) (I:B->B)) /\
                   IMAGE f Q0 = Q0}`] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[inertia_group] THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[CARD_EQ_0] THEN
        MESON_TAC[GROUP_ID; MEMBER_NOT_EMPTY; NOT_IN_EMPTY];
        REWRITE_TAC[inertia_group] THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[CARD_EQ_0; FINITE_RESTRICT; GSYM MEMBER_NOT_EMPTY;
                     IN_ELIM_THM] THEN
        MP_TAC(ISPEC `decomposition_group(subfield_generated l e,l) (I:B->B) Q0`
          GROUP_ID) THEN
        REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC ORELSE ASM_REWRITE_TAC[]]) in
    (b3a_char_sum_subgroup, b3a_swap_conj_sum, b3a_conj_inertia_inter,
      b3a_sum_over_galois_orbit, b3a_galois_orbit_primes_above,
        b3a_inertia_conj_invariant, b3a_orbit_primes_over_p,
          b3a_galois_group_fixed_subring, b3a_prime_below_exists,
            b3a_subring_eq_subfield_generated, b3a_lhs_orbit_sum,
              b3a_fiber_eq_orbit, b3a_orbit_sum_const_fun,
                b3a_primes_over_p_partition, b3a_card_decomposition_residue,
                  b3a_residue_degree_prime_subfield, b3a_conj_primes_cards,
                    b3a_fiber_sum_value, b3a_fiber_arith,
                      b3a_fiber_arith_cards, b3a_fiber_term)) in
  let b2a_galois_pow_congruence = prove
   (`!(h:A->B) k l Q (f:B->B) (N:num).
          ring_ideal (ring_of_integers l) Q /\
          f IN group_carrier(galois_group(k,l) h) /\ IMAGE f Q = Q /\
          (!x. x IN ring_carrier(ring_of_integers l)
               ==> ring_sub l (f x) (ring_pow l x N) IN Q)
          ==> !m x. x IN ring_carrier(ring_of_integers l)
                    ==> ring_sub l (group_pow (galois_group(k,l) h) f m x)
                          (ring_pow l x (N EXP m)) IN Q`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ALL_TAC] THEN
    INDUCT_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC]) THENL
     [REWRITE_TAC[group_pow; EXP; CONJUNCT2 GALOIS_GROUP; I_THM] THEN
      ASM_SIMP_TAC[RING_POW_1; RING_SUB_REFL] THEN
      ASM_SMT_TAC[IN_RING_IDEAL_0; RING_OF_INTEGERS];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    REWRITE_TAC[group_pow; EXP; CONJUNCT2 GALOIS_GROUP; o_THM] THEN
    ABBREV_TAC `y = group_pow (galois_group(k,l) (h:A->B)) f m (x:B)` THEN
    ABBREV_TAC `z = ring_pow l (x:B) (N EXP m)` THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier(ring_of_integers l) /\
                  (z:B) IN ring_carrier(ring_of_integers l)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["y"; "z"] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                       `group_pow (galois_group(k,l) (h:A->B)) f m`]
          GALOIS_GROUP_RING_OF_INTEGERS) THEN
        ASM_SIMP_TAC[GROUP_POW] THEN ASM SET_TAC[];
        MP_TAC(ISPECL [`ring_of_integers l:B ring`; `x:B`; `N EXP m`]
          RING_POW) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l /\ (z:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow l (x:B) (N * N EXP m) = ring_pow l z N`
    SUBST1_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_POW_POW] THEN
      AP_TERM_TAC THEN REWRITE_TAC[MULT_SYM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`;
                   `(f:B->B)(ring_sub l y z)`;
                   `ring_sub l ((f:B->B) z) (ring_pow l z N)`]
      IN_RING_IDEAL_ADD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`] RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN `(f:B->B) y IN ring_carrier l /\ f z IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW; RING_RULE
     `ring_add r (ring_sub r a b) (ring_sub r b c) = ring_sub r a c:A`]) in
  let b2a_same_residue_action_inertia = prove
   (`!(h:A->B) k l Q (g1:B->B) (g2:B->B).
          ring_ideal (ring_of_integers l) Q /\
          g1 IN group_carrier(galois_group(k,l) h) /\ IMAGE g1 Q = Q /\
          g2 IN group_carrier(galois_group(k,l) h) /\ IMAGE g2 Q = Q /\
          (!x. x IN ring_carrier(ring_of_integers l)
               ==> ring_sub l (g2 x) (g1 x) IN Q)
          ==> group_mul (galois_group(k,l) h)
                (group_inv (galois_group(k,l) h) g1) g2
              IN group_carrier(inertia_group(k,l) h (ring_of_integers l) Q)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(g1:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `ring_of_integers l:B ring`; `Q:B->bool`]
      (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; DECOMPOSITION_GROUP;
                      IN_ELIM_THM] THEN
      MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; CONJUNCT2 GALOIS_GROUP] THEN
    MP_TAC(ISPECL [`decomposition_group(k,l) (h:A->B) Q`; `g1:B->B`]
      GROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `inverse(g1:B->B)`;
                     `g2:B->B`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[IMAGE_o]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(g1:B->B) permutes ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GALOIS_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (inverse(g1:B->B)) /\
                  ring_homomorphism(l,l) (g1:B->B) /\
                  ring_homomorphism(l,l) (g2:B->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `(g1:B->B) x IN ring_carrier l /\ (g2:B->B) x IN ring_carrier
      l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (inverse (g1:B->B) ((g2:B->B) x)) x =
      inverse g1 (ring_sub l (g2 x) (g1 x))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `inverse(g1:B->B)`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN
      ASM_MESON_TAC[PERMUTES_INVERSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l ((g2:B->B) x) ((g1:B->B) x) IN Q` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `IMAGE (inverse(g1:B->B)) Q = Q` THEN SET_TAC[]) in
  let b2a_prime_subfield_below = prove
   (`!(l:B ring) (p:num) (P:B->bool).
          number_field l /\
          galois_extension(subfield_generated l {},l) I /\
          prime p /\
          prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P
          ==> prime_ideal (ring_of_integers(subfield_generated l {}))
                {x | x IN ring_carrier(ring_of_integers
                            (subfield_generated l {})) /\ x IN P} /\
              ~({x | x IN ring_carrier(ring_of_integers
                            (subfield_generated l {})) /\ x IN P} =
                {ring_0 (subfield_generated l {})}) /\
              IMAGE I {x | x IN ring_carrier(ring_of_integers
                            (subfield_generated l {})) /\ x IN P}
              SUBSET P /\
              ideal_norm (ring_of_integers(subfield_generated l {}))
                {x | x IN ring_carrier(ring_of_integers
                            (subfield_generated l {})) /\ x IN P} = p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
    SUBGOAL_THEN
     `field(l:B ring) /\
      ring_homomorphism(subfield_generated l {},l) (I:B->B)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
      SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(ring_of_integers(subfield_generated l {}),
                        ring_of_integers l) (I:B->B)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated l {}):B ring`;
                   `ring_of_integers l:B ring`; `I:B->B`; `P:B->bool`]
      PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `p:num`; `P:B->bool`]
      NUMBER_FIELD_IDEAL_NORM_ABOVE_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~(residue_degree (integer_ring,ring_of_integers l) (ring_of_int l)
          (P:B->bool) = 0)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `P:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
      ASM_REWRITE_TAC[EXP] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers(subfield_generated l {}):B ring`;
                     `ring_of_integers l:B ring`; `I:B->B`]
        RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_REWRITE_TAC[I_THM; RING_OF_INTEGERS] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_of_num (l:B ring) p IN
        {x | x IN ring_carrier(ring_of_integers
                    (subfield_generated l {})) /\ x IN P}`
      MP_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
          [GSYM th] THEN REWRITE_TAC[GSYM th]) THEN
        MESON_TAC[RING_OF_NUM; RING_OF_INTEGERS];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN
      MP_TAC(ISPECL [`subfield_generated l {}:B ring`; `l:B ring`;
                     `I:B->B`] RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IMAGE_I; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated l {}):B ring`;
                   `ring_of_integers l:B ring`; `I:B->B`; `P:B->bool`]
      IDEAL_NORM_RESIDUE_DEGREE) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    REWRITE_TAC[MATCH_MP b3a_residue_degree_prime_subfield
      (ASSUME `field(l:B ring)`)] THEN
    ASM_REWRITE_TAC[EXP_MONO_EQ] THEN MESON_TAC[]) in
  let b2a_frob_pow_inertia_coset = prove
   (`!(l:B ring) (p:num) (P:B->bool) (j:num).
          number_field l /\
          galois_extension(subfield_generated l {},l) I /\
          prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P
          ==> IMAGE (\tu. group_mul
                            (galois_group(subfield_generated l {},l) I)
                            (group_pow
                              (galois_group(subfield_generated l {},l)
                                I)
                              (frobenius_element
                                (subfield_generated l {},l) I
                                (ring_of_integers l) P) j) tu)
                (group_carrier(inertia_group(subfield_generated l {},l)
                                 I (ring_of_integers l) P)) =
              {g | g IN group_carrier
                          (galois_group(subfield_generated l {},l) I) /\
                   IMAGE g P = P /\
                   !y. y IN ring_carrier(ring_of_integers l)
                       ==> ring_sub l (g y) (ring_pow l y (p EXP j)) IN P}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `p:num`; `P:B->bool`]
      b2a_prime_subfield_below) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`;
                   `{x | x IN ring_carrier(ring_of_integers
                            (subfield_generated l {})) /\
                         (x:B) IN P}`; `P:B->bool`]
      NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal (ring_of_integers l) (P:B->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`; `P:B->bool`;
                   `frobenius_element (subfield_generated l {},l)
                      (I:B->B) (ring_of_integers l) P`; `p:num`]
      b2a_galois_pow_congruence) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SPEC `j:num`) THEN
    SUBGOAL_THEN
     `!n. group_pow (galois_group(subfield_generated l {},l) I)
            (frobenius_element (subfield_generated l {},l)
               (I:B->B) (ring_of_integers l) P) n
          IN group_carrier(galois_group(subfield_generated l {},l) I) /\
          IMAGE (group_pow (galois_group(subfield_generated l {},l) I)
            (frobenius_element (subfield_generated l {},l)
               (I:B->B) (ring_of_integers l) P) n) P = P`
    (MP_TAC o SPEC `j:num`) THENL
     [ASM_SIMP_TAC[GROUP_POW] THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[group_pow; CONJUNCT2 GALOIS_GROUP; IMAGE_I; IMAGE_o];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`; `ring_of_integers l:B ring`; `P:B->bool`]
      (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; DECOMPOSITION_GROUP;
                      IN_ELIM_THM] THEN
      MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
      DISCH_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B->B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `t:B->B`
        (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; IMAGE_o; o_THM] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:B->B) y IN ring_carrier(ring_of_integers l)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                       `l:B ring`; `t:B->B`] GALOIS_GROUP_RING_OF_INTEGERS) THEN
        ASM_SIMP_TAC[] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`;
                     `ring_sub l
                       (group_pow
                         (galois_group(subfield_generated l {},l) I)
                         (frobenius_element (subfield_generated l {},l)
                            (I:B->B) (ring_of_integers l) P) j ((t:B->B) y))
                       (ring_pow l (t y) (p EXP j))`;
                     `ring_sub l (ring_pow l ((t:B->B) y) (p EXP j))
                                 (ring_pow l (y:B) (p EXP j))`]
        IN_RING_IDEAL_ADD) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`;
                       `(t:B->B) y`; `y:B`; `p EXP j`] RING_POW_SUB_IN_IDEAL)
                         THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN
      MATCH_MP_TAC(RING_RULE
       `a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_add r (ring_sub r a b) (ring_sub r b c) = ring_sub r a c:A`)
          THEN
      SUBGOAL_THEN
       `group_pow (galois_group(subfield_generated l {},l) I)
          (frobenius_element (subfield_generated l {},l)
             (I:B->B) (ring_of_integers l) P) j ((t:B->B) y)
        IN ring_carrier(ring_of_integers l)`
      MP_TAC THENL
       [MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                       `l:B ring`;
                       `group_pow (galois_group(subfield_generated l {},l)
                          I) (frobenius_element (subfield_generated l {},l)
                          (I:B->B) (ring_of_integers l) P) j`]
          GALOIS_GROUP_RING_OF_INTEGERS) THEN
        ASM_SIMP_TAC[] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`] RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
      ASM_SMT_TAC[RING_POW];
      STRIP_TAC THEN
      EXISTS_TAC
       `group_mul (galois_group(subfield_generated l {},l) I)
         (group_inv (galois_group(subfield_generated l {},l) I)
           (group_pow (galois_group(subfield_generated l {},l) I)
             (frobenius_element (subfield_generated l {},l)
                (I:B->B) (ring_of_integers l) P) j)) g` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ALL_TAC] THEN
      MATCH_MP_TAC b2a_same_residue_action_inertia THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`;
                     `ring_sub l ((g:B->B) x) (ring_pow l x (p EXP j))`;
                     `ring_sub l
                       (group_pow
                         (galois_group(subfield_generated l {},l) I)
                         (frobenius_element (subfield_generated l {},l)
                            (I:B->B) (ring_of_integers l) P) j (x:B))
                       (ring_pow l x (p EXP j))`]
        IN_RING_IDEAL_SUB) THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN
      MATCH_MP_TAC(RING_RULE
       `a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_sub r (ring_sub r a c) (ring_sub r b c) = ring_sub r a b:A`)
          THEN
      MP_TAC(ISPECL [`l:B ring`] RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_POW; GALOIS_GROUP_RING_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER]]) in
  let b2a_conj_residue_pow_subset = prove
   (`!(h:A->B) k l Q (x:B->B) (N:num).
          ring_ideal (ring_of_integers l) Q /\
          x IN group_carrier(galois_group(k,l) h)
          ==> IMAGE (\t. group_mul (galois_group(k,l) h)
                           (group_inv (galois_group(k,l) h) x)
                           (group_mul (galois_group(k,l) h) t x))
                {g | g IN group_carrier(galois_group(k,l) h) /\
                     IMAGE g Q = Q /\
                     !y. y IN ring_carrier(ring_of_integers l)
                         ==> ring_sub l (g y) (ring_pow l y N) IN Q}
              SUBSET
              {g | g IN group_carrier(galois_group(k,l) h) /\
                   IMAGE g (IMAGE (inverse x) Q) = IMAGE (inverse x) Q /\
                   !y. y IN ring_carrier(ring_of_integers l)
                       ==> ring_sub l (g y) (ring_pow l y N)
                           IN IMAGE (inverse x) Q}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `t:B->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (galois_group(k,l) (h:A->B))
        (group_inv (galois_group(k,l) h) x)
        (group_mul (galois_group(k,l) h) t x)
      IN group_carrier(galois_group(k,l) h)`
    MP_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `x:B->B`] GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN REPEAT DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B->B) permutes ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GALOIS_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (inverse(x:B->B)) /\
                  ring_homomorphism(l,l) (x:B->B) /\
                  ring_homomorphism(l,l) (t:B->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IMAGE_o] THEN
      SUBGOAL_THEN `IMAGE (x:B->B) (IMAGE (inverse x) Q) = Q` SUBST1_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN SET_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(x:B->B) y IN ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B->B`]
        GALOIS_GROUP_RING_OF_INTEGERS) THEN
      ASM_SIMP_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l /\ (x:B->B) y IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:B->B)((x:B->B) y) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (inverse (x:B->B) ((t:B->B) (x y))) (ring_pow l y N) =
      inverse x (ring_sub l (t (x y)) (ring_pow l (x y) N))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `inverse(x:B->B)`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(K ALL_TAC) THEN
      AP_TERM_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `inverse(x:B->B)`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN SIMP_TAC[];
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]]) in
  let b2a_conj_residue_pow = prove
   (`!(h:A->B) k l Q (x:B->B) (N:num).
          ring_ideal (ring_of_integers l) Q /\
          x IN group_carrier(galois_group(k,l) h)
          ==> IMAGE (\t. group_mul (galois_group(k,l) h)
                           (group_inv (galois_group(k,l) h) x)
                           (group_mul (galois_group(k,l) h) t x))
                {g | g IN group_carrier(galois_group(k,l) h) /\
                     IMAGE g Q = Q /\
                     !y. y IN ring_carrier(ring_of_integers l)
                         ==> ring_sub l (g y) (ring_pow l y N) IN Q} =
              {g | g IN group_carrier(galois_group(k,l) h) /\
                   IMAGE g (IMAGE (inverse x) Q) = IMAGE (inverse x) Q /\
                   !y. y IN ring_carrier(ring_of_integers l)
                       ==> ring_sub l (g y) (ring_pow l y N)
                           IN IMAGE (inverse x) Q}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[b2a_conj_residue_pow_subset] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `x:B->B`] GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B->B) permutes ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GALOIS_GROUP]; ALL_TAC] THEN
    EXISTS_TAC `(x:B->B) o (g:B->B) o inverse x` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (galois_group(k,l) (h:A->B)) x
        (group_mul (galois_group(k,l) h) g (group_inv (galois_group(k,l) h) x))
      IN group_carrier(galois_group(k,l) h)`
    MP_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `IMAGE (x:B->B) (IMAGE (inverse x) Q) = Q` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN SIMP_TAC[IMAGE_ID];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[IMAGE_o]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (x:B->B) /\
                  ring_homomorphism(l,l) (g:B->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `inverse(x:B->B) y IN ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `inverse(x:B->B)`]
        GALOIS_GROUP_RING_OF_INTEGERS) THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(y:B) IN ring_carrier(ring_of_integers l)` THEN SET_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `z = inverse(x:B->B) y` THEN
    SUBGOAL_THEN `(y:B) = (x:B->B) (z:B)` SUBST1_TAC THENL
     [EXPAND_TAC "z" THEN FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES)
       THEN SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN SIMP_TAC[] THEN
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:B->B) z IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l ((x:B->B) ((g:B->B) z)) (ring_pow l (x z) N) =
      x (ring_sub l (g z) (ring_pow l z N))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `x:B->B`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(K ALL_TAC) THEN
      AP_TERM_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `x:B->B`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l ((g:B->B) z) (ring_pow l z N)
                  IN IMAGE (inverse(x:B->B)) Q`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[IN_IMAGE];
      ALL_TAC] THEN
    UNDISCH_TAC `IMAGE (x:B->B) (IMAGE (inverse x) Q) = Q` THEN SET_TAC[]) in
  let b2a_lhs_frob_orbit_sum = prove
   (`!(l:B ring) (H:(B->B)->bool) (chi:(B->B)->complex) (p:num) (P:B->bool)
      (j:num).
       number_field l /\
       galois_extension(subfield_generated l {},l) I /\
       H subgroup_of galois_group(subfield_generated l {},l) I /\
       prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P
       ==> vsum (group_carrier(inertia_group(subfield_generated l {},l) I
                 (ring_of_integers l) P))
             (\tu. inv(Cx(&(CARD H))) *
                   vsum (group_carrier (galois_group(subfield_generated l
                     {},l) I))
                    (\x. if group_mul (galois_group(subfield_generated l
                      {},l) I) (group_inv
                        (galois_group(subfield_generated l {},l) I) x)
                              (group_mul (galois_group(subfield_generated l
                                {},l) I)
                                (group_mul (galois_group(subfield_generated l
                                  {},l) I) (group_pow
                                    (galois_group(subfield_generated l {},l) I) (frobenius_element
                                        (subfield_generated l {},l) I
                   (ring_of_integers l) P) j) tu) x) IN H
                         then chi(group_mul (galois_group(subfield_generated l
                           {},l) I) (group_inv
                             (galois_group(subfield_generated l {},l)
                               I) x)
                                   (group_mul (galois_group(subfield_generated
                                     l {},l) I)
                                     (group_mul
                                       (galois_group(subfield_generated l
                                         {},l) I) (group_pow
                                           (galois_group(subfield_generated l
                                             {},l) I)
                                               (frobenius_element
                                                 (subfield_generated l {},l) I
                   (ring_of_integers l) P) j) tu) x))
                         else Cx(&0))) =
           inv(Cx(&(CARD H))) *
           (Cx(&(CARD {f | f IN group_carrier (galois_group(subfield_generated
             l {},l) I) /\ IMAGE f P = P})) *
            vsum {Q | prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN
              Q}
              (\Q. vsum ({g | g IN group_carrier
                (galois_group(subfield_generated l {},l) I) /\
              IMAGE g Q = Q /\
              !y. y IN ring_carrier(ring_of_integers l)
                  ==> ring_sub l (g y) (ring_pow l y (p EXP j)) IN Q} INTER H)
                    chi))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
    SUBGOAL_THEN `FINITE(group_carrier (galois_group(subfield_generated l
      {},l) (I:B->B)))` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `(group_carrier(inertia_group(subfield_generated l {},l) (I:B->B)
                 (ring_of_integers l) P)) SUBSET group_carrier
                   (galois_group(subfield_generated l {},l) (I:B->B))`
                     ASSUME_TAC THENL
     [REWRITE_TAC[inertia_group] THEN
      SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; subgroup_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (group_carrier(inertia_group(subfield_generated l
      {},l) (I:B->B)
                 (ring_of_integers l) P))` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `p:num`; `P:B->bool`]
      b2a_prime_subfield_below) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`;
                   `{x | x IN ring_carrier(ring_of_integers
                            (subfield_generated l {})) /\
                         (x:B) IN P}`; `P:B->bool`]
      NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_pow (galois_group(subfield_generated l {},l)
      (I:B->B)) (frobenius_element (subfield_generated l {},l) (I:B->B)
                   (ring_of_integers l) P) j IN group_carrier
                     (galois_group(subfield_generated l {},l)
                       (I:B->B))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`\tu. group_mul (galois_group(subfield_generated l {},l)
       (I:B->B)) (group_pow (galois_group(subfield_generated l {},l)
         (I:B->B)) (frobenius_element (subfield_generated l {},l)
           (I:B->B)
                   (ring_of_integers l) P) j) (tu:B->B)`;
      `\t. vsum (group_carrier (galois_group(subfield_generated l {},l) (I:B->B)))
            (\x. if group_mul (galois_group(subfield_generated l {},l)
              (I:B->B)) (group_inv (galois_group(subfield_generated l {},l) (I:B->B)) x) (group_mul (galois_group(subfield_generated
                  l {},l) (I:B->B)) t x) IN H
                 then (chi:(B->B)->complex)
                       (group_mul (galois_group(subfield_generated l {},l) (I:B->B)) (group_inv
                           (galois_group(subfield_generated l {},l)
                             (I:B->B)) x) (group_mul
                               (galois_group(subfield_generated l {},l) (I:B->B)) t x))
                 else Cx(&0))`;
      `(group_carrier(inertia_group(subfield_generated l {},l) (I:B->B)
                 (ring_of_integers l) P))`] VSUM_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GROUP_MUL_LCANCEL; SUBSET];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[b2a_frob_pow_inertia_coset] THEN
    SUBGOAL_THEN `{g | g IN group_carrier (galois_group(subfield_generated l
      {},l) (I:B->B)) /\
              IMAGE g P = P /\
              !y. y IN ring_carrier(ring_of_integers l)
                  ==> ring_sub l (g y) (ring_pow l y (p EXP j)) IN P} SUBSET
                    group_carrier (galois_group(subfield_generated l {},l) (I:B->B))` ASSUME_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[b3a_swap_conj_sum] THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`; `P:B->bool`;
                   `\Q:B->bool. vsum ({g | g IN group_carrier
                     (galois_group(subfield_generated l {},l)
                       (I:B->B)) /\
              IMAGE g Q = Q /\
              !y. y IN ring_carrier(ring_of_integers l)
                  ==> ring_sub l (g y) (ring_pow l y (p EXP j)) IN Q} INTER H)
                    (chi:(B->B)->complex)`]
      b3a_sum_over_galois_orbit) THEN
    ASM_SIMP_TAC[b3a_orbit_primes_over_p] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC b2a_conj_residue_pow THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]) in
  let b2a_exp_sub_1_divides_imp = prove
   (`!q f j. 2 <= q /\ ~(f = 0) /\ (q EXP f - 1) divides (q EXP j - 1)
             ==> f divides j`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`j:num`; `f:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY ABBREV_TAC [`a = j DIV f`; `r = j MOD f`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q EXP r = 0) /\ ~(q EXP (a * f) = 0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(q EXP f - 1) divides (q EXP r - 1)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(q EXP f - 1) divides (q EXP (a * f) - 1)` ASSUME_TAC THENL
       [MP_TAC(SPECL [`a:num`; `q EXP f`] DIVIDES_EXP_MINUS1) THEN
        REWRITE_TAC[EXP_EXP] THEN REWRITE_TAC[MULT_SYM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `q EXP r - 1 = (q EXP j - 1) - q EXP r * (q EXP (a * f) - 1)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[EXP_ADD; LEFT_SUB_DISTRIB; MULT_CLAUSES] THEN
        SUBGOAL_THEN `q EXP r <= q EXP r * q EXP (a * f)` MP_TAC THENL
         [MP_TAC(SPECL [`q EXP r`; `1`; `q EXP (a * f)`] LE_MULT_LCANCEL) THEN
          REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        REWRITE_TAC[MULT_SYM] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC DIVIDES_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `q EXP r = 1` MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      SUBGOAL_THEN `q EXP r < q EXP f` MP_TAC THENL
       [ASM_REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_ARITH_TAC;
      ASM_REWRITE_TAC[EXP_EQ_1] THEN STRIP_TAC THENL
       [ASM_ARITH_TAC;
        ASM_REWRITE_TAC[ADD_CLAUSES] THEN REWRITE_TAC[divides] THEN
        MESON_TAC[MULT_SYM]]]) in
  let b2a_cong_1_divides_sub_1 = prove
   (`!x n. ~(x = 0) /\ (x == 1) (mod n) ==> n divides (x - 1)`,
    INDUCT_TAC THEN REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
    REWRITE_TAC[ADD1] THEN NUMBER_TAC) in
  let b2a_quotient_pow_fixed_divides = prove
   (`!(r:A ring) (v:A->bool) (p:num) (f:num) (j:num).
       prime_ideal r v /\ FINITE(ring_carrier(quotient_ring r v)) /\
       prime p /\ CARD(ring_carrier(quotient_ring r v)) = p EXP f /\
       (!y. y IN ring_carrier r ==> ring_sub r (ring_pow r y (p EXP j)) y IN v)
       ==> f divides j`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal r (v:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN `field(quotient_ring r (v:A->bool))` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_IMP_FIELD THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN `~(f = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `2 <= CARD(ring_carrier(quotient_ring r (v:A->bool)))` MP_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `CARD{ring_0(quotient_ring r (v:A->bool)),
                         ring_1(quotient_ring r v)}` THEN
        CONJ_TAC THENL
         [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
          FIRST_ASSUM(ASSUME_TAC o GSYM o MATCH_MP FIELD_NONTRIVIAL) THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC;
          MATCH_MP_TAC CARD_SUBSET THEN
          ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1]];
        ASM_REWRITE_TAC[EXP] THEN ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPEC `quotient_ring r (v:A->bool)` FINITE_FIELD_PRIMITIVE_ROOT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?y:A. y IN ring_carrier r /\ g = ring_coset r v y`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `(g:A->bool) IN {ring_coset r v a | a | a IN ring_carrier r}`
      MP_TAC THENL
       [ASM_MESON_TAC[QUOTIENT_RING_CARRIER];
        REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_order (quotient_ring r v) (g:A->bool) = 0)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ARITH_RULE `~(x = 0) /\ ~(x = 1) ==> ~(x - 1 = 0)`) THEN
      REWRITE_TAC[EXP_EQ_0; EXP_EQ_1] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (quotient_ring r v) (g:A->bool) (p EXP j) =
      ring_pow (quotient_ring r v) g 1`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o
        check (fun th -> lhs(concl th) = `g:A->bool`)) THEN
      MP_TAC(ISPECL [`r:A ring`; `v:A->bool`]
        RING_HOMOMORPHISM_RING_COSET) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW
        th)]) THEN
      ASM_SIMP_TAC[RING_COSET_EQ; RING_POW; RING_POW_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_EQ_GEN] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC b2a_exp_sub_1_divides_imp THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC b2a_cong_1_divides_sub_1 THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC) in
  let b2a_frob_pow_coset_gen = prove
   (`!(k:B ring) (l:B ring) (q:B->bool) (N:num) (P:B->bool) (j:num).
          number_field l /\ galois_extension(k,l) I /\
          prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
          ideal_norm (ring_of_integers k) q = N /\
          prime_ideal (ring_of_integers l) P /\ q SUBSET P
          ==> IMAGE (\tu. group_mul (galois_group(k,l) I)
                            (group_pow (galois_group(k,l) I)
                              (frobenius_element (k,l) I (ring_of_integers l) P)
                              j) tu)
                (group_carrier(inertia_group(k,l) I (ring_of_integers l) P)) =
              {g | g IN group_carrier (galois_group(k,l) I) /\
                   IMAGE g P = P /\
                   !y. y IN ring_carrier(ring_of_integers l)
                       ==> ring_sub l (g y) (ring_pow l y (N EXP j)) IN P}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `k:B ring`; `l:B ring`; `q:B->bool`; `P:B->bool`]
      NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal (ring_of_integers l) (P:B->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`I:B->B`; `k:B ring`;
                   `l:B ring`; `P:B->bool`;
                   `frobenius_element (k,l)
                      (I:B->B) (ring_of_integers l) P`; `N:num`]
      b2a_galois_pow_congruence) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SPEC `j:num`) THEN
    SUBGOAL_THEN
     `!n. group_pow (galois_group(k,l) I)
            (frobenius_element (k,l)
               (I:B->B) (ring_of_integers l) P) n
          IN group_carrier(galois_group(k,l) I) /\
          IMAGE (group_pow (galois_group(k,l) I)
            (frobenius_element (k,l)
               (I:B->B) (ring_of_integers l) P) n) P = P`
    (MP_TAC o SPEC `j:num`) THENL
     [ASM_SIMP_TAC[GROUP_POW] THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[group_pow; CONJUNCT2 GALOIS_GROUP; IMAGE_I; IMAGE_o];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`I:B->B`; `k:B ring`;
                   `l:B ring`; `ring_of_integers l:B ring`; `P:B->bool`]
      (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; DECOMPOSITION_GROUP;
                      IN_ELIM_THM] THEN
      MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
      DISCH_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B->B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `t:B->B`
        (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; IMAGE_o; o_THM] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:B->B) y IN ring_carrier(ring_of_integers l)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`I:B->B`; `k:B ring`;
                       `l:B ring`; `t:B->B`] GALOIS_GROUP_RING_OF_INTEGERS) THEN
        ASM_SIMP_TAC[] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`;
                     `ring_sub l
                       (group_pow
                         (galois_group(k,l) I)
                         (frobenius_element (k,l)
                            (I:B->B) (ring_of_integers l) P) j ((t:B->B) y))
                       (ring_pow l (t y) (N EXP j))`;
                     `ring_sub l (ring_pow l ((t:B->B) y) (N EXP j))
                                 (ring_pow l (y:B) (N EXP j))`]
        IN_RING_IDEAL_ADD) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`;
                       `(t:B->B) y`; `y:B`; `N EXP j`] RING_POW_SUB_IN_IDEAL)
                         THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN
      MATCH_MP_TAC(RING_RULE
       `a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_add r (ring_sub r a b) (ring_sub r b c) = ring_sub r a c:A`)
          THEN
      SUBGOAL_THEN
       `group_pow (galois_group(k,l) I)
          (frobenius_element (k,l)
             (I:B->B) (ring_of_integers l) P) j ((t:B->B) y)
        IN ring_carrier(ring_of_integers l)`
      MP_TAC THENL
       [MP_TAC(ISPECL [`I:B->B`; `k:B ring`;
                       `l:B ring`;
                       `group_pow (galois_group(k,l)
                          I) (frobenius_element (k,l)
                          (I:B->B) (ring_of_integers l) P) j`]
          GALOIS_GROUP_RING_OF_INTEGERS) THEN
        ASM_SIMP_TAC[] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`] RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
      ASM_SMT_TAC[RING_POW];
      STRIP_TAC THEN
      EXISTS_TAC
       `group_mul (galois_group(k,l) I)
         (group_inv (galois_group(k,l) I)
           (group_pow (galois_group(k,l) I)
             (frobenius_element (k,l)
                (I:B->B) (ring_of_integers l) P) j)) g` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ALL_TAC] THEN
      MATCH_MP_TAC b2a_same_residue_action_inertia THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`;
                     `ring_sub l ((g:B->B) x) (ring_pow l x (N EXP j))`;
                     `ring_sub l
                       (group_pow
                         (galois_group(k,l) I)
                         (frobenius_element (k,l)
                            (I:B->B) (ring_of_integers l) P) j (x:B))
                       (ring_pow l x (N EXP j))`]
        IN_RING_IDEAL_SUB) THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN
      MATCH_MP_TAC(RING_RULE
       `a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_sub r (ring_sub r a c) (ring_sub r b c) = ring_sub r a b:A`)
          THEN
      MP_TAC(ISPECL [`l:B ring`] RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_POW; GALOIS_GROUP_RING_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER]]) in
  let b2a_frob_char_conj = prove
   (`!(k:B ring) (l:B ring) (chi:(B->B)->complex) (q:B->bool) (Q:B->bool)
      (f:B->B).
       number_field l /\ galois_extension(k,l) I /\
       FINITE(group_carrier(galois_group(k,l) I)) /\
       group_homomorphism(galois_group(k,l) I,unit_group complex_ring) chi /\
       prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) Q /\ q SUBSET Q /\
       f IN group_carrier(galois_group(k,l) I) /\
       (!s. s IN group_carrier(inertia_group(k,l) I (ring_of_integers l) Q)
            ==> chi s = Cx(&1))
       ==> chi(frobenius_element (k,l) I (ring_of_integers l) (IMAGE f Q)) =
           chi(frobenius_element (k,l) I (ring_of_integers l) Q)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `k:B ring`; `l:B ring`; `q:B->bool`; `Q:B->bool`]
      b3a_galois_orbit_primes_above) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers l) (IMAGE (f:B->B) Q) /\ q SUBSET IMAGE f Q`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
      DISCH_THEN(MP_TAC o SPEC `IMAGE (f:B->B) Q`) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `f:B->B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal (ring_of_integers l) (Q:B->bool) /\
                  ring_ideal (ring_of_integers l) (IMAGE (f:B->B) Q)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN group_carrier(inertia_group(k,l) I (ring_of_integers l)
                               (IMAGE (f:B->B) Q))
          ==> (chi:(B->B)->complex) s = Cx(&1)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `k:B ring`; `l:B ring`;
                     `ring_of_integers l:B ring`; `chi:(B->B)->complex`;
                     `Q:B->bool`; `f:B->B`] b3a_inertia_conj_invariant) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING;
         GALOIS_GROUP_RING_OF_INTEGERS];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:B->B`; `k:B ring`; `l:B ring`; `q:B->bool`; `Q:B->bool`]
      NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `k:B ring`; `l:B ring`; `q:B->bool`;
                   `IMAGE (f:B->B) Q`]
                     NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
    SUBGOAL_THEN `inverse (group_inv (galois_group(k,l) I) (f:B->B)) = f`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`galois_group(k,l) (I:B->B)`; `f:B->B`] GROUP_INV_INV) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:B->B`; `k:B ring`; `l:B ring`; `Q:B->bool`;
                   `group_inv (galois_group(k,l) I) (f:B->B)`;
                   `ideal_norm (ring_of_integers k) (q:B->bool)`]
      b2a_conj_residue_pow_subset) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
      `frobenius_element (k,l) I (ring_of_integers l) (Q:B->bool)`) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; GROUP_INV_INV] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `l:B ring`; `q:B->bool`;
                   `ideal_norm (ring_of_integers k) (q:B->bool)`;
                   `IMAGE (f:B->B) Q`; `1`] b2a_frob_pow_coset_gen) THEN
    ASM_REWRITE_TAC[EXP_1] THEN
    DISCH_THEN(MP_TAC o SPEC
      `group_mul (galois_group(k,l) I) (f:B->B)
        (group_mul (galois_group(k,l) I)
          (frobenius_element (k,l) I (ring_of_integers l) Q)
          (group_inv (galois_group(k,l) I) f))` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `tu:B->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(tu:B->B) IN group_carrier(galois_group(k,l) I)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `k:B ring`; `l:B ring`;
                     `ring_of_integers l:B ring`; `IMAGE (f:B->B) Q`]
        (CONJUNCT1 INERTIA_GROUP)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; DECOMPOSITION_GROUP;
                        IN_ELIM_THM] THEN
        MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
        DISCH_THEN(fun th -> MP_TAC(ASSUME
         `(tu:B->B) IN group_carrier(inertia_group(k,l) I (ring_of_integers l)
                                       (IMAGE (f:B->B) Q))`) THEN
         REWRITE_TAC[th; IN_ELIM_THM] THEN SIMP_TAC[])];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_CHARACTER_HOM_CLAUSES) THEN
      STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `chi:(B->B)->complex`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW] THEN
    ASM_SIMP_TAC[COMPLEX_POW_1; COMPLEX_MUL_RID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B` o
      check (fun th -> is_forall(concl th) &&
             can (find_term ((=) `group_inv:(B->B)group->(B->B)->B->B`))
                 (concl th))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING) in
  let b2a_subfield_generated_sub_pow = prove
   (`!(l:B ring) e.
       ring_sub (subfield_generated l e) = ring_sub l /\
       ring_pow (subfield_generated l e) = ring_pow l`,
    REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_sub; SUBFIELD_GENERATED];
      GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow;
        SUBFIELD_GENERATED]]) in
  let b2a_residue_coset_empty = prove
   (`!(l:B ring) (e:B->bool) (p:num) (v:B->bool) (Q:B->bool) (j:num).
       number_field l /\ e subfield_of l /\ prime p /\
       prime_ideal (ring_of_integers(subfield_generated l e)) v /\
       ring_of_num (subfield_generated l e) p IN v /\
       prime_ideal (ring_of_integers l) Q /\
       {x | x IN ring_carrier(ring_of_integers(subfield_generated l e)) /\
            x IN Q} = v /\
       ~(residue_degree (integer_ring,ring_of_integers(subfield_generated l e))
           (ring_of_int(subfield_generated l e)) v divides j)
       ==> {g | g IN group_carrier(galois_group(subfield_generated l e,l) I) /\
                IMAGE g Q = Q /\
                !y. y IN ring_carrier(ring_of_integers l)
                    ==> ring_sub l (g y) (ring_pow l y (p EXP j)) IN Q} = {}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated l (e:B->bool)`; `p:num`; `v:B->bool`]
      NUMBER_FIELD_IDEAL_NORM_ABOVE_PRIME) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=)
      `(divides):num->num->bool`)) o
                                  concl)) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] b2a_quotient_pow_fixed_divides) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_of_integers(subfield_generated l (e:B->bool))`; `v:B->bool`;
      `p:num`] THEN
    ASM_REWRITE_TAC[GSYM ideal_norm] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier(ring_of_integers l) /\ (y:B) IN e`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:B) IN ring_carrier(ring_of_integers(subfield_generated l e))` THEN
      REWRITE_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED; IN_INTER] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B->B) y = y` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(g:B->B) IN group_carrier(galois_group(subfield_generated l e,l) I)`
         THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `y:B` o last o CONJUNCTS) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
      THEN
    EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_POW]; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS; b2a_subfield_generated_sub_pow] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`;
                   `ring_sub l y (ring_pow l (y:B) (p EXP j))`]
      IN_RING_IDEAL_NEG) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_NEG_SUB THEN
    MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN ASM_SMT_TAC[RING_POW]) in
  let b2a_residue_coset_char_sum = prove
   (`!(l:B ring) (e:B->bool) (chi:(B->B)->complex) (p:num) (v:B->bool)
      (Q:B->bool) (j:num).
       number_field l /\ e subfield_of l /\
       galois_extension(subfield_generated l e,l) I /\
       FINITE(group_carrier(galois_group(subfield_generated l e,l) I)) /\
       group_homomorphism(galois_group(subfield_generated l e,l) I,
                          unit_group complex_ring) chi /\
       prime p /\ prime_ideal (ring_of_integers(subfield_generated l e)) v /\
       ring_of_num (subfield_generated l e) p IN v /\
       prime_ideal (ring_of_integers l) Q /\
       {x | x IN ring_carrier(ring_of_integers(subfield_generated l e)) /\
            x IN Q} = v /\
       0 < j
       ==> vsum {g | g IN group_carrier(galois_group(subfield_generated l e,l)
         I) /\
                     IMAGE g Q = Q /\
                     !y. y IN ring_carrier(ring_of_integers l)
                         ==> ring_sub l (g y) (ring_pow l y (p EXP j)) IN Q}
                chi =
           (if residue_degree
             (integer_ring,ring_of_integers(subfield_generated l e))
            (ring_of_int(subfield_generated l e)) v divides j
            then artin_local_value (subfield_generated l e,l) I chi v pow
                   (j DIV residue_degree
                     (integer_ring,ring_of_integers(subfield_generated l e))
            (ring_of_int(subfield_generated l e)) v)
            else Cx(&0)) *
           Cx(&(CARD(group_carrier(inertia_group(subfield_generated l
             (e:B->bool),l) (I:B->B)
                   (ring_of_integers l) (Q:B->bool)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `residue_degree
      (integer_ring,ring_of_integers(subfield_generated l (e:B->bool)))
         (ring_of_int(subfield_generated l e)) (v:B->bool) divides j` THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`l:B ring`; `e:B->bool`; `p:num`; `v:B->bool`; `Q:B->bool`;
                     `j:num`] b2a_residue_coset_empty) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[VSUM_CLAUSES; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subfield_generated l (e:B->bool)`; `p:num`; `v:B->bool`]
      NUMBER_FIELD_IDEAL_NORM_ABOVE_PRIME) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:B->bool) SUBSET Q` ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `m:num` o GEN_REWRITE_RULE I [divides]) THEN
    SUBGOAL_THEN `~(residue_degree
      (integer_ring,ring_of_integers(subfield_generated l (e:B->bool)))
         (ring_of_int(subfield_generated l e)) (v:B->bool) = 0) /\ ~(m = 0)`
           STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `0 < (j:num)` THEN
      ASM_REWRITE_TAC[LT_NZ; MULT_EQ_0; DE_MORGAN_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT] THEN REWRITE_TAC[GSYM EXP_EXP] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (find_term ((=) `ideal_norm:(B)ring->(B->bool)->num`)) (concl th)))
        THEN
    MP_TAC(ISPECL [`subfield_generated l (e:B->bool)`; `l:B ring`; `v:B->bool`;
                   `ideal_norm (ring_of_integers(subfield_generated l e))
                      (v:B->bool)`; `Q:B->bool`; `m:num`]
      b2a_frob_pow_coset_gen) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l (e:B->bool)`; `l:B ring`;
                   `v:B->bool`; `Q:B->bool`]
                     NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_carrier(inertia_group(subfield_generated l
      (e:B->bool),l) (I:B->B)
                   (ring_of_integers l) (Q:B->bool)) subgroup_of
                     galois_group(subfield_generated l (e:B->bool),l)
                       (I:B->B)` ASSUME_TAC THENL
     [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(inertia_group(subfield_generated l
      (e:B->bool),l) (I:B->B)
                   (ring_of_integers l) (Q:B->bool)))` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; subgroup_of]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
      ASM_SMT_TAC[GROUP_MUL_LCANCEL; GROUP_POW; subgroup_of; SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_CHARACTER_HOM_CLAUSES) THEN
      STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (group_carrier(inertia_group(subfield_generated l (e:B->bool),l)
       (I:B->B)
                   (ring_of_integers l) (Q:B->bool)))
        (\tu. (chi:(B->B)->complex)
                (frobenius_element (subfield_generated l e,l) I
                   (ring_of_integers l) Q) pow m * chi tu)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `tu:B->B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `(tu:B->B) IN group_carrier(galois_group(subfield_generated
        l (e:B->bool),l) (I:B->B))` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ASM_SIMP_TAC[GROUP_POW]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
    MP_TAC(ISPECL [`galois_group(subfield_generated l (e:B->bool),l) (I:B->B)`;
                   `chi:(B->B)->complex`;
                     `group_carrier(inertia_group(subfield_generated l
                       (e:B->bool),l) (I:B->B)
                   (ring_of_integers l) (Q:B->bool))`] b3a_char_sum_subgroup)
                     THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[artin_local_value; artin_unramified_at; IMAGE_I] THEN
    SUBGOAL_THEN
     `?g. g IN group_carrier(galois_group(subfield_generated l (e:B->bool),l)
       (I:B->B)) /\
          (@Q'. prime_ideal (ring_of_integers l) Q' /\ (v:B->bool) SUBSET Q') =
          IMAGE (g:B->B) Q`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `subfield_generated l (e:B->bool)`; `l:B ring`;
                     `v:B->bool`; `Q:B->bool`] b3a_galois_orbit_primes_above)
                       THEN
      ASM_REWRITE_TAC[IMAGE_I] THEN
      DISCH_THEN(MP_TAC o SPEC
        `@Q'. prime_ideal (ring_of_integers l) Q' /\ (v:B->bool) SUBSET Q'` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN CONJ_TAC
        THENL
       [CONV_TAC SELECT_CONV THEN EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l (e:B->bool)`; `l:B ring`;
                   `ring_of_integers l:B ring`; `chi:(B->B)->complex`;
                   `Q:B->bool`; `g:B->B`] b3a_inertia_conj_invariant) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS]
       THEN
      ASM_SMT_TAC[PRIME_IMP_RING_IDEAL];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated l (e:B->bool)`; `l:B ring`;
                     `chi:(B->B)->complex`; `v:B->bool`; `Q:B->bool`; `g:B->B`]
        b2a_frob_char_conj) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_POW_ZERO;
        COMPLEX_MUL_LZERO]]) in
  prove
   (`!(F:B ring) (K:B ring) (G:(B->B)group) (H:(B->B)->bool)
     (chi:(B->B)->complex) (p:num) (P:B->bool) (j:num).
      number_field F /\
      galois_extension(subfield_generated F {},F) I /\
      G = galois_group(subfield_generated F {},F) I /\
      H subgroup_of G /\
      group_homomorphism(subgroup_generated G H,unit_group complex_ring) chi /\
      K = subring_generated F (fixed_field F H) /\
      prime p /\ prime_ideal (ring_of_integers F) P /\ ring_of_num F p IN P /\
      0 < j
      ==> inv(Cx(&(CARD(group_carrier
                     (inertia_group(subfield_generated F {},F) I
                        (ring_of_integers F) P))))) *
          vsum (group_carrier
                 (inertia_group(subfield_generated F {},F) I
                    (ring_of_integers F) P))
            (\tu. inv(Cx(&(CARD H))) *
                  vsum (group_carrier G)
                    (\x. if group_mul G (group_inv G x)
                              (group_mul G
                                (group_mul G
                                  (group_pow G
                                    (frobenius_element
                                      (subfield_generated F {},F) I
                                      (ring_of_integers F) P) j) tu) x) IN H
                         then chi(group_mul G (group_inv G x)
                                   (group_mul G
                                     (group_mul G
                                       (group_pow G
                                         (frobenius_element
                                           (subfield_generated F {},F) I
                                           (ring_of_integers F) P) j) tu) x))
                         else Cx(&0))) =
          vsum {v | prime_ideal (ring_of_integers K) v /\ ring_of_num K p IN v}
            (\v. if residue_degree (integer_ring,ring_of_integers K)
                      (ring_of_int K) v divides j
                 then Cx(&(residue_degree (integer_ring,ring_of_integers K)
                            (ring_of_int K) v)) *
                      artin_local_value (K,F) I chi v pow
                        (j DIV residue_degree (integer_ring,ring_of_integers K)
                                 (ring_of_int K) v)
                 else Cx(&0))`,
      X_GEN_TAC `l:B ring` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                     `l:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD)
                       THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `finite_extension(subfield_generated l (fixed_field l H),l) (I:B->B)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                       `l:B ring`; `fixed_field l (H:(B->B)->bool)`]
          FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `galois_extension(subfield_generated l (fixed_field l H),l) (I:B->B)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                       `l:B ring`; `fixed_field l (H:(B->B)->bool)`]
          GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `FINITE(H:(B->B)->bool)` ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier(galois_group(subfield_generated l {},l)
                      (I:B->B))` THEN
        CONJ_TAC THENL
         [ASM_MESON_TAC[FINITE_GALOIS_GROUP]; ASM_SMT_TAC[subgroup_of]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_homomorphism
         (galois_group(subfield_generated l (fixed_field l H),l) (I:B->B),
          unit_group complex_ring) (chi:(B->B)->complex)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `H:(B->B)->bool`]
          b3a_galois_group_fixed_subring) THEN
        ASM_SIMP_TAC[b3a_subring_eq_subfield_generated];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `H:(B->B)->bool`; `chi:(B->B)->complex`;
                     `p:num`; `P:B->bool`; `j:num`] b2a_lhs_frob_orbit_sum) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `subring_generated l (fixed_field l H) =
        subfield_generated l (fixed_field l (H:(B->B)->bool))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[b3a_subring_eq_subfield_generated]; ALL_TAC] THEN
      W(fun (asl,w) ->
         let ps = rand(rand(rand(rand(lhs w)))) in
         MP_TAC(ISPECL [`l:B ring`; `fixed_field l (H:(B->B)->bool)`; `p:num`;
                        `P:B->bool`; ps] b3a_primes_over_p_partition)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `FINITE {v | prime_ideal (ring_of_integers(subfield_generated l
         (fixed_field l (H:(B->B)->bool)))) v /\
                    ring_of_num (subfield_generated l (fixed_field l
                      (H:(B->B)->bool))) p IN v}`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`subfield_generated l (fixed_field l
         (H:(B->B)->bool))`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
        ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `v:B->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      SUBGOAL_THEN
       `CARD(H:(B->B)->bool) =
        CARD(group_carrier(galois_group(subfield_generated l (fixed_field l
          (H:(B->B)->bool)),l) (I:B->B)))`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `vsum {Q | prime_ideal (ring_of_integers l) Q /\
              {x | x IN ring_carrier(ring_of_integers(subfield_generated l
                (fixed_field l (H:(B->B)->bool)))) /\ x IN Q} = (v:B->bool)}
                  (\Q. vsum ({g | g IN
                    group_carrier(galois_group(subfield_generated l {},l) (I:B->B)) /\
                     IMAGE g Q = Q /\
                     !y. y IN ring_carrier(ring_of_integers l)
                         ==> ring_sub l (g y) (ring_pow l y (p EXP j)) IN Q}
                           INTER H) (chi:(B->B)->complex)) =
        (if residue_degree (integer_ring,ring_of_integers(subfield_generated l
          (fixed_field l (H:(B->B)->bool))))
                 (ring_of_int(subfield_generated l (fixed_field l
                   (H:(B->B)->bool)))) v divides j
             then artin_local_value (subfield_generated l (fixed_field l
               (H:(B->B)->bool)),l) I chi v pow (j DIV residue_degree
                 (integer_ring,ring_of_integers(subfield_generated l
                   (fixed_field l (H:(B->B)->bool))))
                 (ring_of_int(subfield_generated l (fixed_field l
                   (H:(B->B)->bool)))) v)
             else Cx(&0)) * vsum {Q | prime_ideal (ring_of_integers l) Q /\
              {x | x IN ring_carrier(ring_of_integers(subfield_generated l
                (fixed_field l (H:(B->B)->bool)))) /\ x IN Q} = (v:B->bool)}
                  (\Q.
                    Cx(&(CARD(group_carrier(inertia_group(subfield_generated l
                      (fixed_field l (H:(B->B)->bool)),l) (I:B->B)
                     (ring_of_integers l) Q)))))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `FINITE {Q | prime_ideal (ring_of_integers l) Q /\
              {x | x IN ring_carrier(ring_of_integers(subfield_generated l
                (fixed_field l (H:(B->B)->bool)))) /\ x IN Q} = (v:B->bool)}`
                  ASSUME_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `{Q | prime_ideal (ring_of_integers l) Q /\
                           ring_of_num l p IN (Q:B->bool)}` THEN
          CONJ_TAC THENL
           [ASM_SMT_TAC[NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q];
            REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `Q:B->bool` THEN
            STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN
             `ring_of_num (subfield_generated l (fixed_field l
               (H:(B->B)->bool))) p IN
              {x | x IN ring_carrier(ring_of_integers(subfield_generated l
                (fixed_field l (H:(B->B)->bool)))) /\ x IN (Q:B->bool)}`
            MP_TAC THENL
             [ASM_REWRITE_TAC[];
              REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM_SUBFIELD_GENERATED] THEN
              SIMP_TAC[]]];
          ALL_TAC] THEN
        ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `Q:B->bool` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN `{g | g IN group_carrier(galois_group(subfield_generated
          l {},l) (I:B->B)) /\
                     IMAGE g Q = Q /\
                     !y. y IN ring_carrier(ring_of_integers l)
                         ==> ring_sub l (g y) (ring_pow l y (p EXP j)) IN Q}
                           INTER H = {g | g IN
                             group_carrier(galois_group(subfield_generated l
                               (fixed_field l (H:(B->B)->bool)),l) (I:B->B)) /\
                     IMAGE g Q = Q /\
                     !y. y IN ring_carrier(ring_of_integers l)
                         ==> ring_sub l (g y) (ring_pow l y (p EXP j)) IN Q}`
                           SUBST1_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of])
            THEN
          SET_TAC[];
          MATCH_MP_TAC b2a_residue_coset_char_sum THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `fixed_field l (H:(B->B)->bool)`;
                     `\x:B->B. group_id(unit_group complex_ring)`;
                     `p:num`; `P:B->bool`; `v:B->bool`] b3a_fiber_term) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL]; ALL_TAC] THEN
      REWRITE_TAC[UNIT_GROUP; COMPLEX_RING_CLAUSES; BETA_THM; COMPLEX_MUL_RID]
        THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[COMPLEX_MUL_AC]);;

let ARTIN_LOCAL_VALUE_NORM_LE_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> norm(artin_local_value (k,l) h psi P) <= &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[artin_local_value] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_NORM_0; REAL_POS] THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q = @Q. prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) P SUBSET Q`
     THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) P SUBSET Q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `f = frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_SIMP_TAC[NUMBER_FIELD_TOWER_LAW];
    ALL_TAC] THEN
  ABBREV_TAC `n = CARD(group_carrier(galois_group(k,l) (h:A->B)))` THEN
  SUBGOAL_THEN `(psi:(B->B)->complex) f pow n = Cx(&1)` MP_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `psi:(B->B)->complex`]
      COMPLEX_CHARACTER_HOM_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:B->B`; `n:num`] o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_pow (galois_group(k,l) (h:A->B)) f n =
      group_id(galois_group(k,l) h)`
    SUBST1_TAC THENL
     [EXPAND_TAC "n" THEN
      ASM_SIMP_TAC[GROUP_POW_EQ_ID; GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER];
      ALL_TAC] THEN
    UNDISCH_TAC
     `group_homomorphism(galois_group(k,l) (h:A->B),unit_group complex_ring)
                        (psi:(B->B)->complex)` THEN
    SIMP_TAC[group_homomorphism; UNIT_GROUP; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  ASM_REWRITE_TAC[REAL_POW_EQ_1] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REAL_ARITH_TAC);;

let ARTIN_IDEAL_VALUE_NORM_LE_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) J.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        ring_ideal (ring_of_integers k) J /\ ~(J = {ring_0 k})
        ==> norm(artin_ideal_value (k,l) h psi J) <= &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[artin_ideal_value] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `J:A->bool`]
    DEDEKIND_IDEAL_FACTORIZATION) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[NORM_CPRODUCT] THEN MATCH_MP_TAC PRODUCT_LE_1 THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_POW] THEN
  MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC ARTIN_LOCAL_VALUE_NORM_LE_1 THEN ASM_REWRITE_TAC[]);;

let REAL_INFSUM_TAIL_TENDSTO_0 = prove
 (`!g:num->real.
        real_summable (from 1) g
        ==> ((\n. real_infsum (from (n + 1)) g) ---> &0) sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_SUMS_INFSUM]) THEN
  ABBREV_TAC `L = real_infsum (from 1) (g:num->real)` THEN DISCH_TAC THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\n. L - sum(1..n) (g:num->real)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
    MP_TAC(ISPECL [`g:num->real`; `L:real`; `1`; `n + 1`]
      REAL_SUMS_OFFSET) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(n + 1) - 1 = n`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    SUBST1_TAC(REAL_ARITH `&0 = (L:real) - L`) THEN
    MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN
    ASM_REWRITE_TAC[GSYM REAL_SERIES_FROM]]);;

let ARTIN_ABELIAN_EULER_PRODUCT_BOUND =
  let b2a_twisted_finite_euler_product = prove
   (`!r t E s (w:(A->bool)->complex).
          dedekind_domain r /\ FINITE t /\
          (!P. P IN t ==> prime_ideal r P /\ ~(P = {ring_0 r}) /\
                          FINITE(ring_carrier(quotient_ring r P))) /\
          (!e. w(ideal_product r t (\P. ideal_pow r P (e P))) =
               cproduct t (\P. w P pow e P))
          ==> cproduct t (\P. vsum(0..E)
                   (\i. (w P * inv(Cx(&(ideal_norm r P)) cpow s)) pow i)) =
              vsum (IMAGE (\e. ideal_product r t (\P. ideal_pow r P (e P)))
                          {e | (!P. P IN t ==> e P <= E) /\
                               (!P. ~(P IN t) ==> e P = 0)})
                   (\j:A->bool. w j * inv(Cx(&(ideal_norm r j)) cpow s))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_VSUM_POW] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{e:(A->bool)->num | (!P. P IN t ==> e P IN 0..E) /\
                                        (!P. ~(P IN t) ==> e P = 0)}` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
          REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN MESON_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`e:(A->bool)->num`; `f:(A->bool)->num`] THEN
      STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
      ASM_CASES_TAC `(P:A->bool) IN t` THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `t:(A->bool)->bool`; `e:(A->bool)->num`]
        DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
      MP_TAC(ISPECL [`r:A ring`; `t:(A->bool)->bool`; `f:(A->bool)->num`]
        DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN ASM_SIMP_TAC[] THEN
      ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:(A->bool)->num` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:(A->bool)->bool`; `e:(A->bool)->num`]
      DEDEKIND_IDEAL_NORM_PRIME_POWERS) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[CPOW_NPRODUCT; CPOW_NUM_EXP; GSYM CPRODUCT_INV;
                 GSYM CPRODUCT_MUL] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[COMPLEX_POW_INV;
      COMPLEX_POW_MUL]) in
  let b2a_twisted_euler_product_bound = prove
   (`!k:A ring (w:(A->bool)->complex) s n t.
          number_field k /\ &1 < Re s /\
          (!j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})
               ==> norm(w j) <= &1) /\
          (!e. w(ideal_product (ring_of_integers k) t
                   (\P. ideal_pow (ring_of_integers k) P (e P))) =
               cproduct t (\P. w P pow e P)) /\
          FINITE t /\
          (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k})) /\
          (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ideal_norm (ring_of_integers k) P <= n ==> P IN t)
          ==> norm(cproduct t
                     (\P. inv(Cx(&1) -
                              w P * inv(Cx(&(ideal_norm (ring_of_integers k) P))
                                        cpow s))) -
                   infsum (from 1)
                     (\m. vsum {j | ring_ideal (ring_of_integers k) j /\
                                    ~(j = {ring_0 k}) /\
                                    ideal_norm (ring_of_integers k) j = m} w /
                          Cx(&m) cpow s))
              <= real_infsum (from (n + 1))
                   (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                                    ~(j = {ring_0 k}) /\
                                    ideal_norm (ring_of_integers k) j = m}) /
                        &m rpow Re s)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    ABBREV_TAC
     `g = \m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                          ~(j = {ring_0 k}) /\
                          ideal_norm (ring_of_integers k) (j:A->bool) = m}) /
              &m rpow Re s` THEN
    ABBREV_TAC
     `a = \m. CARD {j | ring_ideal (ring_of_integers k) j /\
                        ~(j = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
    ABBREV_TAC
     `c = \m. vsum {j | ring_ideal (ring_of_integers k) j /\
                        ~(j = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) (j:A->bool) = m}
                   (w:(A->bool)->complex)` THEN
    SUBGOAL_THEN
     `!m. vsum {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                    ideal_norm (ring_of_integers k) (j:A->bool) = m}
               (w:(A->bool)->complex) = (c:num->complex) m`
     (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "c" THEN REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. P IN t
          ==> FINITE(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
              2 <= ideal_norm (ring_of_integers k) (P:A->bool)`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k})`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT; PRIME_IMP_RING_IDEAL];
        DISCH_TAC THEN REWRITE_TAC[ARITH_RULE `2 <= n <=> 1 < (n:num)`] THEN
        MATCH_MP_TAC IDEAL_NORM_GT_1 THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
        ASM_SMT_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL_ALT; prime_ideal;
                      proper_ideal]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. P IN t
          ==> norm((w:(A->bool)->complex) P *
                   inv(Cx(&(ideal_norm (ring_of_integers k) (P:A->bool)))
                       cpow s)) < &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL]
       THEN
      TRANS_TAC REAL_LET_TRANS
       `norm(inv(Cx(&(ideal_norm (ring_of_integers k) (P:A->bool))) cpow s))`
         THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `x * y <= &1 * y ==> x * y <= y:real`) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[PRIME_IMP_RING_IDEAL];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_INV] THEN MATCH_MP_TAC REAL_INV_LT_1 THEN
      SUBGOAL_THEN `2 <= ideal_norm (ring_of_integers k) (P:A->bool)`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; REAL_OF_NUM_LT;
                   ARITH_RULE `2 <= n ==> 0 < (n:num)`] THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      MATCH_MP_TAC RPOW_LT_1 THEN
      REWRITE_TAC[REAL_OF_NUM_LT] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `real_summable (from 1) g /\ !m. &0 <= (g:num->real) m`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IDEAL_DIRICHLET_SUMMABLE] THEN
      GEN_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
      SIMP_TAC[REAL_POS; RPOW_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `summable (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUMMABLE_COMPARISON THEN EXISTS_TAC `g:num->real` THEN
      ASM_REWRITE_TAC[GSYM REAL_SUMMABLE] THEN EXISTS_TAC `1:num` THEN
      REWRITE_TAC[IN_FROM; GE] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      MAP_EVERY EXPAND_TAC ["c"; "g"] THEN REWRITE_TAC[COMPLEX_NORM_DIV] THEN
      ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1] THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; real_div] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y * &1 ==> x <= y:real`) THEN
      MATCH_MP_TAC VSUM_NORM_BOUND THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
               ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
        ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE_REFL];
        ASM_SIMP_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!E. n <= E
          ==> norm(cproduct t (\P. vsum(0..E)
                     (\i. ((w:(A->bool)->complex) P *
                           inv(Cx(&(ideal_norm (ring_of_integers k)
                                     (P:A->bool))) cpow s)) pow i)) -
                   infsum (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s))
              <= real_infsum (from (n + 1)) g`
    ASSUME_TAC THENL
     [X_GEN_TAC `E:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:(A->bool)->bool`;
                     `E:num`; `s:complex`; `w:(A->bool)->complex`]
        b2a_twisted_finite_euler_product) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_OF_INTEGERS]; DISCH_THEN SUBST1_TAC] THEN
      ABBREV_TAC
       `EF = {e | (!P. P IN t ==> e P <= E) /\
                 (!P:A->bool. ~(P IN t) ==> e P = 0)}` THEN
      ABBREV_TAC
       `IM = IMAGE (\e. ideal_product (ring_of_integers k) t
                         (\P:A->bool. ideal_pow (ring_of_integers k) P (e P)))
                   EF` THEN
      SUBGOAL_THEN `FINITE(EF:((A->bool)->num)->bool)` ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{e:(A->bool)->num | (!P. P IN t ==> e P IN 0..E) /\
                                        (!P. ~(P IN t) ==> e P = 0)}` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
          EXPAND_TAC "EF" THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN MESON_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `FINITE(IM:(A->bool)->bool) /\
        !j. j IN IM
            ==> ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                FINITE(ring_carrier(quotient_ring (ring_of_integers k) j)) /\
                1 <= ideal_norm (ring_of_integers k) j`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "IM" THEN ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `e:(A->bool)->num` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:(A->bool)->bool`;
                       `e:(A->bool)->num`]
          DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_OF_INTEGERS];
          REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT];
          REWRITE_TAC[IDEAL_NORM_POS]];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o
        ISPEC `ideal_norm (ring_of_integers k):(A->bool)->num` o
        MATCH_MP UPPER_BOUND_FINITE_SET) THEN
      DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
      ABBREV_TAC
       `b = \m. CARD {j | j IN IM /\
                          ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
      SUBGOAL_THEN
       `!m. m <= n
            ==> {j | j IN IM /\ ideal_norm (ring_of_integers k) j = m} =
                {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                     ideal_norm (ring_of_integers k) (j:A->bool) = m}`
      ASSUME_TAC THENL
       [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
          X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`k:A ring`; `n:num`; `E:num`; `j:A->bool`]
            NUMBER_FIELD_IDEAL_PRIME_POWER_PRODUCT) THEN
          ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
          DISCH_THEN(X_CHOOSE_THEN `e:(A->bool)->num` STRIP_ASSUME_TAC) THEN
          EXPAND_TAC "IM" THEN REWRITE_TAC[IN_IMAGE] THEN
          EXISTS_TAC `e:(A->bool)->num` THEN
          RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN CONJ_TAC THENL
           [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
            MATCH_MP_TAC IDEAL_PRODUCT_SUPERSET THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THENL
             [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
              ASM_SMT_TAC[RING_IDEAL_IDEAL_POW; PRIME_IMP_RING_IDEAL];
              REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
              SUBGOAL_THEN `(e:(A->bool)->num) i = 0` SUBST1_TAC THENL
               [ASM_SMT_TAC[]; REWRITE_TAC[IDEAL_POW_0]]];
            EXPAND_TAC "EF" THEN REWRITE_TAC[IN_ELIM_THM] THEN
            CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN
            ASM_CASES_TAC
             `prime_ideal (ring_of_integers k) (P:A->bool) /\
              ~(P = {ring_0 k}) /\ ideal_norm (ring_of_integers k) P <= n` THEN
            ASM_SIMP_TAC[LE_0]]];
        ALL_TAC] THEN
      SUBGOAL_THEN `!m. (b:num->num) m <= (a:num->num) m` ASSUME_TAC THENL
       [X_GEN_TAC `m:num` THEN MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
          MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC
           `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                 ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
          ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE_REFL]];
        ALL_TAC] THEN
      SUBGOAL_THEN `!m. m <= n ==> (b:num->num) m = (a:num->num) m`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!m. 1 <= m
            ==> norm(vsum {j | j IN IM /\
                               ideal_norm (ring_of_integers k) (j:A->bool) = m}
                       (\j. (w:(A->bool)->complex) j * inv(Cx(&m) cpow s)) -
                     (c:num->complex) m / Cx(&m) cpow s)
                <= (&((a:num->num) m) - &((b:num->num) m)) / &m rpow Re s`
      ASSUME_TAC THENL
       [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `FINITE {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) (j:A->bool) = m}`
        ASSUME_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC
           `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                 ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
          ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE_REFL];
          ALL_TAC] THEN
        ABBREV_TAC
         `F1 = {j | j IN IM /\
                    ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
        ABBREV_TAC
         `F0 = {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                    ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
        SUBGOAL_THEN `FINITE(F0:(A->bool)->bool) /\ F1 SUBSET F0`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [ASM_SMT_TAC[];
            MAP_EVERY EXPAND_TAC ["F0"; "F1"] THEN
            REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
          ALL_TAC] THEN
        SUBGOAL_THEN `FINITE(F1:(A->bool)->bool)` ASSUME_TAC THENL
         [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(c:num->complex) m = vsum F0 (w:(A->bool)->complex) /\
          (a:num->num) m = CARD(F0:(A->bool)->bool) /\
          (b:num->num) m = CARD(F1:(A->bool)->bool)`
        (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
         [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"; "F0"; "F1"] THEN REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[VSUM_COMPLEX_RMUL] THEN
        REWRITE_TAC[complex_div; GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL;
                    COMPLEX_NORM_INV] THEN
        ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1] THEN
        REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; real_div] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS] THEN
        ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_SIMP_TAC[GSYM VSUM_DIFF] THEN
        ASM_SIMP_TAC[REAL_OF_NUM_SUB; CARD_SUBSET] THEN
        ASM_SIMP_TAC[GSYM CARD_DIFF] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= y * &1 ==> x <= y:real`) THEN
        MATCH_MP_TAC VSUM_NORM_BOUND THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
        EXPAND_TAC "F0" THEN REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
      EXISTS_TAC
       `\N. vsum (IM:(A->bool)->bool)
              (\j. (w:(A->bool)->complex) j *
                   inv(Cx(&(ideal_norm (ring_of_integers k) j)) cpow s)) -
            vsum(1..N) (\m. (c:num->complex) m / Cx(&m) cpow s)` THEN
      REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
        UNDISCH_TAC
         `summable (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s)` THEN
        REWRITE_TAC[GSYM SUMS_INFSUM; sums; FROM_INTER_NUMSEG];
        ALL_TAC] THEN
      EXISTS_TAC `M + n:num` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ideal_norm (ring_of_integers k):(A->bool)->num`;
                     `\j. (w:(A->bool)->complex) j *
                          inv(Cx(&(ideal_norm (ring_of_integers k) j)) cpow s)`;
                     `IM:(A->bool)->bool`; `1..N`] VSUM_GROUP) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
        X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        TRANS_TAC LE_TRANS `M:num` THEN CONJ_TAC THENL
         [ASM_SMT_TAC[]; ASM_ARITH_TAC];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_NORM o lhand o snd) THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN
      MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z:real`) THEN
      TRANS_TAC REAL_LE_TRANS
       `sum(1..N) (\m. (&((a:num->num) m) - &((b:num->num) m)) /
                       &m rpow Re s)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `N:num = n + (N - n)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[SUM_ADD_SPLIT; ARITH_RULE `1 <= (n:num) + 1`] THEN
      SUBGOAL_THEN
       `sum(1..n) (\m. (&((a:num->num) m) - &((b:num->num) m)) /
                       &m rpow Re s) = &0`
      SUBST1_TAC THENL
       [MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
        ASM_SIMP_TAC[REAL_SUB_REFL; real_div; REAL_MUL_LZERO];
        REWRITE_TAC[REAL_ADD_LID]] THEN
      TRANS_TAC REAL_LE_TRANS `sum(n + 1..n + (N - n)) (g:num->real)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
        EXPAND_TAC "g" THEN REWRITE_TAC[real_div] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS] THEN
        EXPAND_TAC "a" THEN REWRITE_TAC[] THEN
        REWRITE_TAC[REAL_ARITH `(x:real) - y <= x <=> &0 <= y`; REAL_POS];
        MP_TAC(ISPECL [`g:num->real`; `from (n + 1)`; `n + (N - n):num`]
          REAL_PARTIAL_SUMS_LE_INFSUM) THEN
        REWRITE_TAC[FROM_INTER_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[REAL_SUMMABLE_FROM_ELSEWHERE_EQ]];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC
     `\E. cproduct t (\P. vsum(0..E)
            (\i. ((w:(A->bool)->complex) P *
                  inv(Cx(&(ideal_norm (ring_of_integers k) (P:A->bool)))
                      cpow s)) pow i)) -
          infsum (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s)` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
    MATCH_MP_TAC LIM_CPRODUCT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `0:num` o MATCH_MP SUMS_GP) THEN
    REWRITE_TAC[sums; FROM_0; INTER_UNIV; complex_pow] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LID]) in
  let b2a_valuation_weight_prime_powers = prove
   (`!r t (e:(A->bool)->num) (c:(A->bool)->complex).
          dedekind_domain r /\ FINITE t /\
          (!P. P IN t ==> prime_ideal r P /\ ~(P = {ring_0 r}))
          ==> cproduct {Q | prime_ideal r Q /\ ~(Q = {ring_0 r}) /\
                            ideal_product r t (\P. ideal_pow r P (e P))
                            SUBSET Q}
                (\Q. c Q pow ideal_valuation r Q
                               (ideal_product r t (\P. ideal_pow r P (e P)))) =
              cproduct t (\P. c P pow e P)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `t:(A->bool)->bool`; `e:(A->bool)->num`]
      DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `J = ideal_product r t (\P:A->bool. ideal_pow r P (e P))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `{Q | prime_ideal r Q /\ ~(Q = {ring_0 r}) /\ J SUBSET Q} =
      {P:A->bool | P IN t /\ ~(e P = 0)}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `Q:A->bool` THEN
      ASM_CASES_TAC `prime_ideal r (Q:A->bool) /\ ~(Q = {ring_0 r})` THENL
       [MP_TAC(ISPECL [`r:A ring`; `Q:A->bool`; `J:A->bool`]
          IDEAL_VALUATION_EQ_0) THEN
        ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `cproduct {P:A->bool | P IN t /\ ~(e P = 0)} (\P. c P pow e P)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `prime_ideal r (P:A->bool) /\ ~(P = {ring_0 r})`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CPRODUCT_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(e:(A->bool)->num) P = 0` SUBST1_TAC THENL
       [ASM_MESON_TAC[]; REWRITE_TAC[complex_pow]]]) in
  let b2a_artin_ideal_value_prime_powers = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) t
      (e:(A->bool)->num).
          number_field k /\ FINITE t /\
          (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k}))
          ==> artin_ideal_value (k,l) h psi
                (ideal_product (ring_of_integers k) t
                   (\P. ideal_pow (ring_of_integers k) P (e P))) =
              cproduct t (\P. artin_local_value (k,l) h psi P pow e P)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[artin_ideal_value] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:(A->bool)->bool`;
                   `e:(A->bool)->num`;
                   `artin_local_value (k,l) (h:A->B) psi`]
      b2a_valuation_weight_prime_powers) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]) in
  let b2a_artin_ideal_value_prime = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
          number_field k /\ prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0 k})
          ==> artin_ideal_value (k,l) h psi P =
              artin_local_value (k,l) h psi P`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `psi:(B->B)->complex`;
                   `{P:A->bool}`; `\Q:A->bool. 1`]
      b2a_artin_ideal_value_prime_powers) THEN
    ASM_SIMP_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY; CPRODUCT_SING;
                 IDEAL_PRODUCT_SING; IDEAL_POW_1; PRIME_IMP_RING_IDEAL;
                 COMPLEX_POW_1]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) s n t.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\
          group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
          &1 < Re s /\ FINITE t /\
          (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k})) /\
          (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ideal_norm (ring_of_integers k) P <= n ==> P IN t)
          ==> norm(cproduct t
                     (\P. inv(Cx(&1) -
                              artin_local_value (k,l) h psi P *
                              inv(Cx(&(ideal_norm (ring_of_integers k) P))
                                  cpow s))) -
                   artin_abelian_lseries (k,l) h psi s)
              <= real_infsum (from (n + 1))
                   (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                                    ~(j = {ring_0 k}) /\
                                    ideal_norm (ring_of_integers k) j = m}) /
                        &m rpow Re s)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `artin_ideal_value (k,l) (h:A->B) psi`;
                   `s:complex`; `n:num`; `t:(A->bool)->bool`]
      b2a_twisted_euler_product_bound) THEN
    ASM_SIMP_TAC[ARTIN_IDEAL_VALUE_NORM_LE_1;
                 b2a_artin_ideal_value_prime_powers] THEN
    ANTS_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
      ASM_SIMP_TAC[b2a_artin_ideal_value_prime];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `(x:real) = y ==> x <= b ==> y <= b`) THEN
    AP_TERM_TAC THEN BINOP_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[b2a_artin_ideal_value_prime];
      REWRITE_TAC[artin_abelian_lseries; artin_abelian_coeff] THEN
      AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[CPOW_0; complex_div; COMPLEX_INV_0; COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* For Re s > 1 the L-series of a character psi of Gal(l/k) is the product   *)
(* over the rational primes p of the inverse of the product, over the primes *)
(* v of k above p, of 1 - psi(v) (p^-s)^f(v). The product is stated as the   *)
(* convergence of the net of finite partial products: for every e > 0 a      *)
(* finite set t0 of primes such that every finite set t of primes containing *)
(* t0 gives a partial product within e.                                      *)
(* ------------------------------------------------------------------------- *)

let ARTIN_ABELIAN_LSERIES_EULER_PRODUCT_PRIMES =
  let b2a_cproduct_unions_image = prove
   (`!(fb:B->A->bool) (g:A->complex) t.
          FINITE t /\ (!p. p IN t ==> FINITE(fb p)) /\
          (!p q. p IN t /\ q IN t /\ ~(p = q) ==> DISJOINT (fb p) (fb q))
          ==> cproduct t (\p. cproduct (fb p) g) =
              cproduct (UNIONS (IMAGE fb t)) g`,
    GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CPRODUCT_CLAUSES; IMAGE_CLAUSES; UNIONS_0]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `u:B->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT] THEN STRIP_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES; IMAGE_CLAUSES; UNIONS_INSERT] THEN
    SUBGOAL_THEN `FINITE(UNIONS (IMAGE (fb:B->A->bool) u))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `DISJOINT ((fb:B->A->bool) x) (UNIONS (IMAGE fb u))`
    ASSUME_TAC THENL
     [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_UNIONS; IN_IMAGE;
                  NOT_IN_EMPTY] THEN
      X_GEN_TAC `a:A` THEN
      REWRITE_TAC[TAUT `~(p /\ q) <=> p ==> ~q`] THEN DISCH_TAC THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `b:A->bool` THEN
      REWRITE_TAC[TAUT `~(p /\ q) <=> p ==> ~q`] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `q:B`]) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_UNION] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) (s:complex).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\
      group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
      &1 < Re s
      ==> !e. &0 < e
              ==> ?t0. FINITE t0 /\ t0 SUBSET {p | prime p} /\
                       !t. FINITE t /\ t0 SUBSET t /\ t SUBSET {p | prime p}
                           ==> norm(cproduct t
                                     (\p. inv(cproduct
                                        {v | prime_ideal (ring_of_integers k)
                                          v /\
                                             ~(v = {ring_0 k}) /\
                                             ring_of_num k p IN v}
                                        (\v. Cx(&1) -
                                             artin_local_value (k,l) h psi v *
                                             inv(Cx(&p) cpow s) pow
                                             residue_degree
                                               (integer_ring,ring_of_integers k)
                                               (ring_of_int k) v))) -
                                    artin_abelian_lseries (k,l) h psi s) < e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `(\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                           ~(j = {ring_0 k}) /\
                           ideal_norm (ring_of_integers k) (j:A->bool) = m}) /
               &m rpow Re s)` REAL_INFSUM_TAIL_TENDSTO_0) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IDEAL_DIRICHLET_SUMMABLE; REALLIM_SEQUENTIALLY;
                 REAL_SUB_RZERO] THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (MP_TAC o SPEC `n:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    EXISTS_TAC `{p | prime p /\ p <= n}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p <= n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LE] THEN SET_TAC[];
      SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!p. p IN t ==> prime p` ASSUME_TAC THENL
     [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `p:num` o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!p. prime p /\ p <= n ==> p IN t` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. prime p ==> FINITE {v | prime_ideal (ring_of_integers k) v /\ ~(v =
       {ring_0 k}) /\
                   ring_of_num k p IN (v:A->bool)}`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{P | prime_ideal (ring_of_integers k) P /\
             ring_of_num k p IN (P:A->bool)}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cproduct t
        (\p. inv(cproduct
           {v | prime_ideal (ring_of_integers k) v /\
                ~(v = {ring_0 k}) /\
                ring_of_num k p IN v}
           (\v. Cx(&1) -
                artin_local_value (k,l) h psi v *
                inv(Cx(&p) cpow s) pow
                residue_degree
                  (integer_ring,ring_of_integers k)
                  (ring_of_int k) v))) =
      cproduct (UNIONS (IMAGE (\p. {v | prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
                   ring_of_num k p IN (v:A->bool)}) t))
        (\v. inv(Cx(&1) - artin_local_value (k,l) (h:A->B) psi v *
                    inv(Cx(&(ideal_norm (ring_of_integers k) v)) cpow s)))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `cproduct t (\p. cproduct ((\p. {v | prime_ideal (ring_of_integers k) v
         /\ ~(v = {ring_0 k}) /\
                   ring_of_num k p IN (v:A->bool)}) p)
          (\v. inv(Cx(&1) - artin_local_value (k,l) (h:A->B) psi v *
                    inv(Cx(&(ideal_norm (ring_of_integers k) v)) cpow s))))`
                      THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN `prime p` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GSYM CPRODUCT_INV] THEN
        MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `v:A->bool` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`]
          NUMBER_FIELD_IDEAL_NORM_ABOVE_PRIME) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[CPOW_NUM_EXP; COMPLEX_POW_INV];
        MATCH_MP_TAC b2a_cproduct_unions_image THEN
        ASM_SIMP_TAC[] THEN
        MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN STRIP_TAC THEN
        REWRITE_TAC[SET_RULE
         `DISJOINT (s:(A->bool)->bool) t <=> !x. x IN s ==> ~(x IN t)`] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `v:A->bool` THEN REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
          RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
        ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(MP_TAC o SPECL [`p:num`; `q:num`] o CONJUNCT2) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `real_infsum (from (n + 1)) (\m. &(CARD {j | ring_ideal
      (ring_of_integers k) j /\
                           ~(j = {ring_0 k}) /\
                           ideal_norm (ring_of_integers k) (j:A->bool) = m}) /
               &m rpow Re s)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(REAL_ARITH `abs(b:real) < e ==> b < e`) THEN
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC ARTIN_ABELIAN_EULER_PRODUCT_BOUND THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
      X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `(<=):num->num->bool`)) (concl th) &&
      can (find_term ((=) `(IN):num->(num->bool)->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 <= ideal_norm (ring_of_integers k) (P:A->bool)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `P:A->bool`]
      NUMBER_FIELD_IDEAL_NORM_ABOVE_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `2 <= ideal_norm (ring_of_integers k) (P:A->bool)` THEN
    UNDISCH_TAC `ideal_norm (ring_of_integers k) (P:A->bool) <= n` THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`residue_degree (integer_ring,ring_of_integers k)
                (ring_of_int k) (P:A->bool)`,`f:num`) THEN
    GEN_TAC THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `p EXP f` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `f = 0` THENL
     [UNDISCH_TAC `2 <= p EXP f` THEN ASM_REWRITE_TAC[EXP] THEN ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN REWRITE_TAC[LE_EXP] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For Re s > 1 the L-series of a character psi of Gal(l/k) converges        *)
(* absolutely, it is nonzero, and it is the product of the Euler factors     *)
(* over the nonzero primes of k. Summability is stated as real_summable of   *)
(* the norms (unconditional summability is absolute summability in a         *)
(* finite-dimensional space); the product is stated as the net of finite     *)
(* partial products, as in the previous theorem.                             *)
(* ------------------------------------------------------------------------- *)

let ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT =
  let b2a_zeta_partial_product_le = prove
   (`!k:A ring s t.
          number_field k /\ &1 < s /\ FINITE t /\
          (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k}))
          ==> product t (\P. inv(&1 - inv(&(ideal_norm (ring_of_integers k) P)
                                          rpow s)))
              <= Re(dedekind_zeta k (Cx s))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:real`] DEDEKIND_ZETA_EULER_PRODUCT_REAL) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `f = \P. inv(&1 - inv(&(ideal_norm (ring_of_integers (k:A ring)) P)
                           rpow s))` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> &1 <= (f:(A->bool)->real) P`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
        NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      SPEC_TAC(`ideal_norm (ring_of_integers (k:A ring)) P`,`m:num`) THEN
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`&m:real`; `s:real`] RPOW_LT_1) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      DISCH_TAC THEN MATCH_MP_TAC REAL_INV_1_LE THEN
      MP_TAC(ISPEC `&m rpow s` REAL_INV_LT_1) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < inv(&m rpow s)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u v. FINITE v /\ u SUBSET v /\
            (!P. P IN v ==> prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0 k}))
            ==> product u (f:(A->bool)->real) <= product v f`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `v:(A->bool)->bool = u UNION (v DIFF u)` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`f:(A->bool)->real`; `u:(A->bool)->bool`;
                     `v DIFF u:(A->bool)->bool`] PRODUCT_UNION) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_SMT_TAC[FINITE_SUBSET]; ASM_SIMP_TAC[FINITE_DIFF]; SET_TAC[]];
        DISCH_THEN SUBST1_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_POS_LE THEN
        CONJ_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
        X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `&1 <= (x:real) ==> &0 <= x`) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `product (v DIFF u) (\P:A->bool. &1)` THEN
        CONJ_TAC THENL [REWRITE_TAC[PRODUCT_ONE; REAL_LE_REFL]; ALL_TAC] THEN
        MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF] THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POS] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?n. !P:A->bool. P IN t ==> ideal_norm (ring_of_integers k) P
      <= n`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `IMAGE (ideal_norm (ring_of_integers (k:A ring))) t`
        num_FINITE) THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. FINITE {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) (P:A->bool) <= m}`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
       `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `product {P | prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\
                   ideal_norm (ring_of_integers k) (P:A->bool) <= n} f` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
        SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
    EXISTS_TAC
     `\m. product {P | prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k}) /\
                       ideal_norm (ring_of_integers k) (P:A->bool) <= m} f` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `n:num` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ASSUME `n:num <= m`) THEN MESON_TAC[LE_TRANS]; SIMP_TAC[]]) in
  let b2a_artin_partial_product_norm_ge = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) s t.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\
          group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
          &1 < Re s /\ FINITE t /\
          (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k}))
          ==> inv(Re(dedekind_zeta k (Cx(Re s)))) <=
              norm(cproduct t
                     (\P. inv(Cx(&1) -
                              artin_local_value (k,l) h psi P *
                              inv(Cx(&(ideal_norm (ring_of_integers k) P))
                                  cpow s))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!a y. &0 <= y /\ y < &1 /\ &1 - y <= a /\ a <= &1 + y
            ==> &1 - y <= inv a`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `&0 < (a:real)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 - (y:real)) * (&1 + y)`
        THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `y:real` REAL_LE_SQUARE) THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. P IN t
          ==> &0 <= inv(&(ideal_norm (ring_of_integers k) P) rpow Re s) /\
              inv(&(ideal_norm (ring_of_integers k) P) rpow Re s) < &1 /\
              &1 - inv(&(ideal_norm (ring_of_integers k) P) rpow Re s) <=
              norm(inv(Cx(&1) -
                       artin_local_value (k,l) (h:A->B) psi P *
                       inv(Cx(&(ideal_norm (ring_of_integers k) P)) cpow s)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
        NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `psi:(B->B)->complex`; `P:A->bool`]
        ARTIN_LOCAL_VALUE_NORM_LE_1) THEN
      ASM_SIMP_TAC[] THEN
      SPEC_TAC(`artin_local_value (k,l) (h:A->B) psi P`,`c:complex`) THEN
      SPEC_TAC(`ideal_norm (ring_of_integers (k:A ring)) P`,`m:num`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `norm(inv(Cx(&m) cpow s)) = inv(&m rpow Re s)`
      ASSUME_TAC THENL
       [REWRITE_TAC[COMPLEX_NORM_INV] THEN AP_TERM_TAC THEN
        MP_TAC(ISPECL [`Cx(&m)`; `s:complex`] NORM_CPOW) THEN
        REWRITE_TAC[REAL_CX; RE_CX; COMPLEX_NORM_CX; REAL_ABS_NUM;
                    REAL_OF_NUM_LT] THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`&m:real`; `Re s`] RPOW_LT_1) THEN ANTS_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
        DISCH_TAC] THEN
      SUBGOAL_THEN `&0 < inv(&m rpow Re s) /\ inv(&m rpow Re s) < &1`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      ABBREV_TAC `y = inv(&m rpow Re s)` THEN
      ABBREV_TAC `z = c * inv(Cx(&m) cpow s)` THEN
      SUBGOAL_THEN `norm(z:complex) <= y` ASSUME_TAC THENL
       [EXPAND_TAC "z" THEN ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_INV] THEN
      FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MP_TAC(NORM_ARITH
       `norm(Cx(&1) - z) <= norm(Cx(&1)) + norm(z:complex) /\
        norm(Cx(&1)) - norm z <= norm(Cx(&1) - z)`) THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CPRODUCT] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `product t (\P. &1 - inv(&(ideal_norm (ring_of_integers (k:A ring)) P)
                              rpow Re s))` THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[REAL_SUB_LE;
        REAL_LT_IMP_LE]] THEN
    MP_TAC(ISPECL [`k:A ring`; `Re s`; `t:(A->bool)->bool`]
      b2a_zeta_partial_product_le) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `product t (\P. &1 - inv(&(ideal_norm (ring_of_integers (k:A ring)) P)
                              rpow Re s)) =
      inv(product t (\P. inv(&1 - inv(&(ideal_norm (ring_of_integers k) P)
                                      rpow Re s))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM PRODUCT_INV; REAL_INV_INV]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LT_INV THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC) in
  let b2a_artin_abelian_coeff_norm_summable = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) s.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\
          group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
          &1 < Re s
          ==> real_summable (from 1)
                (\n. norm(artin_abelian_coeff (k,l) h psi n / Cx(&n) cpow s))`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC
     `\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) (j:A->bool) = m}) /
          &m rpow Re s` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IDEAL_DIRICHLET_SUMMABLE] THEN
    EXISTS_TAC `1:num` THEN
    REWRITE_TAC[IN_FROM; GE] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ABS_NORM; artin_abelian_coeff] THEN
    ASM_SIMP_TAC[LE_1] THEN REWRITE_TAC[COMPLEX_NORM_DIV] THEN
    ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1] THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; real_div] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y * &1 ==> x <= y:real`) THEN
    MATCH_MP_TAC VSUM_NORM_BOUND THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE_REFL];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ARTIN_IDEAL_VALUE_NORM_LE_1 THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) (s:complex).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\
      group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
      &1 < Re s
      ==> real_summable (from 1)
            (\n. norm(artin_abelian_coeff (k,l) h psi n / Cx(&n) cpow s)) /\
          ~(artin_abelian_lseries (k,l) h psi s = Cx(&0)) /\
          !e. &0 < e
              ==> ?t0. FINITE t0 /\
                       t0 SUBSET {v | prime_ideal (ring_of_integers k) v /\
                                      ~(v = {ring_0 k})} /\
                       !t. FINITE t /\ t0 SUBSET t /\
                           t SUBSET {v | prime_ideal (ring_of_integers k) v /\
                                         ~(v = {ring_0 k})}
                           ==> norm(cproduct t
                                     (\v. inv(Cx(&1) -
                                              artin_local_value (k,l) h psi v *
                                              inv(Cx(&(ideal_norm
                                                        (ring_of_integers k) v))
                                                  cpow s))) -
                                    artin_abelian_lseries (k,l) h psi s) < e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?B:num->real.
        (B ---> &0) sequentially /\
        !n t. FINITE t /\
              (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k})) /\
              (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ideal_norm (ring_of_integers k) P <= n ==> P IN t)
              ==> norm(cproduct t
                     (\v. inv(Cx(&1) -
                              artin_local_value (k,l) (h:A->B) psi v *
                              inv(Cx(&(ideal_norm (ring_of_integers k) v))
                                  cpow s))) -
                       artin_abelian_lseries (k,l) h psi s) <= B n`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `\n. real_infsum (from (n + 1))
             (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                              ~(j = {ring_0 k}) /\
                              ideal_norm (ring_of_integers k) (j:A->bool) =
                                m}) /
                  &m rpow Re s)` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INFSUM_TAIL_TENDSTO_0 THEN
        ASM_SIMP_TAC[NUMBER_FIELD_IDEAL_DIRICHLET_SUMMABLE];
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC ARTIN_ABELIAN_EULER_PRODUCT_BOUND THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?c. &0 < c /\
          !t. FINITE t /\
              (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}))
              ==> c <= norm(cproduct t
                     (\v. inv(Cx(&1) -
                              artin_local_value (k,l) (h:A->B) psi v *
                              inv(Cx(&(ideal_norm (ring_of_integers k) v))
                                  cpow s))))`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `inv(Re(dedekind_zeta (k:A ring) (Cx(Re s))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV THEN
        MP_TAC(ISPECL [`k:A ring`; `Re s`; `{}:(A->bool)->bool`]
          b2a_zeta_partial_product_le) THEN
        ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; PRODUCT_CLAUSES] THEN
        REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC b2a_artin_partial_product_norm_ge THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!N. FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (P:A->bool) <= N}`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
       `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) (j:A->bool) <= N}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    UNDISCH_TAC `((B:num->real) ---> &0) sequentially` THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC b2a_artin_abelian_coeff_norm_summable THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:real`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
      REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`N:num`; `{P | prime_ideal
        (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (P:A->bool) <= N}`]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `{P | prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (P:A->bool) <= N}`) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_SUB_RZERO] THEN
      MATCH_MP_TAC(REAL_ARITH `abs(b:real) < c ==> c <= x ==> ~(x <= b)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    EXISTS_TAC `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (P:A->bool) <= N}` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:(A->bool)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!P:A->bool. P IN t ==> prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k})`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `P:A->bool` o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P:A->bool. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) P <= N ==> P IN t`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(B:num->real) N` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`N:num`; `t:(A->bool)->bool`]) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_ARITH `abs(b:real) < e ==> b < e`) THEN
      ASM_REWRITE_TAC[]]);;
