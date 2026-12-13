(* ========================================================================= *)
(* The tame identity for the codimension of an induced character: for a      *)
(* Galois number field F with group G, a subgroup H with fixed field K, a    *)
(* character chi of H, a nonzero ideal f of the integers of K contained      *)
(* exactly in the primes of K at which chi is ramified and not in the        *)
(* square of any prime over p, and a rational prime p prime to the           *)
(* inertia order of a prime P of F over p (the tame case), the index         *)
(* [G:H] minus the inertia average at P of the induced character of chi      *)
(* equals the exponent of p in |d(K)| N(f).                                  *)
(*                                                                           *)
(* No new definitions; no overloads, no infix or priority changes.           *)
(* (the theorem is named in full below this box)                             *)
(*   CODIM_INDUCED_EQ_FACTORIZATION_DISCR_MUL_ABS_NORM_OF_TAME               *)
(* ========================================================================= *)

needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/integrality.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/different_exponent.ml";;
needs "FLT/adele_basechange.ml";;
needs "FLT/inducedinertia.ml";;

(* ------------------------------------------------------------------------- *)
(* Local lemmas: lying over for the fixed ring and the Galois orbit of       *)
(* primes over p (local copies from FLT/inducedinertia.ml), the              *)
(* ramification index over Q as an inertia order, tameness and the           *)
(* fundamental identity for the fixed field, the valuation of an ideal       *)
(* not in the square of a prime, and the pointwise arithmetic.               *)
(* ------------------------------------------------------------------------- *)

let CODIM_INDUCED_EQ_FACTORIZATION_DISCR_MUL_ABS_NORM_OF_TAME =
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
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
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
    UNDISCH_TAC `inverse((f0:B->B) o (d1:B->B)) = inverse(f0 o (d2:B->B))` THEN
    DISCH_THEN(MP_TAC o AP_TERM `inverse:(B->B)->(B->B)`) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `(o) (inverse(f0:B->B)):(B->B)->(B->B)`) THEN
    ASM_SIMP_TAC[o_ASSOC; I_O_ID]) in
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
      REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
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
    ASM_SIMP_TAC[DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL; DEDEKIND_RING_OF_INTEGERS;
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
  let b3a_conj_primes_cards = prove
   (`!(l:B ring) (p:num) (P:B->bool) (Q0:B->bool).
       number_field l /\
       galois_extension(subfield_generated l {},l) I /\
       prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P /\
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
  let b3_ramification_index_prime_subfield = prove
   (`!(l:B ring) (Q:B->bool).
       field l
       ==> ramification_index(ring_of_integers(subfield_generated l {}),
                              ring_of_integers l) I Q =
           ramification_index(integer_ring,ring_of_integers l) (ring_of_int l)
               Q`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ramification_index] THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; INTEGER_RING] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; I_THM; IN_UNIV] THEN
    MESON_TAC[]) in
  let b3_card_inertia_eq_ramification = prove
   (`!(l:B ring) (p:num) (Q:B->bool).
       number_field l /\
       galois_extension(subfield_generated l {},l) I /\
       prime p /\ prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q
       ==> CARD(group_carrier(inertia_group(subfield_generated l {},l) I
                                (ring_of_integers l) Q)) =
           ramification_index(integer_ring,ring_of_integers l) (ring_of_int l)
               Q`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
    SUBGOAL_THEN `~(Q = {ring_0(ring_of_integers l):B})` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_of_num l p IN {ring_0(ring_of_integers l):B}` THEN
      REWRITE_TAC[ring_of_integers; SUBRING_GENERATED] THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_NUM_EQ_0] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ; DIVIDES_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_0(ring_of_integers(subfield_generated l {})) =
      ring_0(subfield_generated (l:B ring) {})`
    ASSUME_TAC THENL [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED];
                      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated l {}:B ring`; `l:B ring`;
                   `I:B->B`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; I_THM] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[galois_extension; normal_extension; algebraic_extension;
                    finite_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`;
                   `{x | x IN ring_carrier(ring_of_integers
                                  (subfield_generated l {})) /\
                         x IN (Q:B->bool)}`;
                   `Q:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_THM];
      ASM_SIMP_TAC[b3_ramification_index_prime_subfield] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[]]) in
  let b3_tame_subfield_nz = prove
   (`!(l:B ring) (e:B->bool) (p:num) (P:B->bool) (v:B->bool).
       number_field l /\ e subfield_of l /\
       galois_extension(subfield_generated l {},l) I /\
       prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P /\
       coprime(CARD(group_carrier
                     (inertia_group(subfield_generated l {},l) I
                        (ring_of_integers l) P)),p) /\
       prime_ideal (ring_of_integers(subfield_generated l e)) v /\
       ring_of_num (subfield_generated l e) p IN v
       ==> ~(ramification_index(integer_ring,
                                ring_of_integers(subfield_generated l e))
               (ring_of_int(subfield_generated l e)) v = 0) /\
           ~(p divides
             ramification_index(integer_ring,
                                ring_of_integers(subfield_generated l e))
               (ring_of_int(subfield_generated l e)) v)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPECL [`l:B ring`; `e:B->bool`; `v:B->bool`]
      b3a_prime_below_exists) THEN
    ASM_SIMP_TAC[b3a_subring_eq_subfield_generated] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(v:B->bool) SUBSET Q` ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num l p IN (Q:B->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; RING_OF_NUM_SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `~(v = {ring_0(ring_of_integers(subfield_generated l e)):B})`
    ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_of_num (subfield_generated l e) p IN
                   {ring_0(ring_of_integers(subfield_generated l e)):B}` THEN
      REWRITE_TAC[ring_of_integers; SUBRING_GENERATED; SUBFIELD_GENERATED;
                  RING_OF_NUM_SUBFIELD_GENERATED] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_NUM_EQ_0] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ; DIVIDES_ZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated l e:B ring`; `l:B ring`; `I:B->B`;
                   `v:B->bool`; `Q:B->bool`]
      NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; IMAGE_I] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `e:B->bool`] RING_HOMOMORPHISM_INCLUSION)
           THEN
        ASM_SIMP_TAC[b3a_subring_eq_subfield_generated; GSYM I_DEF];
        UNDISCH_TAC
         `~(v = {ring_0(ring_of_integers(subfield_generated l e)):B})` THEN
        REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `p:num`; `Q:B->bool`]
      b3_card_inertia_eq_ramification) THEN
    MP_TAC(ISPECL [`l:B ring`; `p:num`; `P:B->bool`; `Q:B->bool`]
      b3a_conj_primes_cards) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THEN
    ASM_SMT_TAC[PRIME_1; MULT_CLAUSES; NUMBER_RULE `!p. coprime(0,p) ==> p =
        1`;
      NUMBER_RULE
       `!n a d p. coprime(n,p) /\ p divides d /\ n = a * d ==> p = 1`]) in
  let b3_degree_fixed_field = prove
   (`!(l:B ring) (H:(B->B)->bool) (p:num).
       number_field l /\
       galois_extension(subfield_generated l {},l) I /\
       H subgroup_of galois_group(subfield_generated l {},l) I /\
       prime p
       ==> nsum {v | prime_ideal
                      (ring_of_integers(subfield_generated l (fixed_field l H)))
                      v /\
                     ring_of_num (subfield_generated l (fixed_field l H)) p IN
                         v}
             (\v. ramification_index
                   (integer_ring,
                    ring_of_integers(subfield_generated l (fixed_field l H)))
                   (ring_of_int(subfield_generated l (fixed_field l H))) v *
                  residue_degree
                   (integer_ring,
                    ring_of_integers(subfield_generated l (fixed_field l H)))
                   (ring_of_int(subfield_generated l (fixed_field l H))) v) =
           CARD(group_carrier(galois_group(subfield_generated l {},l)
               I))
           DIV CARD H`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(H:(B->B)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(galois_group(subfield_generated l {},l)
                    (I:B->B))` THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[FINITE_GALOIS_GROUP]; ASM_SMT_TAC[subgroup_of]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(CARD(H:(B->B)->bool) = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
      ASM_SMT_TAC[subgroup_of; GROUP_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated l (fixed_field l H):B ring`; `p:num`]
      NUMBER_FIELD_FUNDAMENTAL_IDENTITY_Q) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`; `fixed_field l (H:(B->B)->bool)`]
      GALOIS_CORRESPONDENCE_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    CONV_TAC SYM_CONV THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    MATCH_MP_TAC DIV_MULT THEN ASM_REWRITE_TAC[]) in
  let b3_ideal_valuation_squarefree = prove
   (`!(r:A ring) (v:A->bool) (j:A->bool).
       ring_ideal r v /\ ring_ideal r j /\ ~(j SUBSET ideal_pow r v 2)
       ==> ideal_valuation r v j = if j SUBSET v then 1 else 0`,
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    MATCH_MP_TAC IDEAL_VALUATION_UNIQUE THEN
    ASM_SIMP_TAC[IDEAL_POW_0; IDEAL_POW_1; ARITH; RING_IDEAL_IMP_SUBSET]) in
  let b3_point_arith = prove
   (`!(e:num) (f:num) (u:bool) (w:num).
       ~(e = 0) /\ w = (if u then 0 else 1)
       ==> Cx(&(e * f)) - Cx(&f) * (if u then Cx(&1) else Cx(&0)) =
           Cx(&(f * (e - 1) + f * w))`,
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `e:num` num_CASES) THEN
    REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD;
                GSYM REAL_OF_NUM_SUC; CX_ADD; CX_MUL] THEN
    CONV_TAC COMPLEX_RING) in
  prove
   (`!(F:B ring) (K:B ring) (G:(B->B)group) (H:(B->B)->bool)
   (chi:(B->B)->complex) (f:B->bool) (p:num) (P:B->bool).
    number_field F /\
    galois_extension(subfield_generated F {},F) I /\
    G = galois_group(subfield_generated F {},F) I /\
    H subgroup_of G /\
    group_homomorphism(subgroup_generated G H,unit_group complex_ring) chi /\
    K = subring_generated F (fixed_field F H) /\
    ring_ideal (ring_of_integers K) f /\ ~(f = {ring_0 K}) /\
    (!v. prime_ideal (ring_of_integers K) v /\ ~(v = {ring_0 K})
         ==> (f SUBSET v <=>
              ~(!Q. prime_ideal (ring_of_integers F) Q /\ v SUBSET Q
                    ==> !g. g IN group_carrier
                               (inertia_group(K,F) I (ring_of_integers F) Q)
                            ==> chi g = Cx(&1)))) /\
    prime p /\ prime_ideal (ring_of_integers F) P /\ ring_of_num F p IN P /\
    (!v. prime_ideal (ring_of_integers K) v /\ ring_of_num K p IN v
         ==> ~(f SUBSET ideal_pow (ring_of_integers K) v 2)) /\
    coprime(CARD(group_carrier
                   (inertia_group(subfield_generated F {},F) I
                      (ring_of_integers F) P)),p)
    ==> Cx(&(CARD(group_carrier G) DIV CARD H)) -
        inv(Cx(&(CARD(group_carrier
                   (inertia_group(subfield_generated F {},F) I
                      (ring_of_integers F) P))))) *
        vsum (group_carrier
               (inertia_group(subfield_generated F {},F) I
                  (ring_of_integers F) P))
          (\tu. inv(Cx(&(CARD H))) *
                 vsum (group_carrier G)
                   (\x. if group_mul G (group_inv G x) (group_mul G tu x) IN H
                        then chi(group_mul G (group_inv G x)
                                   (group_mul G tu x))
                        else Cx(&0))) =
        Cx(&(index p (num_of_int(abs(number_field_discriminant K)) *
                      ideal_norm (ring_of_integers K) f)))`,
    X_GEN_TAC `l:B ring` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MP_TAC(ISPECL [`l:B ring`; `subring_generated l (fixed_field l H):B ring`;
                   `galois_group(subfield_generated l {},l) (I:B->B)`;
                   `H:(B->B)->bool`; `chi:(B->B)->complex`; `p:num`;
                   `P:B->bool`]
           INV_CARD_INERTIA_MUL_SUM_INDUCED_EQ_FINSUM_UNRAMIFIED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `subring_generated l (fixed_field l H) =
      subfield_generated l (fixed_field l (H:(B->B)->bool))`
    SUBST_ALL_TAC THENL
     [ASM_SIMP_TAC[b3a_subring_eq_subfield_generated]; ALL_TAC] THEN
    SUBGOAL_THEN
     `number_field(subfield_generated l (fixed_field l (H:(B->B)->bool)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED]; ALL_TAC]
        THEN
    MP_TAC(ISPECL [`subfield_generated l (fixed_field l (H:(B->B)->bool))`;
                   `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `fixed_field l (H:(B->B)->bool)`; `p:num`;
                   `P:B->bool`] b3_tame_subfield_nz) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `H:(B->B)->bool`; `p:num`]
      b3_degree_fixed_field) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `~(num_of_int(abs(number_field_discriminant
         (subfield_generated l (fixed_field l (H:(B->B)->bool))))) = 0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ZERO] THEN
      ASM_SIMP_TAC[NUMBER_FIELD_DISCRIMINANT_NONZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ideal_norm (ring_of_integers
         (subfield_generated l (fixed_field l (H:(B->B)->bool)))) f = 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `1 <= n ==> ~(n = 0)`) THEN
      MATCH_MP_TAC IDEAL_NORM_POS THEN
      MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated l (fixed_field l (H:(B->B)->bool))`;
                   `p:num`] NUMBER_FIELD_DISCRIMINANT_PRIME_EXPONENT_TAME) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
    ASM_SIMP_TAC[INDEX_MUL; NUMBER_FIELD_IDEAL_NORM_PRIME_EXPONENT] THEN
    ASM_SIMP_TAC[GSYM NSUM_ADD] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUM; GSYM VSUM_CX] THEN
    ASM_SIMP_TAC[GSYM VSUM_SUB] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `v:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC b3_point_arith THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(v = {ring_0(subfield_generated l (fixed_field l H)):B})`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `ring_of_num (subfield_generated l (fixed_field l H)) p
                   IN (v:B->bool)` THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_NUM_EQ_0] THEN
      UNDISCH_TAC
       `number_field(subfield_generated l (fixed_field l (H:(B->B)->bool)))`
           THEN
      SIMP_TAC[number_field; DIVIDES_ZERO] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[b3_ideal_valuation_squarefree; PRIME_IMP_RING_IDEAL;
        COND_SWAP]);;
