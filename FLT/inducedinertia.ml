(* ========================================================================= *)
(* The inertia average of an induced character at an unramified-count        *)
(* level (the j = 0 case of the Mackey computation): for a Galois number     *)
(* field F with group G, a subgroup H with fixed field K, a character chi    *)
(* of H and a prime P of F over the rational prime p, the average over the   *)
(* inertia group I(P) of the induced class function of chi equals the sum    *)
(* over the primes v of K above p of the residue degree f(v) times the       *)
(* indicator that chi is trivial on the inertia groups I_K(Q) of all         *)
(* primes Q of F over v.                                                     *)
(*                                                                           *)
(* No new definitions; no overloads, no infix or priority changes.           *)
(* (the theorem is named in full below this box)                             *)
(*   INV_CARD_INERTIA_MUL_SUM_INDUCED_EQ_FINSUM_UNRAMIFIED                   *)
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
needs "FLT/adele_basechange.ml";;

(* ------------------------------------------------------------------------- *)
(* Local lemmas: characters summed over subgroups and Galois orbits,         *)
(* conjugation of inertia groups, the Galois orbit of primes over p,         *)
(* lying over for the fixed ring, the partition of primes over p by the      *)
(* primes of K below them, the fiber sums and the card identities            *)
(* |D| = |I| f and the residue-degree tower.                                 *)
(* ------------------------------------------------------------------------- *)

let INV_CARD_INERTIA_MUL_SUM_INDUCED_EQ_FINSUM_UNRAMIFIED =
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
      {s | s IN IMAGE (\t. group_mul G (group_inv G x) (group_mul G t x)) ts /\
           (s:A) IN H}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[VSUM_RESTRICT_SET; GSYM COMPLEX_VEC_0] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
      ASM_SMT_TAC[GROUP_MUL_LCANCEL; GROUP_MUL_RCANCEL; GROUP_MUL; GROUP_INV;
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
                         (galois_group(subfield_generated l {},l) I) x)
                       (group_mul
                         (galois_group(subfield_generated l {},l) I)
                         t x))
             (group_carrier(inertia_group(subfield_generated l {},l) I
                              (ring_of_integers l) P)) INTER H =
           group_carrier(inertia_group(subring_generated l (fixed_field l H),l)
                           I (ring_of_integers l) (IMAGE (inverse x) P))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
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
     [ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_IDEAL; PRIME_IMP_RING_IDEAL];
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
      REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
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
                   `l:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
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
       (!g. g IN group_carrier(galois_group(k,l) I) ==> ps(IMAGE g Q0) = ps Q0)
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
     `vsum (IMAGE (\f. IMAGE f Q0) (group_carrier(galois_group(k,l) (I:B->B))))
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
       ==> vsum {Q | prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q}
             ps =
           vsum {v | prime_ideal (ring_of_integers(subfield_generated l e)) v /\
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
     [MP_TAC(ISPECL [`ring_of_integers(subfield_generated l e):B ring`; `p:num`]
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
        MESON_TAC[EQ_MULT_RCANCEL]];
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
       prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P /\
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
                                  (ring_of_integers(subfield_generated l e)) /\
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
      SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated (G:(B->B)group) s))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_SUBGROUP_GENERATED; subgroup_of];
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
                  (galois_group(subfield_generated l {},l) (I:B->B)) /\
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
  prove
   (`!(F:B ring) (K:B ring) (G:(B->B)group) (H:(B->B)->bool)
   (chi:(B->B)->complex) (p:num) (P:B->bool).
    number_field F /\
    galois_extension(subfield_generated F {},F) I /\
    G = galois_group(subfield_generated F {},F) I /\
    H subgroup_of G /\
    group_homomorphism(subgroup_generated G H,unit_group complex_ring) chi /\
    K = subring_generated F (fixed_field F H) /\
    prime p /\ prime_ideal (ring_of_integers F) P /\ ring_of_num F p IN P
    ==> inv(Cx(&(CARD(group_carrier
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
        vsum {v | prime_ideal (ring_of_integers K) v /\ ring_of_num K p IN v}
          (\v. Cx(&(residue_degree (integer_ring,ring_of_integers K)
                      (ring_of_int K) v)) *
               (if !Q. prime_ideal (ring_of_integers F) Q /\ v SUBSET Q
                       ==> !g. g IN group_carrier
                                  (inertia_group(K,F) I (ring_of_integers F) Q)
                               ==> chi g = Cx(&1)
                then Cx(&1) else Cx(&0)))`,
    X_GEN_TAC `l:B ring` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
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
                   `p:num`; `P:B->bool`] b3a_lhs_orbit_sum) THEN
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
     `FINITE {v | prime_ideal
                   (ring_of_integers(subfield_generated l (fixed_field l H)))
                       v /\
                  ring_of_num (subfield_generated l
                     (fixed_field l (H:(B->B)->bool))) p IN v}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated l (fixed_field l (H:(B->B)->bool))`;
                     `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `v:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN
     `CARD(H:(B->B)->bool) =
      CARD(group_carrier(galois_group(subfield_generated l (fixed_field l H),l)
                           (I:B->B)))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC b3a_fiber_term THEN EXISTS_TAC `p:num` THEN
        ASM_REWRITE_TAC[]);;
