(* ========================================================================= *)
(* Artin L-series of a Galois representation whose trace is a virtual sum of *)
(* induced characters: for Re z > 1 the Artin L-series is a quotient of      *)
(* products of powers of abelian L-series, from the Euler products of both   *)
(* sides and the local Newton identities at each rational prime.             *)
(*                                                                           *)
(* The newton_*, ds_*, ..._bound helpers are local copies of local lets of   *)
(* FLT/artincoeff.ml; artin_newton_seq_* and vsum_* are copies of lemmas of  *)
(* FLT/artinlmul.ml; the b2a_* helpers are local copies of local lets of     *)
(* FLT/artinlmul.ml, the b3a_* helpers of FLT/inducedinertia.ml.             *)
(*                                                                           *)
(* No new definitions; no overloads, no infix or priority changes.           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/gamma.ml";;
needs "100/dirichlet.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/products.ml";;
needs "Library/group_cohomology.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "FLT/mf_lseries.ml";;
needs "FLT/artincoeff.ml";;
needs "FLT/artinlmul.ml";;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Let rho be a representation of Gal(k/Q) (qbar_setting k) that factors     *)
(* through Gal(F/Q) for a Galois number field F inside k, and suppose the    *)
(* trace of rho on Gal(F/Q) is the virtual sum over i < m of a(i) times the  *)
(* characters induced from the characters chi(i) of subgroups H(i). Then for *)
(* Re z > 1, L(rho,z) times the product over i of L(chi(i),z) to the power   *)
(* max(-a(i),0) equals the product of L(chi(i),z) to the power max(a(i),0),  *)
(* L(chi(i)) being the abelian L-series of the fixed field of H(i) in F.     *)
(* ------------------------------------------------------------------------- *)

let ARTIN_LSERIES_MUL_PROD_POW_EQ_PROD_POW_OF_TRACE_EQ_SUM =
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
  let b3a_subring_eq_subfield_generated = prove
   (`!(l:B ring) (e:B->bool).
       e subfield_of l ==> subring_generated l e = subfield_generated l e`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[RINGS_EQ] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    REWRITE_TAC[SUBRING_GENERATED; SUBFIELD_GENERATED]) in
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
  let vsum_triangle_swap_1 = prove
   (`!(g:num->num->num->complex) n.
       vsum (0..n) (\a. vsum (1..a) (\i. g i (a - i) (n - a))) =
       vsum (1..n) (\i. vsum (0..n - i) (\c. g i c ((n - i) - c)))`,
    REPEAT GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (0..n) (\a. vsum (1..n)
        (\i. if i <= a then (g:num->num->num->complex) i (a - i) (n - a)
             else vec 0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `1..n = (1..a) UNION (a+1..n)` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_UNION o rand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG; DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG;
                    NOT_IN_EMPTY] THEN ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC(VECTOR_ARITH `x:complex = y /\ z = vec 0 ==> x = y + z`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[];
        MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
          SIMP_TAC[ARITH_RULE
          `(a:num) + 1 <= i ==> ~(i <= a)`]];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [VSUM_SWAP_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `0..n = (0..i-1) UNION (i..n)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG;
                  NOT_IN_EMPTY] THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(VECTOR_ARITH `x = vec 0 /\ y:complex = z ==> x + y = z`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC
       `a:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`i:num`;
                   `\a. if i <= a then (g:num->num->num->complex) i (a - i) (n
                     - a)
                        else vec 0`; `0:num`; `(n:num) - i`] VSUM_OFFSET) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `(n:num) - i + i = n` SUBST1_TAC THENL [ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `c:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `(i:num) <= c + i`; ADD_SUB] THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC) in
  let artin_newton_seq_add = prove
   (`!(t:num->complex) (t':num->complex) (h:num->complex) (h':num->complex).
       (!n. Cx(&n) * h n = vsum (1..n) (\i. t i * h(n - i))) /\
       (!n. Cx(&n) * h' n = vsum (1..n) (\i. t' i * h'(n - i)))
       ==> !n. Cx(&n) * vsum (0..n) (\a. h a * h'(n - a)) =
               vsum (1..n) (\i. (t i + t' i) *
                                vsum (0..n - i) (\a. h a * h'((n - i) - a)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN
    TRANS_TAC EQ_TRANS
     `vsum (0..n) (\a. (Cx(&a) * (h:num->complex) a) * (h':num->complex)(n -
       a)) +
      vsum (0..n) (\a. h a * (Cx(&(n - a)) * h'(n - a)))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[GSYM VSUM_ADD_NUMSEG; GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `Cx(&n) = Cx(&a) + Cx(&(n - a))` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM CX_ADD; REAL_OF_NUM_ADD; CX_INJ; REAL_OF_NUM_EQ] THEN
        ASM_ARITH_TAC;
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB; VSUM_ADD_NUMSEG] THEN
    BINOP_TAC THENL
     [MP_TAC(ISPECL
       [`\i c b. (t:num->complex) i * (h:num->complex) c * (h':num->complex) b`;
        `n:num`] vsum_triangle_swap_1) THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_COMPLEX_LMUL;
               FINITE_NUMSEG; COMPLEX_MUL_ASSOC];
      ALL_TAC] THEN
    (* second half: region a + i <= n, i >= 1; h' index (n - a) - i = (n - i)
      - a *)
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    TRANS_TAC EQ_TRANS
     `vsum (0..n) (\a. vsum (1..n)
        (\i. if a + i <= n
             then (h:num->complex) a * ((t':num->complex) i *
               (h':num->complex)((n - i) - a))
             else vec 0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `1..n = (1..n-a) UNION (n-a+1..n)` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_UNION o rand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG; DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG;
                    NOT_IN_EMPTY] THEN ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC(VECTOR_ARITH `x:complex = y /\ z = vec 0 ==> x = y + z`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[ARITH_RULE `(i:num) <= n - a /\ a <= n ==> a + i <= n`]
          THEN
        REPEAT AP_TERM_TAC THEN ASM_ARITH_TAC;
        MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC
          `i:num` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[ARITH_RULE `(n:num) - a + 1 <= i /\ a <= n ==> ~(a + i <=
          n)`]];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [VSUM_SWAP_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `0..n = (0..n-i) UNION (n-i+1..n)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG;
                  NOT_IN_EMPTY] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(VECTOR_ARITH `x:complex = y /\ z = vec 0 ==> x + z = y`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `(a:num) <= n - i /\ i <= n ==> a + i <= n`] THEN
      CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC
        `a:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `(n:num) - i + 1 <= a /\ i <= n ==> ~(a + i <=
        n)`]]) in
  let vsum_multiples_numseg_complex = prove
   (`!(f:num) (m:num) (k:complex).
       1 <= f
       ==> vsum (1..f * m) (\i. if f divides i then k else Cx(&0)) =
           Cx(&m) * k`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM VSUM_RESTRICT_SET] THEN
    SUBGOAL_THEN
     `{i | i IN 1..f * m /\ (f:num) divides i} = IMAGE (\j. f * j) (1..m)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; divides] THEN
      X_GEN_TAC `i:num` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
          (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)) THEN
        EXISTS_TAC `j:num` THEN
        RULE_ASSUM_TAC(REWRITE_RULE[LE_MULT_LCANCEL; MULT_EQ_0; DE_MORGAN_THM;
          ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`]) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
        REWRITE_TAC[LE_MULT_LCANCEL; MULT_EQ_0;
          ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; MESON_TAC[]]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; EQ_MULT_LCANCEL] THEN
      ASM_MESON_TAC[ARITH_RULE `1 <= (f:num) ==> ~(f = 0)`];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF; VSUM_CONST_NUMSEG; COMPLEX_CMUL; ADD_SUB]) in
  let artin_newton_seq_geometric = prove
   (`!(c:complex) (f:num).
       1 <= f
       ==> !n. Cx(&n) * (if f divides n then c pow (n DIV f) else Cx(&0)) =
               vsum (1..n) (\i. (if f divides i then Cx(&f) * c pow (i DIV f)
                                 else Cx(&0)) *
                                (if f divides (n - i) then c pow ((n - i) DIV f)
                                 else Cx(&0)))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `~((f:num) = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `(f:num) divides n` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[DIV_MULT] THEN
      TRANS_TAC EQ_TRANS
       `vsum (1..f * m) (\i. if (f:num) divides i
                             then Cx(&f) * (c:complex) pow m else Cx(&0))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[vsum_multiples_numseg_complex] THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      ASM_CASES_TAC `(f:num) divides i` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      SUBGOAL_THEN `(k:num) <= m` ASSUME_TAC THENL
       [ASM_MESON_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
      SUBGOAL_THEN `(f:num) * m - f * k = f * (m - k)` SUBST1_TAC THENL
       [REWRITE_TAC[LEFT_SUB_DISTRIB]; ALL_TAC] THEN
      ASM_SIMP_TAC[DIV_MULT; NUMBER_RULE `(f:num) divides f * x`] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; GSYM COMPLEX_POW_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[COMPLEX_MUL_RZERO] THEN CONV_TAC SYM_CONV THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      ASM_CASES_TAC `(f:num) divides i` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
      SUBGOAL_THEN `(f:num) divides n` (fun th -> ASM_MESON_TAC[th]) THEN
      SUBGOAL_THEN `(n:num) = i + (n - i)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(NUMBER_RULE
       `(f:num) divides a /\ f divides b ==> f divides (a + b)`) THEN
      ASM_REWRITE_TAC[]]) in
  let artin_newton_seq_unique = prove
   (`!(t:num->complex) (h:num->complex) (h':num->complex).
       h 0 = Cx(&1) /\ h' 0 = Cx(&1) /\
       (!n. Cx(&n) * h n = vsum (1..n) (\i. t i * h(n - i))) /\
       (!n. Cx(&n) * h' n = vsum (1..n) (\i. t i * h'(n - i)))
       ==> h = h'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(n:num) = 0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `Cx(&n) * (h:num->complex) n = Cx(&n) * (h':num->complex) n`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; CX_INJ; REAL_OF_NUM_EQ]]) in
  let b2b_complex_series_mul_unique = prove
   (`!(x:num->complex) (y:num->complex) (a:complex) (b:complex) (c:complex).
       (x sums a) (from 0) /\ (y sums b) (from 0) /\
       ((\n. vsum (0..n) (\i. x i * y(n - i))) sums c) (from 0)
       ==> a * b = c`,
    (* Multivariate/canal.ml *)
    ACCEPT_TAC SERIES_COMPLEX_MUL_UNIQUE) in
  let b2b_sparse_geometric_sums = prove
   (`!(c:complex) (f:num) (X:complex).
       1 <= f /\ norm(c * X pow f) < &1
       ==> ((\e. (if f divides e then c pow (e DIV f) else Cx(&0)) * X pow e)
            sums inv(Cx(&1) - c * X pow f)) (from 0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~((f:num) = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. vsum (from 0 INTER (0..n))
            (\e. (if f divides e then c pow (e DIV f) else Cx(&0)) *
                 (X:complex) pow e) =
          vsum (0..n DIV f) (\m. (c * X pow f) pow m)`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN REWRITE_TAC[FROM_0; INTER_UNIV] THEN
      REWRITE_TAC[MESON[COMPLEX_MUL_LZERO]
       `(if p then a else Cx(&0)) * (b:complex) =
        if p then a * b else Cx(&0)`] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM VSUM_RESTRICT_SET] THEN
      SUBGOAL_THEN
       `{e | e IN 0..n /\ (f:num) divides e} = IMAGE (\m. f * m) (0..n DIV f)`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
        X_GEN_TAC `e:num` THEN REWRITE_TAC[divides] THEN EQ_TAC THENL
         [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)) THEN
          EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[LE_RDIV_EQ];
          DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 SUBST1_TAC
            MP_TAC)) THEN
          ASM_SIMP_TAC[LE_RDIV_EQ] THEN MESON_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_IMAGE; EQ_MULT_LCANCEL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[o_THM; DIV_MULT] THEN
      REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW];
      ALL_TAC] THEN
    REWRITE_TAC[sums] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`0`; `c * (X:complex) pow f`] SUMS_GP) THEN
    ASM_REWRITE_TAC[sums; FROM_0; INTER_UNIV; LIM_SEQUENTIALLY] THEN
    REWRITE_TAC[complex_pow; complex_div; COMPLEX_MUL_LID] THEN
    DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `f * N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LE_RDIV_EQ]) in
  let b2b_complex_series_mul_abs = prove
   (`!(x:num->complex) (y:num->complex) (a:complex) (b:complex).
       (x sums a) (from 0) /\ (y sums b) (from 0) /\
       summable (from 0) (\n. lift(norm(x n))) /\
       summable (from 0) (\n. lift(norm(y n)))
       ==> ((\n. vsum (0..n) (\i. x i * y(n - i))) sums (a * b)) (from 0) /\
           summable (from 0)
            (\n. lift(norm(vsum (0..n) (\i. x i * y(n - i)))))`,
    REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`( * ):complex->complex->complex`; `x:num->complex`;
                     `y:num->complex`; `a:complex`; `b:complex`]
        SERIES_BILINEAR) THEN
      ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL];
      MATCH_MP_TAC SUMMABLE_COMPARISON THEN
      EXISTS_TAC `\n. sum (0..n) (\i. norm((x:num->complex) i) *
                                      norm((y:num->complex)(n - i)))` THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `real_summable (from 0) (\n. norm((x:num->complex) n)) /\
          real_summable (from 0) (\n. norm((y:num->complex) n))`
        MP_TAC THENL [ASM_REWRITE_TAC[REAL_SUMMABLE; o_DEF]; ALL_TAC] THEN
        REWRITE_TAC[real_summable] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `A:real`)
          (X_CHOOSE_TAC `B:real`)) THEN
        MP_TAC(ISPECL [`\n. norm((x:num->complex) n)`;
                       `\n. norm((y:num->complex) n)`; `A:real`; `B:real`]
          REAL_SERIES_MUL) THEN
        ASM_REWRITE_TAC[REAL_ABS_NORM] THEN
        ANTS_TAC THENL [DISJ1_TAC THEN ASM_MESON_TAC[real_summable]; ALL_TAC]
          THEN
        DISCH_TAC THEN REWRITE_TAC[GSYM REAL_SUMMABLE; real_summable] THEN
        ASM_MESON_TAC[];
        EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
        REWRITE_TAC[NORM_LIFT; REAL_ABS_NORM] THEN
        MATCH_MP_TAC VSUM_NORM_LE THEN
        REWRITE_TAC[FINITE_NUMSEG; COMPLEX_NORM_MUL; REAL_LE_REFL]]]) in
  let b2b_sparse_geometric_abs = prove
   (`!(c:complex) (f:num) (X:complex).
       1 <= f /\ norm(c * X pow f) < &1
       ==> summable (from 0)
            (\e. lift(norm((if f divides e then c pow (e DIV f) else Cx(&0)) *
                           X pow e)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Cx(norm(c:complex))`; `f:num`; `Cx(norm(X:complex))`]
      b2b_sparse_geometric_sums) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_NORM_MUL; COMPLEX_NORM_POW]) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
                    REAL_ABS_NORM] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(Cx o (\e. norm((if (f:num) divides e then (c:complex) pow (e DIV f)
                       else Cx(&0)) * (X:complex) pow e))) =
      (\e. (if f divides e then Cx(norm c) pow (e DIV f) else Cx(&0)) *
           Cx(norm X) pow e)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `e:num` THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; CX_MUL; CX_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `summable (from 0)
       (Cx o (\e. norm((if (f:num) divides e then (c:complex) pow (e DIV f)
                        else Cx(&0)) * (X:complex) pow e)))`
    MP_TAC THENL [ASM_REWRITE_TAC[summable] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_SUMMABLE_COMPLEX; REAL_SUMMABLE; o_DEF] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW]) in
  let b2b_local_abelian_newton = prove
   (`!(V:B->bool) (c:B->complex) (f:B->num) (X:complex).
       FINITE V /\
       (!v. v IN V ==> 1 <= f v /\ norm(c v * X pow f v) < &1)
       ==> ?h. h 0 = Cx(&1) /\
               (!n. Cx(&n) * h n =
                    vsum (1..n)
                     (\i. vsum V (\v. if f v divides i
                                      then Cx(&(f v)) * c v pow (i DIV f v)
                                      else Cx(&0)) *
                          h(n - i))) /\
               ((\e. h e * X pow e) sums
                cproduct V (\v. inv(Cx(&1) - c v * X pow f v))) (from 0) /\
               summable (from 0) (\e. lift(norm(h e * X pow e)))`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`V:B->bool`,`V:B->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `\e. Cx(&0) pow e` THEN
      MP_TAC(ISPECL [`Cx(&0)`; `1`; `X:complex`] b2b_sparse_geometric_sums) THEN
      MP_TAC(ISPECL [`Cx(&0)`; `1`; `X:complex`] b2b_sparse_geometric_abs) THEN
      REWRITE_TAC[DIVIDES_1; DIV_1; COMPLEX_MUL_LZERO; COMPLEX_NORM_0;
                  REAL_LT_01; LE_REFL; COMPLEX_SUB_RZERO; COMPLEX_INV_1] THEN
      SIMP_TAC[CPRODUCT_CLAUSES; complex_pow; VSUM_CLAUSES; GSYM COMPLEX_VEC_0;
               VECTOR_MUL_LZERO; COMPLEX_MUL_LZERO; VSUM_0] THEN
      DISCH_TAC THEN DISCH_TAC THEN GEN_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_POW_ZERO] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
      ALL_TAC] THEN
    X_GEN_TAC `a:B` THEN X_GEN_TAC `V:B->bool` THEN STRIP_TAC THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:num->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `1 <= (f:B->num) a /\ norm((c:B->complex) a * X pow f a) < &1`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
    ABBREV_TAC `g = \e. if (f:B->num) a divides e
                        then (c:B->complex) a pow (e DIV f a) else Cx(&0)` THEN
    EXISTS_TAC `\n. vsum (0..n) (\i. (h:num->complex) i * g(n - i))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL] THEN EXPAND_TAC "g" THEN
      ASM_REWRITE_TAC[DIVIDES_0; DIV_0; complex_pow; COMPLEX_MUL_LID];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\i. vsum V (\v. if (f:B->num) v divides i
                         then Cx(&(f v)) * (c:B->complex) v pow (i DIV f v)
                         else Cx(&0))`;
        `\i. if (f:B->num) a divides i
             then Cx(&(f a)) * (c:B->complex) a pow (i DIV f a)
             else Cx(&0)`;
        `h:num->complex`; `g:num->complex`] artin_newton_seq_add) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC artin_newton_seq_geometric THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[VSUM_CLAUSES] THEN REWRITE_TAC[COMPLEX_ADD_SYM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\e. (h:num->complex) e * X pow e`; `\e. (g:num->complex) e * X pow e`;
      `cproduct V (\v. inv(Cx(&1) - (c:B->complex) v * X pow (f:B->num) v))`;
      `inv(Cx(&1) - (c:B->complex) a * X pow (f:B->num) a)`]
     b2b_complex_series_mul_abs) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "g" THEN
      ASM_SIMP_TAC[b2b_sparse_geometric_sums; b2b_sparse_geometric_abs];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN SUBGOAL_THEN
     `!n. vsum (0..n) (\i. ((h:num->complex) i * X pow i) *
                           ((g:num->complex) (n - i) * X pow (n - i))) =
          vsum (0..n) (\i. h i * g(n - i)) * X pow n`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN SIMP_TAC[FINITE_NUMSEG; GSYM VSUM_COMPLEX_RMUL] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `(X:complex) pow n = X pow i * X pow (n - i)` SUBST1_TAC
        THENL
       [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[COMPLEX_MUL_AC]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    SUBGOAL_THEN
     `inv(Cx(&1) - (c:B->complex) a * X pow (f:B->num) a) *
      cproduct V (\v. inv(Cx(&1) - c v * X pow f v)) =
      cproduct V (\v. inv(Cx(&1) - c v * X pow f v)) *
      inv(Cx(&1) - c a * X pow f a)`
     SUBST1_TAC THENL [REWRITE_TAC[COMPLEX_MUL_SYM]; SIMP_TAC[]]) in
  let b2b_invariants_trace_restrict = prove
   (`!(a:R ring) (H:K group) (H':L group) (r:K->R^N^N) (rF:L->R^N^N)
      (res:K->L) (g:K) (g':L).
       IMAGE res (group_carrier H) = group_carrier H' /\
       (!x. x IN group_carrier H ==> r x = rF(res x)) /\ r g = rF g'
       ==> ds_invariants_trace a H r g = ds_invariants_trace a H' rF g'`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ds_invariants_trace; ds_invariants] THEN
    SUBGOAL_THEN
     `group_invariants H (free_module (a:R ring) {i | i < dimindex(:N)})
        (matrix_action a (r:K->R^N^N)) =
      group_invariants H' (free_module a {i | i < dimindex(:N)})
        (matrix_action a (rF:L->R^N^N))`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_invariants; EXTENSION; IN_ELIM_THM; matrix_action] THEN
      X_GEN_TAC `x:num->R` THEN AP_TERM_TAC THEN
      UNDISCH_TAC `IMAGE (res:K->L) (group_carrier H) = group_carrier H'` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN
      ASM_REWRITE_TAC[]]) in
  let b2b_invariants_normalizer_stable = prove
   (`!(a:R ring) (G:K group) (h:K->bool) (r:K->R^N^N) (g:K).
       group_homomorphism(G,general_linear_group a) r /\ h subgroup_of G /\
       g IN group_carrier G /\
       (!u. u IN h ==> group_mul G (group_inv G g) (group_mul G u g) IN h)
       ==> !v. v IN ds_invariants a (subgroup_generated G h) r
               ==> matrix_action a r g v IN
                   ds_invariants a (subgroup_generated G h) r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_MATRIX_ACTION) THEN
    REWRITE_TAC[group_module; group_action] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ds_invariants; group_invariants;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `v:num->R` THEN STRIP_TAC THEN
    X_GEN_TAC `u:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `?w:K. w IN h /\ group_mul G u g = group_mul G g w`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `group_mul G (group_inv G g) (group_mul G u (g:K))` THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_INV;
                   GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `matrix_action (a:R ring) (r:K->R^N^N) (group_mul G u g) (v:num->R)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[]]) in
  let b2b_inertia_carrier_ring_of_integers = prove
   (`!(h:A->B) (k:A ring) (l:B ring) (Q:B->bool).
       ring_ideal (ring_of_integers l) Q
       ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
           {f | f IN group_carrier(galois_group(k,l) h) /\ IMAGE f Q = Q /\
                !x. x IN ring_carrier(ring_of_integers l)
                    ==> ring_sub l (f x) x IN Q}`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1 INERTIA_GROUP) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS]) in
  let b2b_frob_pow_invariants_trace = prove
   (`!(l:B ring) (rF:(B->B)->complex^N^N) (p:num) (P:B->bool) (g0:B->B)
      (j:num).
       number_field l /\
       galois_extension(subfield_generated l {},l) I /\
       group_homomorphism((galois_group(subfield_generated (l:B ring) {},l) I),general_linear_group complex_ring) rF /\
       prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P /\
       g0 IN group_carrier (galois_group(subfield_generated (l:B ring) {},l) I) /\ IMAGE g0 P = P /\
       (!y. y IN ring_carrier(ring_of_integers l)
            ==> ring_sub l (g0 y) (ring_pow l y p) IN P)
       ==> ds_invariants_trace complex_ring (inertia_group(subfield_generated
         (l:B ring) {},l) I
        (ring_of_integers l) (P:B->bool)) rF (group_pow
          (galois_group(subfield_generated (l:B ring) {},l) I) g0 j) =
           inv(Cx(&(CARD(group_carrier (inertia_group(subfield_generated (l:B
             ring) {},l) I
        (ring_of_integers l) (P:B->bool)))))) *
           vsum (group_carrier (inertia_group(subfield_generated (l:B ring)
             {},l) I
        (ring_of_integers l) (P:B->bool)))
            (\t. ring_matrix_trace complex_ring
                  (rF (group_mul (galois_group(subfield_generated (l:B ring)
                    {},l) I) (group_pow
                    (galois_group(subfield_generated (l:B ring) {},l)
                    I) (frobenius_element (subfield_generated (l:B ring)
                    {},l) I
         (ring_of_integers l) (P:B->bool)) j) t)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal (ring_of_integers l) (P:B->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN `!m. IMAGE (group_pow (galois_group(subfield_generated (l:B
      ring) {},l) I) (g0:B->B) m) P = P` ASSUME_TAC THENL
     [INDUCT_TAC THEN
      ASM_REWRITE_TAC[group_pow; CONJUNCT2 GALOIS_GROUP; IMAGE_I; IMAGE_o];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `p:num`; `P:B->bool`; `j:num`]
      b2a_frob_pow_inertia_coset) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `group_pow (galois_group(subfield_generated (l:B
      ring) {},l) I) (g0:B->B) j` o
      MATCH_MP (SET_RULE
       `IMAGE (f:A->B) s = t ==> !y. y IN t ==> ?x. x IN s /\ y = f x`)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_POW] THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated (l:B ring) {}`;
        `l:B ring`;
                     `P:B->bool`; `g0:B->B`; `p:num`]
        b2a_galois_pow_congruence) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u0:B->B`
      (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
    SUBGOAL_THEN `group_carrier (inertia_group(subfield_generated (l:B ring)
      {},l) I
        (ring_of_integers l) (P:B->bool)) subgroup_of
          (galois_group(subfield_generated (l:B ring) {},l) I)`
          ASSUME_TAC THENL
     [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier (inertia_group(subfield_generated (l:B
      ring) {},l) I
        (ring_of_integers l) (P:B->bool)))` ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier
        (galois_group(subfield_generated (l:B ring) {},l) I)` THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[FINITE_GALOIS_GROUP]; ASM_SMT_TAC[subgroup_of]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(CARD(group_carrier (inertia_group(subfield_generated (l:B
      ring) {},l) I
        (ring_of_integers l) (P:B->bool))) = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM_SMT_TAC[subgroup_of; NOT_IN_EMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow (galois_group(subfield_generated (l:B ring)
      {},l) I) (g0:B->B) j IN group_carrier
      (galois_group(subfield_generated (l:B ring) {},l) I)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `(inertia_group(subfield_generated (l:B
      ring) {},l) I
        (ring_of_integers l) (P:B->bool))`;
                   `subgroup_generated (galois_group(subfield_generated (l:B
                     ring) {},l) I) (group_carrier
                     (inertia_group(subfield_generated (l:B ring) {},
                     l) I
        (ring_of_integers l) (P:B->bool)))`;
                   `rF:(B->B)->complex^N^N`; `rF:(B->B)->complex^N^N`;
                   `I:(B->B)->(B->B)`; `group_pow
                     (galois_group(subfield_generated (l:B ring) {},l)
                     I) (g0:B->B) j`;
                   `group_pow (galois_group(subfield_generated (l:B ring)
                     {},l) I) (g0:B->B) j`]
                     b2b_invariants_trace_restrict) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMAGE_I; I_THM];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `(galois_group(subfield_generated (l:B
      ring) {},l) I)`; `group_carrier
      (inertia_group(subfield_generated (l:B ring) {},l) I
        (ring_of_integers l) (P:B->bool))`;
                   `rF:(B->B)->complex^N^N`; `group_pow
                     (galois_group(subfield_generated (l:B ring) {},l)
                     I) (g0:B->B) j`]
      TRACE_RESTRICT_INVARIANTS_EQ_INV_CARD_MUL_SUM_TRACE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
                      COMPLEX_RING_OF_NUM; CX_INJ; REAL_OF_NUM_EQ] THEN
      MATCH_MP_TAC b2b_invariants_normalizer_stable THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `u:B->B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(u:B->B) IN group_carrier (galois_group(subfield_generated
        (l:B ring) {},l) I)` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      MATCH_MP_TAC b2a_same_residue_action_inertia THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      UNDISCH_TAC `(u:B->B) IN group_carrier (inertia_group(subfield_generated
        (l:B ring) {},l) I
        (ring_of_integers l) (P:B->bool))` THEN
      ASM_SIMP_TAC[b2b_inertia_carrier_ring_of_integers; IN_ELIM_THM] THEN
      REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; IMAGE_o; o_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated (l:B ring) {}`;
        `l:B ring`;
                     `group_pow (galois_group(subfield_generated (l:B ring)
                       {},l) I) (g0:B->B) j`]
                       GALOIS_GROUP_RING_OF_INTEGERS) THEN
      ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_INV; COMPLEX_RING_OF_NUM;
                 COMPLEX_RING_SUM] THEN
    AP_TERM_TAC THEN
    UNDISCH_TAC
     `group_mul (galois_group(subfield_generated (l:B ring) {},l) I)
       (group_pow (galois_group(subfield_generated (l:B ring) {},l) I)
       (frobenius_element (subfield_generated (l:B ring) {},l) I
         (ring_of_integers l) (P:B->bool)) j) (u0:B->B) =
      group_pow (galois_group(subfield_generated (l:B ring) {},l) I)
        g0 j` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(u0:B->B) IN group_carrier (galois_group(subfield_generated
      (l:B ring) {},l) I)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_pow (galois_group(subfield_generated (l:B ring)
      {},l) I) (frobenius_element (subfield_generated (l:B ring)
      {},l) I
         (ring_of_integers l) (P:B->bool)) j IN group_carrier
           (galois_group(subfield_generated (l:B ring) {},l) I)`
           ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_POW THEN
      MP_TAC(ISPECL [`l:B ring`; `p:num`; `P:B->bool`]
        b2a_prime_subfield_below) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                     `l:B ring`;
                     `{x | x IN ring_carrier(ring_of_integers
                              (subfield_generated l {})) /\
                           (x:B) IN P}`; `P:B->bool`]
        NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum (IMAGE (group_mul (galois_group(subfield_generated (l:B ring)
       {},l) I) u0) (group_carrier (inertia_group(subfield_generated
       (l:B ring) {},l) I
        (ring_of_integers l) (P:B->bool))))
        (\t. ring_matrix_trace complex_ring
              ((rF:(B->B)->complex^N^N)
                (group_mul (galois_group(subfield_generated (l:B ring) {},l) I) (group_pow (galois_group(subfield_generated (l:B
                  ring) {},l) I) (frobenius_element
                  (subfield_generated (l:B ring) {},l) I
         (ring_of_integers l) (P:B->bool)) j) t)))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[GROUP_MUL_LCANCEL; subgroup_of; SUBSET];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
      ASM_SMT_TAC[subgroup_of; SUBSET];
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`(galois_group(subfield_generated (l:B ring) {},
        l) I)`; `group_carrier (inertia_group(subfield_generated (l:B ring)
        {},l) I
        (ring_of_integers l) (P:B->bool))`; `u0:B->B`]
        LEFT_COSET_EQ_SUBGROUP) THEN
      ASM_REWRITE_TAC[left_coset; group_setmul] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY] THEN
        MESON_TAC[]]) in
  let b2b_trace_sum = prove
   (`!(l:B ring) (G:(B->B)group) (rF:(B->B)->complex^N^N) (m:num)
      (H:num->(B->B)->bool) (chi:num->(B->B)->complex) (a:num->int)
      (p:num) (P:B->bool) (j:num).
       number_field l /\
       galois_extension(subfield_generated l {},l) I /\
       G = galois_group(subfield_generated l {},l) I /\
       (!i. i < m
            ==> H i subgroup_of G /\
                group_homomorphism
                 (subgroup_generated G (H i),unit_group complex_ring) (chi i))
                   /\
       (!g. g IN group_carrier G
            ==> ring_matrix_trace complex_ring (rF g) =
                vsum {i | i < m}
                 (\i. Cx(real_of_int(a i)) *
                      inv(Cx(&(CARD(H i)))) *
                      vsum (group_carrier G)
                       (\x. if group_mul G (group_inv G x) (group_mul G g x)
                               IN H i
                            then chi i (group_mul G (group_inv G x)
                                          (group_mul G g x))
                            else Cx(&0)))) /\
       prime p /\ prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P /\
       0 < j
       ==> inv(Cx(&(CARD(group_carrier (inertia_group(subfield_generated (l:B
         ring) {},l) I
        (ring_of_integers l) (P:B->bool)))))) *
           vsum (group_carrier (inertia_group(subfield_generated (l:B ring)
             {},l) I
        (ring_of_integers l) (P:B->bool)))
            (\t. ring_matrix_trace complex_ring
                  (rF (group_mul G (group_pow G (frobenius_element
                    (subfield_generated (l:B ring) {},l) I
         (ring_of_integers l) (P:B->bool)) j) t))) =
           vsum {i | i < m}
            (\i. Cx(real_of_int(a i)) *
                 vsum {v | prime_ideal (ring_of_integers (subring_generated
                   (l:B ring) (fixed_field l ((H:num->(B->B)->bool) i)))) v /\
                           ring_of_num (subring_generated (l:B ring)
                             (fixed_field l ((H:num->(B->B)->bool) i))) p IN v}
                  (\v. if residue_degree (integer_ring,ring_of_integers
                    (subring_generated (l:B ring) (fixed_field l
                    ((H:num->(B->B)->bool) i))))
                            (ring_of_int (subring_generated (l:B ring)
                              (fixed_field l ((H:num->(B->B)->bool) i)))) v
                              divides j
                       then Cx(&(residue_degree
                                  (integer_ring,ring_of_integers
                                    (subring_generated (l:B ring) (fixed_field
                                    l ((H:num->(B->B)->bool) i))))
                                  (ring_of_int (subring_generated (l:B ring)
                                    (fixed_field l ((H:num->(B->B)->bool)
                                    i)))) v)) *
                            artin_local_value ((subring_generated (l:B ring)
                              (fixed_field l ((H:num->(B->B)->bool) i))),l) I
                              (chi i) v pow
                             (j DIV residue_degree
                                     (integer_ring,ring_of_integers
                                       (subring_generated (l:B ring)
                                       (fixed_field l ((H:num->(B->B)->bool)
                                       i))))
                                     (ring_of_int (subring_generated (l:B
                                       ring) (fixed_field l
                                       ((H:num->(B->B)->bool) i)))) v)
                       else Cx(&0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(group_carrier (inertia_group(subfield_generated (l:B
      ring) {},l) I
        (ring_of_integers l) (P:B->bool)))` ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(galois_group(subfield_generated l {},l)
                    (I:B->B))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[FINITE_GALOIS_GROUP];
        REWRITE_TAC[inertia_group] THEN
        SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; subgroup_of]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum {i | i < m}
       (\i. Cx(real_of_int(a i)) *
            (inv(Cx(&(CARD(group_carrier (inertia_group(subfield_generated
              (l:B ring) {},l) I
        (ring_of_integers l) (P:B->bool)))))) *
             vsum (group_carrier (inertia_group(subfield_generated (l:B ring)
               {},l) I
        (ring_of_integers l) (P:B->bool)))
              (\tu. inv(Cx(&(CARD((H:num->(B->B)->bool) i)))) *
                    vsum (group_carrier G)
                     (\x. if group_mul G (group_inv G x)
                               (group_mul G
                                 (group_mul G (group_pow G (frobenius_element
                                   (subfield_generated (l:B ring) {},
                                   l) I
         (ring_of_integers l) (P:B->bool)) j) tu) x)
                               IN H i
                          then (chi:num->(B->B)->complex) i
                                (group_mul G (group_inv G x)
                                 (group_mul G
                                   (group_mul G (group_pow G
                                     (frobenius_element (subfield_generated
                                     (l:B ring) {},l) I
         (ring_of_integers l) (P:B->bool)) j) tu) x))
                          else Cx(&0)))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `(subring_generated (l:B ring) (fixed_field l
        ((H:num->(B->B)->bool) i)))`; `G:(B->B)group`;
                     `(H:num->(B->B)->bool) i`;
                     `(chi:num->(B->B)->complex) i`; `p:num`; `P:B->bool`;
                     `j:num`]
        INV_CARD_INERTIA_MUL_SUM_INDUCED_FROB_POW_MUL_EQ_FINSUM) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN ACCEPT_TAC]] THEN
    SUBGOAL_THEN `group_pow G (frobenius_element (subfield_generated (l:B
      ring) {},l) I
         (ring_of_integers l) (P:B->bool)) j IN group_carrier G` ASSUME_TAC
           THENL
     [MATCH_MP_TAC GROUP_POW THEN
      MP_TAC(ISPECL [`l:B ring`; `p:num`; `P:B->bool`]
        b2a_prime_subfield_below) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                     `l:B ring`;
                     `{x | x IN ring_carrier(ring_of_integers
                              (subfield_generated l {})) /\
                           (x:B) IN P}`; `P:B->bool`]
        NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_carrier (inertia_group(subfield_generated (l:B ring)
      {},l) I
        (ring_of_integers l) (P:B->bool)) SUBSET group_carrier G` ASSUME_TAC
          THENL
     [ASM_REWRITE_TAC[inertia_group] THEN
      SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; subgroup_of];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `inv(Cx(&(CARD(group_carrier (inertia_group(subfield_generated (l:B ring)
       {},l) I
        (ring_of_integers l) (P:B->bool)))))) *
      vsum (group_carrier (inertia_group(subfield_generated (l:B ring) {},l) I
        (ring_of_integers l) (P:B->bool)))
       (\tu. vsum {i | i < m}
        (\i. Cx(real_of_int(a i)) *
             inv(Cx(&(CARD((H:num->(B->B)->bool) i)))) *
             vsum (group_carrier G)
              (\x. if group_mul G (group_inv G x)
                        (group_mul G (group_mul G (group_pow G
                          (frobenius_element (subfield_generated (l:B ring)
                          {},l) I
         (ring_of_integers l) (P:B->bool)) j) tu) x)
                        IN H i
                   then (chi:num->(B->B)->complex) i
                         (group_mul G (group_inv G x)
                          (group_mul G
                            (group_mul G (group_pow G (frobenius_element
                              (subfield_generated (l:B ring) {},l) I
         (ring_of_integers l) (P:B->bool)) j) tu) x))
                   else Cx(&0))))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `tu:B->B` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT; ASSUME
     `FINITE(group_carrier (inertia_group(subfield_generated (l:B ring)
       {},l) I
        (ring_of_integers l) (P:B->bool)))`] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_NUMSEG_LT]; DISCH_THEN SUBST1_TAC]
      THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `tu:B->B` THEN
      DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_AC]) in
  let b2b_inertia_restrict_k = prove
   (`!(k:A ring) (s:A->bool) (p:num) (v:A->bool) (m:A->bool).
       qbar_setting k /\ s subfield_of k /\
       number_field(subfield_generated k s) /\
       galois_extension(subfield_generated (subfield_generated k s)
                          {},
                        subfield_generated k s) I /\
       prime p /\ valuation_lies_over k (v,m) p
       ==> IMAGE (\f x. if x IN s then f x else x)
             (group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m)) =
           group_carrier
            (inertia_group(subfield_generated (subfield_generated k s)
                             {},
                           subfield_generated k s) I
              (ring_of_integers(subfield_generated k s))
              (m INTER
               ring_carrier(ring_of_integers(subfield_generated k s))))`,
    REWRITE_TAC[qbar_setting; PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `valuation_subring (k:A ring) v /\ maximal_ideal (subring_generated k v)
       m /\
      (!n. ring_of_int k n IN m <=> &p divides n)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subfield_generated k s) = (s:A->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `subfield_generated k s:A ring`]
      IN_FINITE_GALOIS_SUBFIELDS_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC QBAR_INERTIA_GROUP_RESTRICTION THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`] THEN ASM_REWRITE_TAC[]) in
  let b2b_frob_restrict_k = prove
   (`!(k:A ring) (s:A->bool) (p:num) (v:A->bool) (m:A->bool) (g:A->A).
       qbar_setting k /\ s subfield_of k /\
       number_field(subfield_generated k s) /\
       galois_extension(subfield_generated (subfield_generated k s)
                          {},
                        subfield_generated k s) I /\
       prime p /\ valuation_lies_over k (v,m) p /\
       is_frobenius_at (subfield_generated k {},k) I (v,m) p g
       ==> prime_ideal (ring_of_integers(subfield_generated k s))
             (m INTER ring_carrier(ring_of_integers(subfield_generated k s))) /\
           ring_of_num (subfield_generated k s) p IN
             m INTER ring_carrier(ring_of_integers(subfield_generated k s)) /\
           (\x. if x IN s then g x else x) IN
             group_carrier
              (galois_group(subfield_generated (subfield_generated k s)
                              {},
                            subfield_generated k s) I) /\
           IMAGE (\x. if x IN s then g x else x)
             (m INTER ring_carrier(ring_of_integers(subfield_generated k s))) =
           m INTER ring_carrier(ring_of_integers(subfield_generated k s)) /\
           (!y. y IN ring_carrier(ring_of_integers(subfield_generated k s))
                ==> ring_sub (subfield_generated k s)
                      ((\x. if x IN s then g x else x) y)
                      (ring_pow (subfield_generated k s) y p) IN
                    m INTER
                    ring_carrier(ring_of_integers(subfield_generated k s)))`,
    REWRITE_TAC[qbar_setting; PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `valuation_subring (k:A ring) v /\ maximal_ideal (subring_generated k v)
       m /\
      (!n. ring_of_int k n IN m <=> &p divides n)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subfield_generated k s) = (s:A->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `subfield_generated k s:A ring`]
      IN_FINITE_GALOIS_SUBFIELDS_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `g:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `s:A->bool`]
      VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x:A. if x IN s then g x else x) IN
      group_carrier(decomposition_group(subfield_generated k {},
                                        subfield_generated k s) I
        (m INTER ring_carrier(ring_of_integers(subfield_generated k s))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                     `s:A->bool`] QBAR_DECOMPOSITION_GROUP_RESTRICTION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; INT_DIVIDES_REFL];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        free_in `g:A->A` (concl th) && free_in `s:A->bool` (concl th) &&
        can (term_match [] `(x:A->A) IN group_carrier(decomposition_group
              (a,b) I q)`) (concl th))) THEN
      SIMP_TAC[CONJUNCT1 DECOMPOSITION_GROUP; IN_ELIM_THM];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        free_in `g:A->A` (concl th) && free_in `s:A->bool` (concl th) &&
        can (term_match [] `(x:A->A) IN group_carrier(decomposition_group
              (a,b) I q)`) (concl th))) THEN
      SIMP_TAC[CONJUNCT1 DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN s /\ x IN ring_carrier(ring_of_integers k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:A->A) x IN ring_carrier(ring_of_integers(subfield_generated k s))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP DECOMPOSITION_GROUP_RING_OF_INTEGERS o
        check (fun th -> free_in `g:A->A` (concl th) &&
                         free_in `s:A->bool` (concl th) &&
                         can (term_match [] `(x:A->A) IN group_carrier
                           (decomposition_group (a,b) I q)`) (concl th))) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED;
                    RING_POW_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k ((g:A->A) x) (ring_pow k x p) =
      ring_sub (ring_of_integers(subfield_generated k s)) (g x)
        (ring_pow (ring_of_integers(subfield_generated k s)) x p)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS; RING_SUB_SUBFIELD_GENERATED;
                  RING_POW_SUBFIELD_GENERATED];
      ASM_SIMP_TAC[RING_SUB; RING_POW]]) in
  let b2b_artin_trace_bridge_k = prove
   (`!(k:A ring) (r:(A->A)->complex^N^N) (s:A->bool) (F:A ring)
      (rF:(A->A)->complex^N^N) (p:num) (v:A->bool) (m:A->bool) (g:A->A)
      (j:num).
       qbar_setting k /\ s subfield_of k /\
       (F:A ring) = subfield_generated k s /\ number_field (F:A ring) /\
       galois_extension(subfield_generated (F:A ring) {},F) I /\
       group_homomorphism
        (galois_group(subfield_generated (F:A ring) {},F) I,
         general_linear_group complex_ring) rF /\
       (!g. g IN group_carrier
                 (galois_group(subfield_generated k {},k) I)
            ==> r g = rF (\x. if x IN s then g x else x)) /\
       prime p /\ valuation_lies_over k (v,m) p /\
       is_frobenius_at (subfield_generated k {},k) I (v,m) p g
       ==> ds_invariants_trace complex_ring
             (inertia_group (subfield_generated k {},k) I
                (subring_generated k v) m) r
             (group_pow (galois_group(subfield_generated k {},k) I)
                g j) =
           inv(Cx(&(CARD(group_carrier
             (inertia_group(subfield_generated (F:A ring) {},F) I
                (ring_of_integers F)
                (m INTER ring_carrier(ring_of_integers F))))))) *
           vsum (group_carrier
             (inertia_group(subfield_generated (F:A ring) {},F) I
                (ring_of_integers F)
                (m INTER ring_carrier(ring_of_integers F))))
            (\t. ring_matrix_trace complex_ring
                  (rF (group_mul
                        (galois_group(subfield_generated (F:A ring)
                                       {},F) I)
                        (group_pow
                          (galois_group(subfield_generated (F:A ring)
                                         {},F) I)
                          (frobenius_element(subfield_generated (F:A ring)
                                              {},F) I
                             (ring_of_integers F)
                             (m INTER ring_carrier(ring_of_integers F))) j)
                        t)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      rhs(concl th) = `subfield_generated (k:A ring) s`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `p:num`; `v:A->bool`;
                   `m:A->bool`; `g:A->A`] b2b_frob_restrict_k) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `p:num`; `v:A->bool`;
                   `m:A->bool`] b2b_inertia_restrict_k) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:A->A) IN group_carrier
                  (galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `is_frobenius_at (subfield_generated k {},k) I
                     (v,m) p (g:A->A)` THEN
      SIMP_TAC[is_frobenius_at; CONJUNCT1 DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `ring_carrier(subfield_generated k s) = (s:A->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `subfield_generated k s:A ring`]
      IN_FINITE_GALOIS_SUBFIELDS_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. (\x. if x IN s
               then group_pow (galois_group(subfield_generated k {},k)
                 I)
                      g n x
               else x) =
          group_pow (galois_group(subfield_generated k {},
                                  subfield_generated k s) I)
            (\x. if x IN s then (g:A->A) x else x) n`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `s:A->bool`]
        GALOIS_GROUP_RESTRICTION_HOMOMORPHISM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o CONJUNCT1) THEN
      DISCH_THEN(MP_TAC o SPECL [`g:A->A`; `n:num`]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ds_invariants_trace complex_ring
       (inertia_group(subfield_generated (subfield_generated k s)
                        {},
                      subfield_generated k s) I
          (ring_of_integers(subfield_generated k s))
          (m INTER ring_carrier(ring_of_integers(subfield_generated k s))))
       (rF:(A->A)->complex^N^N)
       (group_pow (galois_group(subfield_generated (subfield_generated k s)
                                  {},
                                subfield_generated k s) I)
          (\x. if x IN s then (g:A->A) x else x) j)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC b2b_invariants_trace_restrict THEN
      EXISTS_TAC `\f:A->A x:A. if x IN s then f x else x` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `f:A->A` (concl th)))
          THEN
        REWRITE_TAC[inertia_group] THEN
        MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
        REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW]];
      MP_TAC(ISPECL [`subfield_generated k s:A ring`;
                     `rF:(A->A)->complex^N^N`; `p:num`;
                     `m INTER ring_carrier(ring_of_integers(subfield_generated
                       k s)):A->bool`;
                     `\x:A. if x IN s then (g:A->A) x else x`; `j:num`]
        b2b_frob_pow_invariants_trace) THEN
      ASM_REWRITE_TAC[]]) in
  let b2b_artin_coeff_prime_pow_newton = prove
   (`!(k:A ring) (r:(A->A)->complex^N^N) (s:A->bool) (l:A ring)
      (G:(A->A)group) (rF:(A->A)->complex^N^N) (m:num)
      (H:num->(A->A)->bool) (chi:num->(A->A)->complex) (a:num->int) (p:num).
       qbar_setting k /\ s subfield_of k /\ l = subfield_generated k s /\
       (!g. g IN group_carrier
                 (galois_group(subfield_generated k {},k) I)
            ==> r g = rF (\x. if x IN s then g x else x)) /\
       group_homomorphism(G,general_linear_group complex_ring) rF /\
       number_field l /\
       galois_extension(subfield_generated l {},l) I /\
       G = galois_group(subfield_generated l {},l) I /\
       (!i. i < m
            ==> H i subgroup_of G /\
                group_homomorphism
                 (subgroup_generated G (H i),unit_group complex_ring) (chi i))
                   /\
       (!g. g IN group_carrier G
            ==> ring_matrix_trace complex_ring (rF g) =
                vsum {i | i < m}
                 (\i. Cx(real_of_int(a i)) *
                      inv(Cx(&(CARD(H i)))) *
                      vsum (group_carrier G)
                       (\x. if group_mul G (group_inv G x) (group_mul G g x)
                               IN H i
                            then chi i (group_mul G (group_inv G x)
                                          (group_mul G g x))
                            else Cx(&0)))) /\
       prime p
       ==> !n. Cx(&n) * artin_coeff_prime_pow k r p n =
               vsum (1..n)
                (\j. (
         vsum {i | i < m}
                   (\i. Cx(real_of_int(a i)) *
                        vsum {v | prime_ideal (ring_of_integers
                          (subring_generated (l:A ring) (fixed_field l
                          ((H:num->(A->A)->bool) i)))) v /\
                                  ring_of_num (subring_generated (l:A ring)
                                    (fixed_field l ((H:num->(A->A)->bool) i)))
                                    p IN v}
                         (\v. if residue_degree (integer_ring,ring_of_integers
                           (subring_generated (l:A ring) (fixed_field l
                           ((H:num->(A->A)->bool) i))))
                                   (ring_of_int (subring_generated (l:A ring)
                                     (fixed_field l ((H:num->(A->A)->bool)
                                     i)))) v divides j
                              then Cx(&(residue_degree
                                         (integer_ring,ring_of_integers
                                        (subring_generated (l:A ring)
                                        (fixed_field l ((H:num->(A->A)->bool)
                                        i))))
                                         (ring_of_int (subring_generated (l:A
                                        ring) (fixed_field l
                                        ((H:num->(A->A)->bool) i)))) v)) *
                                   artin_local_value ((subring_generated (l:A
                                     ring) (fixed_field l
                                     ((H:num->(A->A)->bool) i))),l) I (chi i)
                                     v pow
                                    (j DIV residue_degree
                                            (integer_ring,ring_of_integers
                                        (subring_generated (l:A ring)
                                        (fixed_field l ((H:num->(A->A)->bool)
                                        i))))
                                            (ring_of_int (subring_generated
                                        (l:A ring) (fixed_field l
                                        ((H:num->(A->A)->bool) i)))) v)
                              else Cx(&0)))) * artin_coeff_prime_pow k r p (n
                                - j))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      rhs(concl th) = `subfield_generated (k:A ring) s`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "G")) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`] LT_FROBENIUS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC
     `vm = @(vm:(A->bool)#(A->bool)).
             ?s. valuation_lies_over k vm p /\
                 is_frobenius_at (subfield_generated k {},k) I
                   vm p s` THEN
    SUBGOAL_THEN
     `?s0:A->A. valuation_lies_over k (vm:(A->bool)#(A->bool)) p /\
                is_frobenius_at (subfield_generated k {},k) I
                  vm p s0`
    MP_TAC THENL
     [EXPAND_TAC "vm" THEN CONV_TAC SELECT_CONV THEN
      REWRITE_TAC[EXISTS_PAIR_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s0:A->A` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `g = @s:A->A. is_frobenius_at (subfield_generated k {},k) I
                     vm p s` THEN
    SUBGOAL_THEN
     `is_frobenius_at (subfield_generated k {},k) I vm p (g:A->A)`
    ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `s0:A->A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `vm:(A->bool)#(A->bool)` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool`
     (X_CHOOSE_THEN `w:A->bool` SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `p:num`; `v:A->bool`;
                   `w:A->bool`; `g:A->A`] b2b_frob_restrict_k) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[NUMSEG_CLAUSES; ARITH; VSUM_CLAUSES; COMPLEX_MUL_LZERO;
                  COMPLEX_VEC_0];
      FIRST_X_ASSUM(K ALL_TAC)] THEN
    MP_TAC(SPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `p:num`; `n:num`]
      ARTIN_COEFF_PRIME_POW_SUC) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `s:A->bool`;
                   `subfield_generated k s:A ring`; `rF:(A->A)->complex^N^N`;
                   `p:num`; `v:A->bool`; `w:A->bool`; `g:A->A`; `j:num`]
      b2b_artin_trace_bridge_k) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated k s:A ring`;
      `galois_group(subfield_generated (subfield_generated k s)
                      {},
                    subfield_generated k s) I:(A->A)group`;
      `rF:(A->A)->complex^N^N`; `m:num`; `H:num->(A->A)->bool`;
      `chi:num->(A->A)->complex`; `a:num->int`; `p:num`;
      `w INTER ring_carrier(ring_of_integers(subfield_generated k s)):A->bool`;
      `j:num`] b2b_trace_sum) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `1 <= j ==> 0 < j`]; DISCH_THEN ACCEPT_TAC]) in
  let b2b_newton_series_mul = prove
   (`!(t:num->complex) (t':num->complex) (h:num->complex) (h':num->complex)
      (X:complex) (b:complex) (b':complex).
       h 0 = Cx(&1) /\ h' 0 = Cx(&1) /\
       (!n. Cx(&n) * h n = vsum (1..n) (\i. t i * h(n - i))) /\
       (!n. Cx(&n) * h' n = vsum (1..n) (\i. t' i * h'(n - i))) /\
       ((\e. h e * X pow e) sums b) (from 0) /\
       summable (from 0) (\e. lift(norm(h e * X pow e))) /\
       ((\e. h' e * X pow e) sums b') (from 0) /\
       summable (from 0) (\e. lift(norm(h' e * X pow e)))
       ==> ?h''. h'' 0 = Cx(&1) /\
                 (!n. Cx(&n) * h'' n =
                      vsum (1..n) (\i. (t i + t' i) * h''(n - i))) /\
                 ((\e. h'' e * X pow e) sums (b * b')) (from 0) /\
                 summable (from 0) (\e. lift(norm(h'' e * X pow e)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `\n. vsum (0..n) (\a. (h:num->complex) a * h'(n - a))` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL; COMPLEX_MUL_LID];
      MATCH_MP_TAC artin_newton_seq_add THEN ASM_REWRITE_TAC[];
      ALL_TAC; ALL_TAC] THEN
    (SUBGOAL_THEN
      `!n. vsum (0..n) (\i. ((h:num->complex) i * X pow i) *
                            (h'(n - i) * X pow (n - i))) =
           vsum (0..n) (\a. h a * h'(n - a)) * X pow n`
     ASSUME_TAC THENL
      [GEN_TAC THEN SIMP_TAC[FINITE_NUMSEG; GSYM VSUM_COMPLEX_RMUL] THEN
       MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
       REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
       SUBGOAL_THEN `(X:complex) pow n = X pow i * X pow (n - i)`
       SUBST1_TAC THENL
        [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN
         ASM_ARITH_TAC;
         CONV_TAC COMPLEX_RING];
       ALL_TAC] THEN
     MP_TAC(ISPECL [`\e. (h:num->complex) e * X pow e`;
                    `\e. (h':num->complex) e * X pow e`;
                    `b:complex`; `b':complex`] b2b_complex_series_mul_abs) THEN
     ASM_REWRITE_TAC[] THEN SIMP_TAC[])) in
  let b2b_newton_series_one =
    let b2b_sums_delta0 = prove
     (`!f:num->real^N. (!n. ~(n = 0) ==> f n = vec 0)
                       ==> (f sums f 0) (from 0)`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`f:num->real^N`; `{0}`; `from 0`]
        SERIES_FINITE_SUPPORT) THEN
      REWRITE_TAC[IN_FROM; LE_0; IN_SING;
                  NOT_IN_EMPTY] THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `{0} INTER from 0 = {0}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; NOT_IN_EMPTY; IN_FROM;
                    LE_0]; ALL_TAC] THEN
      REWRITE_TAC[FINITE_SING; VSUM_SING]) in
    prove
   (`!(X:complex) (t:num->complex).
       (!j. t j = Cx(&0))
       ==> ?h. h 0 = Cx(&1) /\
               (!n. Cx(&n) * h n = vsum (1..n) (\i. t i * h(n - i))) /\
               ((\e. h e * X pow e) sums Cx(&1)) (from 0) /\
               summable (from 0) (\e. lift(norm(h e * X pow e)))`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `\n:num. if n = 0 then Cx(&1) else Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
      MP_TAC(ISPEC
       `\e. (if e = 0 then Cx(&1) else Cx(&0)) * (X:complex) pow e`
         b2b_sums_delta0) THEN
      REWRITE_TAC[complex_pow; COMPLEX_MUL_LID] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      REWRITE_TAC[summable] THEN EXISTS_TAC `lift(&1)` THEN
      MP_TAC(ISPEC
       `\e. lift(norm((if e = 0 then Cx(&1) else Cx(&0)) *
                      (X:complex) pow e))` b2b_sums_delta0) THEN
      REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; COMPLEX_NORM_CX;
                  REAL_ABS_NUM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_NORM_0; LIFT_NUM]]) in
  let b2b_newton_series_pow = prove
   (`!(t:num->complex) (h:num->complex) (X:complex) (b:complex).
       h 0 = Cx(&1) /\
       (!n. Cx(&n) * h n = vsum (1..n) (\i. t i * h(n - i))) /\
       ((\e. h e * X pow e) sums b) (from 0) /\
       summable (from 0) (\e. lift(norm(h e * X pow e)))
       ==> !d. ?h'. h' 0 = Cx(&1) /\
                    (!n. Cx(&n) * h' n =
                         vsum (1..n) (\i. (Cx(&d) * t i) * h'(n - i))) /\
                    ((\e. h' e * X pow e) sums (b pow d)) (from 0) /\
                    summable (from 0) (\e. lift(norm(h' e * X pow e)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
     [MP_TAC(ISPECL [`X:complex`; `\i:num. Cx(&0)`] b2b_newton_series_one) THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; complex_pow];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `h1:num->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`t:num->complex`; `\i. Cx(&d) * (t:num->complex) i`;
                   `h:num->complex`; `h1:num->complex`; `X:complex`;
                   `b:complex`; `(b:complex) pow d`] b2b_newton_series_mul) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h2:num->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `h2:num->complex` THEN ASM_REWRITE_TAC[complex_pow] THEN
    SUBGOAL_THEN
     `!i. Cx(&(SUC d)) * (t:num->complex) i = t i + Cx(&d) * t i`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN CONV_TAC COMPLEX_RING) in
  let b2b_newton_series_cproduct = prove
   (`!(S:num->bool) (d:num->num) (t:num->num->complex) (h:num->num->complex)
      (X:complex) (b:num->complex).
       FINITE S /\
       (!i. i IN S
            ==> h i 0 = Cx(&1) /\
                (!n. Cx(&n) * h i n = vsum (1..n) (\j. t i j * h i (n - j))) /\
                ((\e. h i e * X pow e) sums b i) (from 0) /\
                summable (from 0) (\e. lift(norm(h i e * X pow e))))
       ==> ?H. H 0 = Cx(&1) /\
               (!n. Cx(&n) * H n =
                    vsum (1..n)
                     (\j. vsum S (\i. Cx(&(d i)) * t i j) * H(n - j))) /\
               ((\e. H e * X pow e) sums cproduct S (\i. b i pow d i))
                 (from 0) /\
               summable (from 0) (\e. lift(norm(H e * X pow e)))`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC
      THEN
    REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`S:num->bool`,`S:num->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_THEN(K ALL_TAC) THEN
      MP_TAC(ISPECL [`X:complex`;
                     `\j. vsum {} (\i. Cx(&((d:num->num) i)) *
                                       (t:num->num->complex) i j)`]
        b2b_newton_series_one) THEN
      REWRITE_TAC[VSUM_CLAUSES; CPRODUCT_CLAUSES; COMPLEX_VEC_0];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i0:num`; `S:num->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `H1:num->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`(t:num->num->complex) i0`; `(h:num->num->complex) i0`;
                   `X:complex`; `(b:num->complex) i0`]
      b2b_newton_series_pow) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `H0:num->complex` STRIP_ASSUME_TAC o
      SPEC `(d:num->num) i0`) THEN
    MP_TAC(ISPECL
     [`\j. Cx(&((d:num->num) i0)) * (t:num->num->complex) i0 j`;
      `\j. vsum S (\i. Cx(&((d:num->num) i)) * (t:num->num->complex) i j)`;
      `H0:num->complex`; `H1:num->complex`; `X:complex`;
      `(b:num->complex) i0 pow (d:num->num) i0`;
      `cproduct S (\i. (b:num->complex) i pow (d:num->num) i)`]
      b2b_newton_series_mul) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `H2:num->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `H2:num->complex` THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES; VSUM_CLAUSES]) in
  let b2b_newton_local_identity = prove
   (`!(m:num) (a:num->int) (tr:num->num->complex) (h:num->num->complex)
      (B:num->complex) (g:num->complex) (A:complex) (X:complex).
       (!i. i < m
            ==> h i 0 = Cx(&1) /\
                (!n. Cx(&n) * h i n = vsum (1..n) (\j. tr i j * h i (n - j))) /\
                ((\e. h i e * X pow e) sums B i) (from 0) /\
                summable (from 0) (\e. lift(norm(h i e * X pow e)))) /\
       g 0 = Cx(&1) /\
       (!n. Cx(&n) * g n =
            vsum (1..n)
             (\j. vsum {i | i < m} (\i. Cx(real_of_int(a i)) * tr i j) *
                  g(n - j))) /\
       ((\e. g e * X pow e) sums A) (from 0)
       ==> A * cproduct {i | i < m}
                 (\i. B i pow num_of_int(int_max (--(a i)) (&0))) =
           cproduct {i | i < m} (\i. B i pow num_of_int(int_max (a i) (&0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`{i:num | i < m}`; `\i:num. num_of_int(int_max
      (--((a:num->int) i)) (&0))`;
                   `tr:num->num->complex`; `h:num->num->complex`; `X:complex`;
                   `B:num->complex`] b2b_newton_series_cproduct) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Hm:num->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`{i:num | i < m}`; `\i:num. num_of_int(int_max
      ((a:num->int) i) (&0))`;
                   `tr:num->num->complex`; `h:num->num->complex`; `X:complex`;
                   `B:num->complex`] b2b_newton_series_cproduct) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Hp:num->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(\n. vsum (0..n) (\k. (g:num->complex) k * Hm(n - k))) = Hp`
    ASSUME_TAC THENL
     [MATCH_MP_TAC artin_newton_seq_unique THEN
      EXISTS_TAC
       `\j. vsum {i | i < m}
             (\i. Cx(&(num_of_int(int_max ((a:num->int) i) (&0)))) *
                  (tr:num->num->complex) i j)` THEN
      ASM_REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL; COMPLEX_MUL_LID] THEN
      MP_TAC(ISPECL
       [`\j. vsum {i | i < m}
              (\i. Cx(real_of_int((a:num->int) i)) *
                   (tr:num->num->complex) i j)`;
        `\j. vsum {i | i < m}
              (\i. Cx(&(num_of_int(int_max (--((a:num->int) i)) (&0)))) *
                   (tr:num->num->complex) i j)`;
        `g:num->complex`; `Hm:num->complex`] artin_newton_seq_add) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[FINITE_NUMSEG_LT; GSYM VSUM_ADD; GSYM COMPLEX_ADD_RDISTRIB] THEN
      SUBGOAL_THEN
       `!i. Cx(real_of_int((a:num->int) i)) +
            Cx(&(num_of_int(int_max (--(a i)) (&0)))) =
            Cx(&(num_of_int(int_max (a i) (&0))))`
       (fun th -> REWRITE_TAC[th]) THEN
      GEN_TAC THEN REWRITE_TAC[GSYM CX_ADD; CX_INJ] THEN
      SIMP_TAC[GSYM int_of_num_th; INT_OF_NUM_OF_INT;
               INT_ARITH `&0:int <= int_max x (&0)`; GSYM int_add_th] THEN
      AP_TERM_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC b2b_complex_series_mul_unique THEN
    MAP_EVERY EXISTS_TAC [`\e. (g:num->complex) e * X pow e`;
                          `\e. (Hm:num->complex) e * X pow e`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!n. vsum (0..n) (\i. ((g:num->complex) i * X pow i) *
                           (Hm(n - i) * X pow (n - i))) =
          vsum (0..n) (\k. g k * Hm(n - k)) * X pow n`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN SIMP_TAC[FINITE_NUMSEG; GSYM VSUM_COMPLEX_RMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(X:complex) pow n = X pow i * X pow (n - i)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN
        ASM_ARITH_TAC;
        CONV_TAC COMPLEX_RING];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && is_abs(lhs(concl th)))) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[]]) in
  let b2b_artin_local_term = prove
   (`!(k:A ring) (r:(A->A)->complex^N^N) (p:num) (z:complex) (e:num).
       prime p
       ==> artin_coeff k r (p EXP e) / Cx(&(p EXP e)) cpow z =
           artin_coeff_prime_pow k r p e * inv(Cx(&p) cpow z) pow e`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[CPOW_NUM_EXP; complex_div; COMPLEX_POW_INV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_CASES_TAC `e = 0` THEN ASM_SIMP_TAC[ARTIN_COEFF_PRIME_POW] THEN
    ASM_REWRITE_TAC[EXP; ARTIN_COEFF_1; ARTIN_COEFF_PRIME_POW_0]) in
  let (newton_maj_sum,newton_majorant,ds_invariants_image_group,
    ds_invariants_trace_finite_image_bound,qbar_inertia_normal_dec_l,
    frobenius_pow_inertia_trace_bound,artin_coeff_prime_pow_bound,
    artin_coeff_norm_bound,summable_dirichlet_rpow_bound,tau_local_bound_pib,
    rpow_num_pow_pib,pib_induct,product_index_rpow_bound) =
    let newton_maj_sum = prove
     (`!(D:num) (j:num).
         &D * sum(0..j) (\m. &(m + 1) pow D) <= &(j + 1) * &(j + 2) pow D`,
      SUBGOAL_THEN
       `!(D:num) (x:real). &0 <= x ==> (x + &D) * x pow D <= x * (x + &1) pow D`
      ASSUME_TAC THENL
       [INDUCT_TAC THEN
        REWRITE_TAC[real_pow; REAL_ADD_RID; REAL_MUL_RID; REAL_LE_REFL] THEN
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `((x:real) + &1) * (x + &D) * x pow D` THEN CONJ_TAC THENL
         [REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
          SUBGOAL_THEN `&0 <= &D * (x:real) pow D` MP_TAC THENL
           [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_POW_LE]; ALL_TAC] THEN
          REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC `((x:real) + &1) * x * (x + &1) pow D` THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
            ASM_REAL_ARITH_TAC;
            REAL_ARITH_TAC]];
        ALL_TAC] THEN
      GEN_TAC THEN INDUCT_TAC THENL
       [REWRITE_TAC[SUM_SING_NUMSEG; ADD_CLAUSES; REAL_POW_ONE] THEN
        FIRST_ASSUM(MP_TAC o SPECL [`D:num`; `&1:real`]) THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_ONE] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
      REWRITE_TAC[ARITH_RULE `SUC j + 1 = j + 2 /\ SUC j + 2 = (j + 2) + 1`]
        THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`D:num`; `&(j + 2):real`]) THEN
      REWRITE_TAC[REAL_POS] THEN
      SUBGOAL_THEN `&0 <= (&(j + 2):real) pow D` MP_TAC THENL
       [SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
      REAL_ARITH_TAC) in
    let newton_majorant = prove
     (`!(t:num->complex) (h:num->complex) (D:num).
         h 0 = Cx(&1) /\
         (!j. Cx(&(SUC j)) * h(SUC j) =
              vsum(1..SUC j) (\i. t i * h(SUC j - i))) /\
         (!i. 1 <= i ==> norm(t i) <= &D)
         ==> !e. norm(h e) <= &(e + 1) pow D`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN
      X_GEN_TAC `e:num` THEN
      STRUCT_CASES_TAC(SPEC `e:num` num_CASES) THEN DISCH_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_NORM_CX; ADD_CLAUSES; REAL_POW_ONE;
                        REAL_ABS_NUM; REAL_LE_REFL];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `&(SUC n) * norm(h(SUC n):complex) <= &D * sum(0..n) (\m. &(m + 1) pow
         D)`
      MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o AP_TERM `norm:complex->real` o SPEC `n:num`) THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `sum(1..SUC n) (\i. &D * &((SUC n - i) + 1) pow D)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG]
             THEN
          X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL]
            THEN
          MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
          CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[SUM_LMUL] THEN AP_TERM_TAC
            THEN
        MP_TAC(ISPECL [`\m. (&(m + 1):real) pow D`; `0`; `n:num`]
                      SUM_REFLECT) THEN
        REWRITE_TAC[LT; SUB_0] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`1`; `\i. (&((SUC n - i) + 1):real) pow D`; `0`; `n:num`]
                      SUM_OFFSET) THEN
        REWRITE_TAC[ADD_CLAUSES; GSYM ADD1] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`D:num`; `n:num`] newton_maj_sum) THEN
      REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_ADD] THEN
      REPEAT DISCH_TAC THEN
      MATCH_MP_TAC(ISPEC `(&n:real) + &1` REAL_LE_LCANCEL_IMP) THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]) in
    let ds_invariants_image_group = prove
     (`!(a:R ring) (G:K group) (h:K->bool) (r:K->R^N^N) (g:K).
         group_homomorphism(G,general_linear_group a) r /\ h subgroup_of G
         ==> ds_invariants a (subgroup_generated G h) r =
             ds_invariants a
               (subgroup_generated (general_linear_group a) (IMAGE r h))
               (\x:R^N^N. x) /\
             ds_invariants_trace a (subgroup_generated G h) r g =
             ds_invariants_trace a
               (subgroup_generated (general_linear_group a) (IMAGE r h))
               (\x:R^N^N. x) (r g)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `IMAGE (r:K->R^N^N) h subgroup_of general_linear_group a`
      ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ds_invariants a (subgroup_generated G h) (r:K->R^N^N) =
        ds_invariants a
          (subgroup_generated (general_linear_group a) (IMAGE r h))
          (\x:R^N^N. x)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[ds_invariants; group_invariants;
                     CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        REWRITE_TAC[FORALL_IN_IMAGE; matrix_action];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[ds_invariants_trace] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; matrix_action]) in
    let ds_invariants_trace_finite_image_bound = prove
     (`!(G:K group) (h:K->bool) (r:K->complex^N^N) (g:K).
         group_homomorphism(G,general_linear_group complex_ring) r /\
         FINITE(IMAGE r (group_carrier G)) /\ h subgroup_of G /\
         g IN group_carrier G /\
         (!v. v IN ds_invariants complex_ring (subgroup_generated G h) r
              ==> matrix_action complex_ring r g v IN
                  ds_invariants complex_ring (subgroup_generated G h) r)
         ==> norm(ds_invariants_trace complex_ring (subgroup_generated G h) r g)
             <= sum (IMAGE r (group_carrier G))
                    (\X. norm(ring_matrix_trace complex_ring X))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `G:K group`; `h:K->bool`;
                     `r:K->complex^N^N`; `g:K`] ds_invariants_image_group) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `IMAGE (r:K->complex^N^N) h subgroup_of general_linear_group
         complex_ring`
      ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
      SUBGOAL_THEN `(h:K->bool) SUBSET group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
      SUBGOAL_THEN `FINITE(IMAGE (r:K->complex^N^N) h)` ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `IMAGE (r:K->complex^N^N) (group_carrier G)` THEN
        ASM_SIMP_TAC[IMAGE_SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(CARD(IMAGE (r:K->complex^N^N) h) = 0)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[CARD_EQ_0; IMAGE_EQ_EMPTY] THEN
        ASM_SMT_TAC[subgroup_of; NOT_IN_EMPTY];
        ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      MP_TAC(ISPECL [`complex_ring`;
                     `general_linear_group complex_ring:(complex^N^N) group`;
                     `IMAGE (r:K->complex^N^N) h`; `\x:complex^N^N. x`;
                     `(r:K->complex^N^N) g`]
                    TRACE_RESTRICT_INVARIANTS_EQ_INV_CARD_MUL_SUM_TRACE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[FIELD_COMPLEX_RING; GROUP_HOMOMORPHISM_ID;
                        COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM] THEN
        ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN CONJ_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `matrix_action complex_ring (\x:complex^N^N. x) ((r:K->complex^N^N)
           g) =
          matrix_action complex_ring r g`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; matrix_action]; ALL_TAC] THEN
        FIRST_X_ASSUM(fun th -> MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
        ALL_TAC] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_INV; COMPLEX_RING_OF_NUM;
                   COMPLEX_RING_SUM] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX;
                  REAL_ABS_NUM] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `inv(&(CARD(IMAGE (r:K->complex^N^N) h))) *
        sum (IMAGE r h) (\t:complex^N^N.
          sum (IMAGE r (group_carrier G))
              (\X. norm(ring_matrix_trace complex_ring X)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS]
         THEN
        MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
        X_GEN_TAC `u:K` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group complex_ring)
            ((r:K->complex^N^N) g) (r u) = r(group_mul G g u)`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[group_homomorphism; SUBSET]; ALL_TAC] THEN
        MP_TAC(ISPECL
         [`{(r:K->complex^N^N)(group_mul G g u)}`;
          `IMAGE (r:K->complex^N^N) (group_carrier G)`;
          `\X:complex^N^N. norm(ring_matrix_trace complex_ring X)`]
         SUM_SUBSET_SIMPLE) THEN
        ASM_REWRITE_TAC[SUM_SING; NORM_POS_LE; SING_SUBSET; EMPTY_SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        ASM_SMT_TAC[GROUP_MUL; SUBSET];
        ALL_TAC] THEN
      ASM_SIMP_TAC[SUM_CONST; REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_OF_NUM_EQ;
                   REAL_MUL_LID; REAL_LE_REFL]) in
    let qbar_inertia_normal_dec_l = prove
     (`!(l:B ring) v m.
            ring_char l = 0 /\
            algebraic_extension(subfield_generated l {},l) I /\
            valuation_subring l v /\ maximal_ideal (subring_generated l v) m
            ==> group_carrier
                 (inertia_group(subfield_generated l {},l) I
                   (subring_generated l v) m) normal_subgroup_of
                decomposition_group(subfield_generated l {},l) I
                  (m INTER ring_carrier(ring_of_integers l))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
        ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC INERTIA_GROUP_NORMAL_SUBGROUP THEN
      REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
      MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
      MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
      EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]) in
    let frobenius_pow_inertia_trace_bound = prove
     (`!(k:A ring) (r:(A->A)->complex^N^N) p v m s i.
         qbar_setting k /\
         group_homomorphism
          (galois_group(subfield_generated k {},k) I,
           general_linear_group complex_ring) r /\
         FINITE(IMAGE r (group_carrier
                          (galois_group(subfield_generated k {},k)
                            I))) /\
         prime p /\ valuation_lies_over k (v,m) p /\
         is_frobenius_at (subfield_generated k {},k) I (v,m) p s
         ==> norm(ds_invariants_trace complex_ring
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m) r
                   (group_pow (galois_group(subfield_generated k {},k)
                     I)
                      s i))
             <= sum (IMAGE r (group_carrier
                       (galois_group(subfield_generated k {},k) I)))
                    (\X. norm(ring_matrix_trace complex_ring X))`,
      REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over])
          THEN
      MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                     `s:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(s:A->A) IN group_carrier
                     (galois_group(subfield_generated k {},k) I)`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(s:A->A) IN group_carrier
            (decomposition_group(subfield_generated k {},k) I
               (m INTER ring_carrier(ring_of_integers k)))` THEN
        SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
        qbar_inertia_normal_dec_l) THEN
      ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `group_carrier(inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m) subgroup_of
        galois_group(subfield_generated k {},k) (I:A->A)`
      ASSUME_TAC THENL
       [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
      SUBGOAL_THEN
       `inertia_group (subfield_generated k {},k) I
          (subring_generated k v) m =
        subgroup_generated (galois_group(subfield_generated k {},k) I)
          (group_carrier(inertia_group (subfield_generated k {},k)
                          (I:A->A) (subring_generated k v) m))`
      SUBST1_TAC THENL
       [REWRITE_TAC[inertia_group; SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
        ALL_TAC] THEN
      MATCH_MP_TAC ds_invariants_trace_finite_image_bound THEN
      ASM_SIMP_TAC[GROUP_POW] THEN X_GEN_TAC `x:num->complex` THEN
      REWRITE_TAC[ds_invariants] THEN
      SUBGOAL_THEN
       `!H:(A->A) group.
          group_carrier
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m) subgroup_of H
          ==> group_invariants
                (subgroup_generated H
                  (group_carrier(inertia_group (subfield_generated k {},k)
                      I (subring_generated k v) m)))
                (free_module complex_ring {i | i < dimindex(:N)})
                (matrix_action complex_ring (r:(A->A)->complex^N^N)) =
              group_invariants
                (inertia_group (subfield_generated k {},k) I
                   (subring_generated k v) m)
                (free_module complex_ring {i | i < dimindex(:N)})
                (matrix_action complex_ring r)`
      ASSUME_TAC THENL
       [SIMP_TAC[group_invariants; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `group_carrier(inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m) subgroup_of
        galois_group(subfield_generated k {},k) (I:A->A)`)]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `decomposition_group(subfield_generated k {},k) (I:A->A)
          (m INTER ring_carrier(ring_of_integers k))`) THEN
      ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
      MATCH_MP_TAC GROUP_INVARIANTS_NORMAL THEN EXISTS_TAC `complex_ring` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MODULE_MATRIX_ACTION THEN
        REWRITE_TAC[decomposition_group] THEN
        MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `group_pow (galois_group(subfield_generated k {},k) (I:A->A))
            s i =
          group_pow (decomposition_group(subfield_generated k {},k) I
                       (m INTER ring_carrier(ring_of_integers k))) s i`
        SUBST1_TAC THENL
         [REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED];
          MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[]]]) in
    let artin_coeff_prime_pow_bound = prove
     (`!(k:A ring) (r:(A->A)->complex^N^N).
         qbar_setting k /\
         group_homomorphism
          (galois_group(subfield_generated k {},k) I,
           general_linear_group complex_ring) r /\
         FINITE(IMAGE r (group_carrier
                          (galois_group(subfield_generated k {},k) I)))
         ==> ?D. !p e. prime p
                       ==> norm(artin_coeff_prime_pow k r p e) <= &(e + 1) pow
                         D`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPEC
       `sum (IMAGE (r:(A->A)->complex^N^N)
              (group_carrier(galois_group(subfield_generated k {},k)
                I)))
            (\X. norm(ring_matrix_trace complex_ring X))` REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `D:num` THEN DISCH_TAC THEN
      X_GEN_TAC `p:num` THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC
        THEN
      MP_TAC(ISPECL [`k:A ring`; `p:num`] LT_FROBENIUS_EXISTS) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `s:A->A`] THEN STRIP_TAC
        THEN
      MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `p:num`]
        ARTIN_COEFF_PRIME_POW_SUC) THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      ABBREV_TAC
       `VM = @(vm:(A->bool)#(A->bool)).
               ?s. valuation_lies_over k vm p /\
                   is_frobenius_at (subfield_generated k {},k) I
                     vm p s` THEN
      ABBREV_TAC
       `S0 = @s:A->A. is_frobenius_at (subfield_generated k {},k) I
                        VM p s` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `?s:A->A. valuation_lies_over k VM p /\
                 is_frobenius_at (subfield_generated k {},k) I VM p s`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "VM" THEN CONV_TAC SELECT_CONV THEN
        EXISTS_TAC `(v:A->bool,m:A->bool)` THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `is_frobenius_at (subfield_generated k {},k) I VM p (S0:A->A)`
      ASSUME_TAC THENL
       [EXPAND_TAC "S0" THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC newton_majorant THEN
      EXISTS_TAC
       `\i. ds_invariants_trace complex_ring
              (inertia_group (subfield_generated k {},k) I
                 (subring_generated k (FST VM)) (SND VM))
              (r:(A->A)->complex^N^N)
              (group_pow (galois_group(subfield_generated k {},k) I)
                 S0 i)` THEN
      ASM_REWRITE_TAC[ARTIN_COEFF_PRIME_POW_0] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum (IMAGE (r:(A->A)->complex^N^N)
              (group_carrier(galois_group(subfield_generated k {},k)
                I)))
            (\X. norm(ring_matrix_trace complex_ring X))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `p:num`;
                     `FST(VM:(A->bool)#(A->bool))`;
                     `SND(VM:(A->bool)#(A->bool))`; `S0:A->A`; `i:num`]
        frobenius_pow_inertia_trace_bound) THEN
      ASM_REWRITE_TAC[PAIR]) in
    let artin_coeff_norm_bound = prove
     (`!(k:A ring) (r:(A->A)->complex^N^N).
         qbar_setting k /\
         group_homomorphism
          (galois_group(subfield_generated k {},k) I,
           general_linear_group complex_ring) r /\
         FINITE(IMAGE r (group_carrier
                          (galois_group(subfield_generated k {},k) I)))
         ==> ?D. !n. ~(n = 0)
                     ==> norm(artin_coeff k r n) <=
                         product {p | prime p /\ p divides n}
                                 (\p. &(index p n + 1) pow D)`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(MP_TAC o MATCH_MP artin_coeff_prime_pow_bound) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `D:num` THEN DISCH_TAC THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[artin_coeff] THEN
      SUBGOAL_THEN `FINITE {p | prime p /\ p divides n}` ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d divides n}` THEN
        ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[NORM_CPRODUCT] THEN MATCH_MP_TAC PRODUCT_LE THEN
      ASM_SIMP_TAC[NORM_POS_LE; IN_ELIM_THM]) in
    let summable_dirichlet_rpow_bound = prove
     (`!(a:num->complex) (s:complex) (e:real) (C:real).
         e + &1 < Re s /\ (!n. 1 <= n ==> norm(a n) <= C * &n rpow e)
         ==> summable (from 1) (\n. a n / Cx(&n) cpow s)`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_COMPARISON_COMPLEX THEN
      EXISTS_TAC `\n. Cx(abs C) * inv(Cx(&n) cpow Cx(Re s - e))` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN MATCH_MP_TAC SUMMABLE_ZETA THEN
        REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
        SUBGOAL_THEN `&0 < (&n:real)` ASSUME_TAC THENL
         [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[CPOW_REAL_REAL; REAL_CX; RE_CX; GSYM CX_INV; GSYM CX_MUL]
            THEN
        SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_LE_INV_EQ; REAL_EXP_POS_LE];
        EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `&0 < (&n:real)` ASSUME_TAC THENL
         [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[rpow; COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_INV;
                     COMPLEX_NORM_CX; NORM_CPOW_REAL; REAL_CX; RE_CX] THEN
        SUBGOAL_THEN
         `exp(Re s * log(&n)) = exp((Re s - e) * log(&n)) * exp(e * log(&n))`
        SUBST1_TAC THENL
         [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        MP_TAC(SPEC `(Re s - e) * log(&n)` REAL_EXP_POS_LT) THEN
        MP_TAC(SPEC `e * log(&n)` REAL_EXP_POS_LT) THEN
        SPEC_TAC(`exp((Re s - e) * log(&n))`,`u:real`) THEN
        SPEC_TAC(`exp(e * log(&n))`,`w:real`) THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[real_div; REAL_INV_MUL] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(C * w) * (inv u * inv w):real` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN
          ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
          ASM_SIMP_TAC[REAL_FIELD
           `&0 < w ==> (C * w) * (inv u * inv w) = C * inv u`] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN
          ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC]]) in
    let tau_local_bound_pib = prove
     (`!e Pe p a.
         &0 < e /\ prime p /\ (Pe < p ==> &2 <= &p rpow e)
         ==> &(a + 1) <=
             (if p <= Pe then &1 + inv(e * log(&2)) else &1) *
             (&p rpow e) pow a`,
      REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
      COND_CASES_TAC THENL
       [SUBGOAL_THEN `&0 < (e:real) * log(&2)` ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `&1 + (e:real) * log(&2) <= &(p:num) rpow (e:real)`
            ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow (e:real)` THEN
          CONJ_TAC THENL
           [REWRITE_TAC[rpow; REAL_ARITH `&0 < &2:real`; REAL_EXP_LE_X];
            MATCH_MP_TAC RPOW_LE2 THEN REPEAT CONJ_TAC THEN
            TRY(ASM_REAL_ARITH_TAC) THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
            ASM_ARITH_TAC];
          ALL_TAC] THEN
        ABBREV_TAC `(L:real) = (e:real) * log(&2)` THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(&1 + inv(L:real)) * (&1 + &(a:num) * (L:real))` THEN
            CONJ_TAC THENL
         [REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_ADD_LDISTRIB; REAL_MUL_LID] THEN
          SUBGOAL_THEN `inv(L:real) * &(a:num) * L = &a` SUBST1_TAC THENL
           [UNDISCH_TAC `&0 < (L:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
          REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
          MP_TAC(SPEC `L:real` REAL_LE_INV) THEN
          MP_TAC(SPECL [`&(a:num):real`; `L:real`] REAL_LE_MUL) THEN
          REWRITE_TAC[REAL_POS] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
          REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
           [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`) THEN
            MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
            ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 + (L:real)) pow
              (a:num)` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC REAL_POW_LBOUND THEN ASM_REAL_ARITH_TAC;
            MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]];
        REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(&2:real) pow (a:num)` THEN CONJ_TAC THENL
         [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
          MP_TAC(SPEC `a:num` LT_POW2_REFL) THEN ARITH_TAC;
          MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]) in
    let rpow_num_pow_pib = prove
     (`!x a e. &0 < x ==> (x pow a) rpow e = (x rpow e) pow a`,
      GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[real_pow; RPOW_ONE] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RPOW_MUL]) in
    let pib_induct = prove
     (`!D e Pe n.
         &0 < e /\ (!p. prime p /\ Pe < p ==> &2 <= &p rpow e) /\ 1 <= n
         ==> product {p | prime p /\ p divides n} (\p. &(index p n + 1) pow D)
           <=
             ((&1 + inv(e * log(&2))) pow D) pow
               (CARD {p | prime p /\ p <= Pe /\ p divides n}) * (&n rpow e) pow
                   D`,
      GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC num_WF THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN STRIP_TAC THEN
      ASM_CASES_TAC `n = 1` THENL
       [ASM_REWRITE_TAC[DIVIDES_ONE; RPOW_ONE; REAL_POW_ONE; REAL_MUL_RID] THEN
        SUBGOAL_THEN `{p | prime p /\ p = 1} = {} /\
                      {p | prime p /\ p <= Pe /\ p = 1} = {}`
        (CONJUNCTS_THEN SUBST1_TAC) THENL
         [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
          MESON_TAC[PRIME_1];
          REWRITE_TAC[PRODUCT_CLAUSES; CARD_CLAUSES; real_pow; REAL_LE_REFL]];
        ALL_TAC] THEN
      MP_TAC(SPEC `n:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`n:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
      ABBREV_TAC `a = index p n` THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
      SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
       [REWRITE_TAC[ARITH_RULE `1 <= m <=> ~(m = 0)`] THEN DISCH_TAC THEN
        UNDISCH_TAC `p EXP a * m = n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `1 <= a` ASSUME_TAC THENL
       [REWRITE_TAC[ARITH_RULE `1 <= a <=> ~(a = 0)`] THEN DISCH_TAC THEN
        UNDISCH_TAC `coprime(p,m:num)` THEN
        UNDISCH_TAC `p EXP a * m = n` THEN ASM_REWRITE_TAC[EXP; MULT_CLAUSES]
          THEN
        DISCH_THEN SUBST_ALL_TAC THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
        ALL_TAC] THEN
      SUBGOAL_THEN `m < n:num` ASSUME_TAC THENL
       [EXPAND_TAC "n" THEN
        GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m = 1 * m:num`] THEN
        REWRITE_TAC[LT_MULT_RCANCEL] THEN
        CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
        MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `p:num` THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
        ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check
        (fun th -> is_forall(concl th) &&
                   fst(dest_var(fst(dest_forall(concl th)))) = "m")) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
        (fun th -> concl th = `p EXP a * m = n`)) THEN
      SUBGOAL_THEN `~(p EXP a = 0) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `{q | prime q /\ q divides p EXP a * m} =
        p INSERT {q | prime q /\ q divides m}`
      ASSUME_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN X_GEN_TAC `q:num`
         THEN
        ASM_CASES_TAC `prime q` THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ;
                     ARITH_RULE `1 <= a ==> ~(a = 0)`; DIVIDES_PRIME_PRIME] THEN
        ASM_SMT_TAC[PRIME_1];
        ALL_TAC] THEN
      SUBGOAL_THEN `FINITE {q | prime q /\ q divides m}` ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..m` THEN
        REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
        X_GEN_TAC `q:num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `~(p IN {q | prime q /\ q divides m})` ASSUME_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[PRIME_COPRIME_EQ];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `product {q | prime q /\ q divides p EXP a * m}
          (\q. &(index q (p EXP a * m) + 1) pow D) =
        &(a + 1) pow D *
        product {q | prime q /\ q divides m} (\q. &(index q m + 1) pow D)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN BINOP_TAC THENL
         [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `q:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        SUBGOAL_THEN `index q p = 0` ASSUME_TAC THENL
         [REWRITE_TAC[INDEX_EQ_0] THEN
          ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_COPRIME_EQ];
          ALL_TAC] THEN
        ASM_SIMP_TAC[INDEX_MUL; INDEX_EXP; MULT_CLAUSES; ADD_CLAUSES];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `&(p EXP a * m) rpow e = (&p rpow e) pow a * &m rpow e`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; RPOW_MUL] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC rpow_num_pow_pib THEN
        REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `FINITE {q | prime q /\ q <= Pe /\ q divides m}` ASSUME_TAC
      THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..Pe` THEN
        REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
          ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `~(p IN {q | prime q /\ q <= Pe /\ q divides m})` ASSUME_TAC
      THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[PRIME_COPRIME_EQ];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `{q | prime q /\ q <= Pe /\ q divides p EXP a * m} =
        if p <= Pe then p INSERT {q | prime q /\ q <= Pe /\ q divides m}
        else {q | prime q /\ q <= Pe /\ q divides m}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `q:num` THEN
        COND_CASES_TAC THEN REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN
        ASM_CASES_TAC `prime q` THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ;
                     ARITH_RULE `1 <= a ==> ~(a = 0)`; DIVIDES_PRIME_PRIME] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(SPECL [`e:real`; `Pe:num`; `p:num`; `a:num`] tau_local_bound_pib)
          THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ABBREV_TAC `(C1:real) = &1 + inv((e:real) * log(&2))` THEN
      ABBREV_TAC `c = CARD {q | prime q /\ q <= Pe /\ q divides m}` THEN
      SUBGOAL_THEN `&1 <= (C1:real)` ASSUME_TAC THENL
       [EXPAND_TAC "C1" THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &1 <= &1 + x`) THEN
        MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC LOG_POS THEN
            REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `((C1:real) pow D) pow
        CARD (if p <= Pe
              then p INSERT {q | prime q /\ q <= Pe /\ q divides m}
              else {q | prime q /\ q <= Pe /\ q divides m}) =
        (if p <= Pe then C1 pow D else &1) * (C1 pow D) pow c`
      SUBST1_TAC THENL
       [COND_CASES_TAC THEN ASM_SIMP_TAC[CARD_CLAUSES; real_pow; REAL_MUL_LID];
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `&(a + 1) pow D <=
        (if p <= Pe then (C1:real) pow D else &1) * ((&p rpow e) pow a) pow D`
      ASSUME_TAC THENL
       [TRANS_TAC REAL_LE_TRANS
         `((if p <= Pe then (C1:real) else &1) * (&p rpow e) pow a) pow D` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS];
          REWRITE_TAC[REAL_POW_MUL] THEN COND_CASES_TAC THEN
          REWRITE_TAC[REAL_POW_ONE; REAL_LE_REFL]];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_MUL] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `((if p <= Pe then (C1:real) pow D else &1) * ((&p rpow e) pow a) pow
         D) *
        ((C1 pow D) pow c * (&m rpow e) pow D)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [SIMP_TAC[REAL_POW_LE; REAL_POS];
          MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]) in
    let product_index_rpow_bound = prove
     (`!D e. &0 < e
             ==> ?C. !n. 1 <= n
                         ==> product {p | prime p /\ p divides n}
                               (\p. &(index p n + 1) pow D) <= C * &n rpow e`,
      REPEAT STRIP_TAC THEN
      ABBREV_TAC `(e1:real) = (e:real) / (&(D:num) + &1)` THEN
      SUBGOAL_THEN `(e1:real) * (&(D:num) + &1) = e` ASSUME_TAC THENL
       [EXPAND_TAC "e1" THEN MATCH_MP_TAC REAL_DIV_RMUL THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (e1:real)` ASSUME_TAC THENL
       [EXPAND_TAC "e1" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(e1:real) * &(D:num) <= e` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `&2 rpow inv(e1:real)` REAL_ARCH_SIMPLE) THEN
      DISCH_THEN(X_CHOOSE_TAC `Pe:num`) THEN
      ABBREV_TAC `(C1:real) = &1 + inv((e1:real) * log(&2))` THEN
      SUBGOAL_THEN `&1 <= (C1:real)` ASSUME_TAC THENL
       [EXPAND_TAC "C1" THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &1 <= &1 + x`) THEN
        MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC LOG_POS THEN
            REAL_ARITH_TAC;
        ALL_TAC] THEN
      EXISTS_TAC `((C1:real) pow D) pow (Pe + 1)` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`D:num`; `e1:real`; `Pe:num`; `n:num`] pib_induct) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(&2 rpow inv(e1:real)) rpow (e1:real)` THEN
        CONJ_TAC THENL
         [SIMP_TAC[RPOW_RPOW; REAL_ARITH `&0 <= &2:real`] THEN
          ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN
          MP_TAC(SPECL [`&2:real`; `1`] RPOW_POW) THEN REWRITE_TAC[REAL_POW_1]
              THEN
          SIMP_TAC[REAL_LE_REFL];
          MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC;
            MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&Pe:real` THEN
            ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `(b:real) <= c ==> (a:real) <= b ==> a <= c`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_POW_LE THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(0..Pe)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_NUMSEG] THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
          REWRITE_TAC[CARD_NUMSEG] THEN ARITH_TAC];
        MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC RPOW_POS_LE THEN
            REAL_ARITH_TAC;
        REWRITE_TAC[GSYM RPOW_POW] THEN SIMP_TAC[RPOW_RPOW; REAL_POS] THEN
        MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]]) in
    (newton_maj_sum,newton_majorant,ds_invariants_image_group,
      ds_invariants_trace_finite_image_bound,qbar_inertia_normal_dec_l,
      frobenius_pow_inertia_trace_bound,artin_coeff_prime_pow_bound,
      artin_coeff_norm_bound,summable_dirichlet_rpow_bound,tau_local_bound_pib,
      rpow_num_pow_pib,pib_induct,product_index_rpow_bound) in
  let b2b_artin_coeff_norm_summable = prove
   (`!(k:A ring) (r:(A->A)->complex^N^N) (s:complex).
       qbar_setting k /\
       group_homomorphism
        (galois_group(subfield_generated k {},k) I,
         general_linear_group complex_ring) r /\
       FINITE(IMAGE r (group_carrier
                        (galois_group(subfield_generated k {},k) I))) /\
       &1 < Re s
       ==> real_summable (from 1)
             (\n. norm(artin_coeff k r n / Cx(&n) cpow s))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `r:(A->A)->complex^N^N`]
      artin_coeff_norm_bound) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D:num`) THEN
    MP_TAC(SPECL [`D:num`; `(Re(s:complex) - &1) / &2`]
      product_index_rpow_bound) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    REWRITE_TAC[REAL_SUMMABLE_COMPLEX] THEN
    MP_TAC(SPECL
     [`\n:num. Cx(norm(artin_coeff (k:A ring) (r:(A->A)->complex^N^N) n))`;
      `Cx(Re(s:complex))`; `(Re(s:complex) - &1) / &2`; `C:real`]
     summable_dirichlet_rpow_bound) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RE_CX; COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `product {p | prime p /\ p divides n} (\p. &(index p n + 1) pow D)` THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN MATCH_MP_TAC SUMMABLE_EQ THEN
    EXISTS_TAC
     `\n:num. Cx(norm(artin_coeff (k:A ring) (r:(A->A)->complex^N^N) n)) /
              Cx(&n) cpow Cx(Re(s:complex))` THEN
    ASM_REWRITE_TAC[IN_FROM; o_THM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (&n:real)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; NORM_CPOW_REAL; CPOW_REAL_REAL; REAL_CX;
                 RE_CX; CX_DIV]) in
  let b2b_artin_rep_finite_image = prove
   (`!(k:A ring) (r:(A->A)->complex^N^N) (s:A->bool)
      (rF:(A->A)->complex^N^N).
       qbar_setting k /\ s subfield_of k /\
       number_field(subfield_generated k s) /\
       galois_extension(subfield_generated (subfield_generated k s)
                          {},
                        subfield_generated k s) I /\
       (!g. g IN group_carrier
                 (galois_group(subfield_generated k {},k) I)
            ==> r g = rF (\x. if x IN s then g x else x))
       ==> FINITE(IMAGE r (group_carrier
                   (galois_group(subfield_generated k {},k) I)))`,
    REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `ring_carrier(subfield_generated k s) = (s:A->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(group_carrier(galois_group(subfield_generated k {},
                                        subfield_generated k s) (I:A->A)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `number_field(subfield_generated (k:A ring) s)` THEN
      REWRITE_TAC[number_field; PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
      MESON_TAC[FINITE_GALOIS_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `subfield_generated k s:A ring`]
      IN_FINITE_GALOIS_SUBFIELDS_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `s:A->bool`]
      GALOIS_GROUP_RESTRICTION_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (rF:(A->A)->complex^N^N)
        (group_carrier(galois_group(subfield_generated k {},
                                    subfield_generated k s) I))` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    EXISTS_TAC `\x:A. if x IN s then (g:A->A) x else x` THEN
    ASM_SIMP_TAC[]) in
  let b2b_artin_euler_limit = prove
   (`!(k:A ring) (r:(A->A)->complex^N^N) (z:complex).
       qbar_setting k /\
       group_homomorphism
        (galois_group(subfield_generated k {},k) I,
         general_linear_group complex_ring) r /\
       FINITE(IMAGE r (group_carrier
                        (galois_group(subfield_generated k {},k) I))) /\
       &1 < Re z
       ==> (!p. prime p
                ==> ((\e. artin_coeff_prime_pow k r p e *
                          inv(Cx(&p) cpow z) pow e) sums
                     infsum (from 0)
                      (\e. artin_coeff_prime_pow k r p e *
                           inv(Cx(&p) cpow z) pow e)) (from 0)) /\
           ((\x. cproduct {p | prime p /\ p <= x}
                   (\p. infsum (from 0)
                         (\e. artin_coeff_prime_pow k r p e *
                              inv(Cx(&p) cpow z) pow e)))
            --> infsum (from 1) (\n. artin_coeff k r n / Cx(&n) cpow z))
           sequentially`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `u = \n. artin_coeff (k:A ring) (r:(A->A)->complex^N^N) n /
              Cx(&n) cpow z` THEN
    SUBGOAL_THEN `real_summable (from 1) (\n. norm((u:num->complex) n))`
    ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN MATCH_MP_TAC b2b_artin_coeff_norm_summable THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `family_summable (from 1) (u:num->complex)` ASSUME_TAC THENL
     [MATCH_MP_TAC USUMMABLE_REAL_SUMMABLE THEN
      EXISTS_TAC `\n. norm((u:num->complex) n)` THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p e. prime p
            ==> artin_coeff_prime_pow (k:A ring) (r:(A->A)->complex^N^N) p e *
                inv(Cx(&p) cpow z) pow e = (u:num->complex)(p EXP e)`
    ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN SIMP_TAC[b2b_artin_local_term]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(\e. artin_coeff_prime_pow (k:A ring) (r:(A->A)->complex^N^N) p e *
             inv(Cx(&p) cpow z) pow e) = (\e. (u:num->complex)(p EXP e))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC EULER_FACTOR_SUMS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `infsum (from 1) (u:num->complex) = family_sum (from 1) u`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INFSUM_UNIQUE THEN MATCH_MP_TAC USUM_SERIES THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. cproduct {p | prime p /\ p <= x}
           (\p. infsum (from 0)
                 (\e. artin_coeff_prime_pow (k:A ring)
                        (r:(A->A)->complex^N^N) p e *
                      inv(Cx(&p) cpow z) pow e)) =
          cproduct {p | prime p /\ p <= x}
           (\p. infsum (from 0) (\e. (u:num->complex)(p EXP e)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EULER_PRODUCT_GEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "u" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC LSERIES_TERM_MULTIPLICATIVE THEN
      MESON_TAC[ARTIN_COEFF_MUL];
      EXPAND_TAC "u" THEN REWRITE_TAC[ARTIN_COEFF_1; CPOW_1; COMPLEX_DIV_1]]) in
  let b2b_fixed_subring_facts = prove
   (`!(l:B ring) (H:(B->B)->bool) (chi:(B->B)->complex).
       number_field l /\
       galois_extension(subfield_generated l {},l) I /\
       H subgroup_of galois_group(subfield_generated l {},l) I /\
       group_homomorphism
        (subgroup_generated (galois_group(subfield_generated l {},l) I)
           H,
         unit_group complex_ring) chi
       ==> number_field(subring_generated l (fixed_field l H)) /\
           ring_homomorphism(subring_generated l (fixed_field l H),l) I /\
           galois_extension(subring_generated l (fixed_field l H),l) I /\
           group_homomorphism
            (galois_group(subring_generated l (fixed_field l H),l) I,
             unit_group complex_ring) chi`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `subring_generated l (fixed_field l H) =
      subfield_generated l (fixed_field l (H:(B->B)->bool))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[b3a_subring_eq_subfield_generated]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED];
      REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                     `l:B ring`; `fixed_field l (H:(B->B)->bool)`]
        GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `H:(B->B)->bool`]
        b3a_galois_group_fixed_subring) THEN
      ASM_SIMP_TAC[]]) in
  let b2b_local_factor_newton = prove
   (`!(K:B ring) (l:B ring) (chi:(B->B)->complex) (p:num) (z:complex).
       number_field K /\ number_field l /\ ring_homomorphism(K,l) I /\
       galois_extension(K,l) I /\
       group_homomorphism(galois_group(K,l) I,unit_group complex_ring) chi /\
       prime p /\ &1 < Re z
       ==> ?h. h 0 = Cx(&1) /\
               (!n. Cx(&n) * h n =
                    vsum (1..n)
                     (\j. vsum {v | prime_ideal (ring_of_integers K) v /\
                                    ring_of_num K p IN v}
                           (\v. if residue_degree
                                    (integer_ring,ring_of_integers K)
                                    (ring_of_int K) v divides j
                                then Cx(&(residue_degree
                                           (integer_ring,ring_of_integers K)
                                           (ring_of_int K) v)) *
                                     artin_local_value (K,l) I chi v pow
                                     (j DIV residue_degree
                                             (integer_ring,ring_of_integers K)
                                             (ring_of_int K) v)
                                else Cx(&0)) *
                          h(n - j))) /\
               ((\e. h e * inv(Cx(&p) cpow z) pow e) sums
                inv(cproduct {v | prime_ideal (ring_of_integers K) v /\
                                  ~(v = {ring_0 K}) /\ ring_of_num K p IN v}
                     (\v. Cx(&1) -
                          artin_local_value (K,l) I chi v *
                          inv(Cx(&p) cpow z) pow
                          residue_degree (integer_ring,ring_of_integers K)
                            (ring_of_int K) v))) (from 0) /\
               summable (from 0)
                (\e. lift(norm(h e * inv(Cx(&p) cpow z) pow e)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{v | prime_ideal (ring_of_integers (K:B ring)) v /\ ~(v = {ring_0 K}) /\
           ring_of_num K p IN v} =
      {v | prime_ideal (ring_of_integers K) v /\ ring_of_num K p IN v}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `v:B->bool` THEN
      EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`K:B ring`; `p:num`; `v:B->bool`]
        NUMBER_FIELD_IDEAL_NORM_ABOVE_PRIME) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {v | prime_ideal (ring_of_integers (K:B ring)) v /\
                  ring_of_num K p IN v}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`K:B ring`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q)
       THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 < (&p:real) /\ &0 < (&p:real)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(inv(Cx(&p) cpow z)) < &1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_NORM_INV; NORM_CPOW_REAL; REAL_CX; RE_CX] THEN
      MATCH_MP_TAC REAL_INV_LT_1 THEN
      ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LT] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM CPRODUCT_INV] THEN
    MATCH_MP_TAC b2b_local_abelian_newton THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`K:B ring`; `p:num`; `v:B->bool`]
      NUMBER_FIELD_IDEAL_NORM_ABOVE_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~(residue_degree (integer_ring,ring_of_integers (K:B ring))
          (ring_of_int K) v = 0)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`K:B ring`; `v:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
      ASM_REWRITE_TAC[EXP] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC
     `&1 * norm(inv(Cx(&p) cpow z)) pow
           residue_degree (integer_ring,ring_of_integers (K:B ring))
             (ring_of_int K) v` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      MATCH_MP_TAC ARTIN_LOCAL_VALUE_NORM_LE_1 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_POW_1_LT THEN
      ASM_REWRITE_TAC[NORM_POS_LE]]) in
  let b2b_prime_local_identity = prove
   (`!(k:A ring) (r:(A->A)->complex^N^N) (s:A->bool) (l:A ring)
     (G:(A->A)group) (rF:(A->A)->complex^N^N) (m:num)
     (H:num->(A->A)->bool) (chi:num->(A->A)->complex) (a:num->int)
     (z:complex) (p:num).
      qbar_setting k /\
      group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group complex_ring) r /\
      s subfield_of k /\ l = subfield_generated k s /\ number_field l /\
      galois_extension(subfield_generated l {},l) I /\
      G = galois_group(subfield_generated l {},l) I /\
      group_homomorphism(G,general_linear_group complex_ring) rF /\
      (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
           ==> r g = rF (\x. if x IN s then g x else x)) /\
      (!i. i < m
           ==> H i subgroup_of G /\
               group_homomorphism
                (subgroup_generated G (H i),unit_group complex_ring) (chi i)) /\
      (!g. g IN group_carrier G
           ==> ring_matrix_trace complex_ring (rF g) =
               vsum {i | i < m}
                (\i. Cx(real_of_int(a i)) *
                     inv(Cx(&(CARD(H i)))) *
                     vsum (group_carrier G)
                      (\x. if group_mul G (group_inv G x) (group_mul G g x)
                              IN H i
                           then chi i (group_mul G (group_inv G x)
                                         (group_mul G g x))
                           else Cx(&0)))) /\
      &1 < Re z /\ prime p
      ==> infsum (from 0) (\e. artin_coeff_prime_pow (k:A ring)
        (r:(A->A)->complex^N^N) p e * inv(Cx(&p) cpow z) pow e) * cproduct {i
        | i < m} (\i. inv(cproduct {v | prime_ideal (ring_of_integers
        (subring_generated l (fixed_field l ((H:num->(A->A)->bool) i)))) v /\
        ~(v = {ring_0 (subring_generated l (fixed_field l
        ((H:num->(A->A)->bool) i)))}) /\ ring_of_num (subring_generated l
        (fixed_field l ((H:num->(A->A)->bool) i))) p IN v} (\v. Cx(&1) -
        artin_local_value (subring_generated l (fixed_field l
        ((H:num->(A->A)->bool) i)),l) I ((chi:num->(A->A)->complex) i) v *
        inv(Cx(&p) cpow z) pow residue_degree (integer_ring,ring_of_integers
        (subring_generated l (fixed_field l ((H:num->(A->A)->bool) i))))
        (ring_of_int (subring_generated l (fixed_field l
        ((H:num->(A->A)->bool) i)))) v)) pow num_of_int(int_max (--(a i))
        (&0))) = cproduct {i | i < m} (\i. inv(cproduct {v | prime_ideal
        (ring_of_integers (subring_generated l (fixed_field l
        ((H:num->(A->A)->bool) i)))) v /\ ~(v = {ring_0 (subring_generated l
        (fixed_field l ((H:num->(A->A)->bool) i)))}) /\ ring_of_num
        (subring_generated l (fixed_field l ((H:num->(A->A)->bool) i))) p IN
        v} (\v. Cx(&1) - artin_local_value (subring_generated l (fixed_field l
        ((H:num->(A->A)->bool) i)),l) I ((chi:num->(A->A)->complex) i) v *
        inv(Cx(&p) cpow z) pow residue_degree (integer_ring,ring_of_integers
        (subring_generated l (fixed_field l ((H:num->(A->A)->bool) i))))
        (ring_of_int (subring_generated l (fixed_field l
        ((H:num->(A->A)->bool) i)))) v)) pow num_of_int(int_max (a i) (&0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `FINITE(IMAGE (r:(A->A)->complex^N^N) (group_carrier
        (galois_group(subfield_generated k {},k) I)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC b2b_artin_rep_finite_image THEN
      MAP_EVERY EXISTS_TAC [`s:A->bool`; `rF:(A->A)->complex^N^N`] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        rhs(concl th) = `subfield_generated (k:A ring) s`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `s:A->bool`; `l:A ring`;
       `G:(A->A)group`; `rF:(A->A)->complex^N^N`; `m:num`;
       `H:num->(A->A)->bool`; `chi:num->(A->A)->complex`; `a:num->int`;
       `p:num`] b2b_artin_coeff_prime_pow_newton) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `z:complex`]
      b2b_artin_euler_limit) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:num` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      rhs(concl th) = `subfield_generated (k:A ring) s`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "G")) THEN
    SUBGOAL_THEN `!i. i < m ==> number_field(subring_generated
      (subfield_generated (k:A ring) s) (fixed_field (subfield_generated (k:A
      ring) s) ((H:num->(A->A)->bool) i))) /\
      ring_homomorphism(subring_generated (subfield_generated (k:A ring) s)
      (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i)),(subfield_generated (k:A ring) s)) I /\
      galois_extension(subring_generated (subfield_generated (k:A ring) s)
      (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i)),(subfield_generated (k:A ring) s)) I /\
      group_homomorphism(galois_group(subring_generated (subfield_generated
      (k:A ring) s) (fixed_field (subfield_generated (k:A ring) s)
      ((H:num->(A->A)->bool) i)),(subfield_generated (k:A ring) s)) I,
      unit_group complex_ring) ((chi:num->(A->A)->complex) i)` ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC b2b_fixed_subring_facts THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < m ==> ?h. h 0 = Cx(&1) /\ (!n. Cx(&n) * h n = vsum
      (1..n) (\j. vsum {v | prime_ideal (ring_of_integers (subring_generated
      (subfield_generated (k:A ring) s) (fixed_field (subfield_generated (k:A
      ring) s) ((H:num->(A->A)->bool) i)))) v /\ ring_of_num
      (subring_generated (subfield_generated (k:A ring) s) (fixed_field
      (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool) i))) p IN v}
      (\v. if residue_degree (integer_ring,ring_of_integers (subring_generated
      (subfield_generated (k:A ring) s) (fixed_field (subfield_generated (k:A
      ring) s) ((H:num->(A->A)->bool) i)))) (ring_of_int (subring_generated
      (subfield_generated (k:A ring) s) (fixed_field (subfield_generated (k:A
      ring) s) ((H:num->(A->A)->bool) i)))) v divides j then
      Cx(&(residue_degree (integer_ring,ring_of_integers (subring_generated
      (subfield_generated (k:A ring) s) (fixed_field (subfield_generated (k:A
      ring) s) ((H:num->(A->A)->bool) i)))) (ring_of_int (subring_generated
      (subfield_generated (k:A ring) s) (fixed_field (subfield_generated (k:A
      ring) s) ((H:num->(A->A)->bool) i)))) v)) * artin_local_value
      (subring_generated (subfield_generated (k:A ring) s) (fixed_field
      (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool) i)),
      (subfield_generated (k:A ring) s)) I ((chi:num->(A->A)->complex) i) v
      pow (j DIV residue_degree (integer_ring,ring_of_integers
      (subring_generated (subfield_generated (k:A ring) s) (fixed_field
      (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool) i))))
      (ring_of_int (subring_generated (subfield_generated (k:A ring) s)
      (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i)))) v) else Cx(&0)) * h(n - j))) /\ ((\e. h e * inv(Cx(&p) cpow z) pow
      e) sums inv(cproduct {v | prime_ideal (ring_of_integers
      (subring_generated (subfield_generated (k:A ring) s) (fixed_field
      (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool) i)))) v /\ ~(v
      = {ring_0 (subring_generated (subfield_generated (k:A ring) s)
      (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i)))}) /\ ring_of_num (subring_generated (subfield_generated (k:A ring)
      s) (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i))) p IN v} (\v. Cx(&1) - artin_local_value (subring_generated
      (subfield_generated (k:A ring) s) (fixed_field (subfield_generated (k:A
      ring) s) ((H:num->(A->A)->bool) i)),(subfield_generated (k:A ring) s)) I
      ((chi:num->(A->A)->complex) i) v * inv(Cx(&p) cpow z) pow residue_degree
      (integer_ring,ring_of_integers (subring_generated (subfield_generated
      (k:A ring) s) (fixed_field (subfield_generated (k:A ring) s)
      ((H:num->(A->A)->bool) i)))) (ring_of_int (subring_generated
      (subfield_generated (k:A ring) s) (fixed_field (subfield_generated (k:A
      ring) s) ((H:num->(A->A)->bool) i)))) v))) (from 0) /\ summable (from 0)
      (\e. lift(norm(h e * inv(Cx(&p) cpow z) pow e)))` MP_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC b2b_local_factor_newton THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `hh:num->num->complex`) THEN
    MP_TAC(ISPECL [`m:num`; `a:num->int`; `\i j. vsum {v | prime_ideal
      (ring_of_integers (subring_generated (subfield_generated (k:A ring) s)
      (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i)))) v /\ ring_of_num (subring_generated (subfield_generated (k:A ring)
      s) (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i))) p IN v} (\v. if residue_degree (integer_ring,ring_of_integers
      (subring_generated (subfield_generated (k:A ring) s) (fixed_field
      (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool) i))))
      (ring_of_int (subring_generated (subfield_generated (k:A ring) s)
      (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i)))) v divides j then Cx(&(residue_degree (integer_ring,
      ring_of_integers (subring_generated (subfield_generated (k:A ring) s)
      (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i)))) (ring_of_int (subring_generated (subfield_generated (k:A ring) s)
      (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i)))) v)) * artin_local_value (subring_generated (subfield_generated
      (k:A ring) s) (fixed_field (subfield_generated (k:A ring) s)
      ((H:num->(A->A)->bool) i)),(subfield_generated (k:A ring) s)) I
      ((chi:num->(A->A)->complex) i) v pow (j DIV residue_degree (integer_ring,
      ring_of_integers (subring_generated (subfield_generated (k:A ring) s)
      (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i)))) (ring_of_int (subring_generated (subfield_generated (k:A ring) s)
      (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
      i)))) v) else Cx(&0))`;
      `hh:num->num->complex`; `\i. inv(cproduct {v | prime_ideal
        (ring_of_integers (subring_generated (subfield_generated (k:A ring) s)
        (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
        i)))) v /\ ~(v = {ring_0 (subring_generated (subfield_generated (k:A
        ring) s) (fixed_field (subfield_generated (k:A ring) s)
        ((H:num->(A->A)->bool) i)))}) /\ ring_of_num (subring_generated
        (subfield_generated (k:A ring) s) (fixed_field (subfield_generated
        (k:A ring) s) ((H:num->(A->A)->bool) i))) p IN v} (\v. Cx(&1) -
        artin_local_value (subring_generated (subfield_generated (k:A ring) s)
        (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
        i)),(subfield_generated (k:A ring) s)) I ((chi:num->(A->A)->complex)
        i) v * inv(Cx(&p) cpow z) pow residue_degree (integer_ring,
        ring_of_integers (subring_generated (subfield_generated (k:A ring) s)
        (fixed_field (subfield_generated (k:A ring) s) ((H:num->(A->A)->bool)
        i)))) (ring_of_int (subring_generated (subfield_generated (k:A ring)
        s) (fixed_field (subfield_generated (k:A ring) s)
        ((H:num->(A->A)->bool) i)))) v))`;
      `artin_coeff_prime_pow (k:A ring) (r:(A->A)->complex^N^N) p`;
      `infsum (from 0) (\e. artin_coeff_prime_pow (k:A ring)
        (r:(A->A)->complex^N^N) p e * inv(Cx(&p) cpow z) pow e)`; `inv(Cx(&p)
        cpow z)`] b2b_newton_local_identity) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ARTIN_COEFF_PRIME_POW_0]) in
  let b2b_cproduct_swap = prove
   (`!(f:A->B->complex) (s:B->bool) (t:A->bool).
       FINITE s /\ FINITE t
       ==> cproduct s (\p. cproduct t (\i. f i p)) =
           cproduct t (\i. cproduct s (\p. f i p))`,
    GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[CPRODUCT_CLAUSES; CPRODUCT_1] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES; CPRODUCT_MUL]) in
  let b2b_primes_tail_limit = prove
   (`!(B:num->complex) (A:complex).
       (!e. &0 < e
            ==> ?t0. FINITE t0 /\ t0 SUBSET {p | prime p} /\
                     !t. FINITE t /\ t0 SUBSET t /\ t SUBSET {p | prime p}
                         ==> norm(cproduct t B - A) < e)
       ==> ((\x. cproduct {p | prime p /\ p <= x} B) --> A) sequentially`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[LIM_SEQUENTIALLY; dist] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:num->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_FINITE]) THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p <= n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LE] THEN SET_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
      DISCH_TAC THEN CONJ_TAC THENL [ASM SET_TAC[]; ASM_MESON_TAC[LE_TRANS]];
      SET_TAC[]]) in
  let b2b_limit_identity = prove
   (`!(U:num->complex) (B:num->num->complex) (A:num->complex) (L:complex)
      (m:num) (am:num->num) (ap:num->num).
       (!p. prime p
            ==> U p * cproduct {i | i < m} (\i. B i p pow am i) =
                cproduct {i | i < m} (\i. B i p pow ap i)) /\
       ((\x. cproduct {p | prime p /\ p <= x} U) --> L) sequentially /\
       (!i. i < m
            ==> ((\x. cproduct {p | prime p /\ p <= x} (B i)) --> A i)
                sequentially)
       ==> L * cproduct {i | i < m} (\i. A i pow am i) =
           cproduct {i | i < m} (\i. A i pow ap i)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. cproduct {p | prime p /\ p <= x} U *
          cproduct {i:num | i < m}
           (\i. cproduct {p | prime p /\ p <= x} (B i) pow am i) =
          cproduct {i:num | i < m}
           (\i. cproduct {p | prime p /\ p <= x} (B i) pow ap i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:num` THEN
      SUBGOAL_THEN `FINITE {p | prime p /\ p <= x}` ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p <= x}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LE] THEN SET_TAC[];
        ALL_TAC] THEN
      ASSUME_TAC(ISPEC `m:num` FINITE_NUMSEG_LT) THEN
      MP_TAC(ISPECL [`\i p. (B:num->num->complex) i p pow am i`;
                     `{p | prime p /\ p <= x}`; `{i:num | i < m}`]
             b2b_cproduct_swap) THEN
      ASM_SIMP_TAC[CPRODUCT_POW; ETA_AX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`\i p. (B:num->num->complex) i p pow ap i`;
                     `{p | prime p /\ p <= x}`; `{i:num | i < m}`]
             b2b_cproduct_swap) THEN
      ASM_SIMP_TAC[CPRODUCT_POW; ETA_AX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM CPRODUCT_MUL] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
    EXISTS_TAC
     `\x. cproduct {p | prime p /\ p <= x} U *
          cproduct {i:num | i < m}
           (\i. cproduct {p | prime p /\ p <= x} (B i) pow am i)` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC LIM_CPRODUCT THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_COMPLEX_POW THEN
    ASM_SIMP_TAC[ETA_AX]) in
  prove
   (`!(k:A ring) (r:(A->A)->complex^N^N) (s:A->bool) (F:A ring)
     (G:(A->A)group) (rF:(A->A)->complex^N^N) (m:num)
     (H:num->(A->A)->bool) (chi:num->(A->A)->complex) (a:num->int)
     (z:complex).
      qbar_setting k /\
      group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group complex_ring) r /\
      s subfield_of k /\ F = subfield_generated k s /\ number_field F /\
      galois_extension(subfield_generated F {},F) I /\
      G = galois_group(subfield_generated F {},F) I /\
      group_homomorphism(G,general_linear_group complex_ring) rF /\
      (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
           ==> r g = rF (\x. if x IN s then g x else x)) /\
      (!i. i < m
           ==> H i subgroup_of G /\
               group_homomorphism
                (subgroup_generated G (H i),unit_group complex_ring) (chi i)) /\
      (!g. g IN group_carrier G
           ==> ring_matrix_trace complex_ring (rF g) =
               vsum {i | i < m}
                (\i. Cx(real_of_int(a i)) *
                     inv(Cx(&(CARD(H i)))) *
                     vsum (group_carrier G)
                      (\x. if group_mul G (group_inv G x) (group_mul G g x)
                              IN H i
                           then chi i (group_mul G (group_inv G x)
                                         (group_mul G g x))
                           else Cx(&0)))) /\
      &1 < Re z
      ==> infsum (from 1) (\n. artin_coeff k r n / Cx(&n) cpow z) *
          cproduct {i | i < m}
           (\i. artin_abelian_lseries
                 (subring_generated F (fixed_field F (H i)),F) I (chi i) z pow
                num_of_int(int_max (--(a i)) (&0))) =
          cproduct {i | i < m}
           (\i. artin_abelian_lseries
                 (subring_generated F (fixed_field F (H i)),F) I (chi i) z pow
                num_of_int(int_max (a i) (&0)))`,
    MAP_EVERY X_GEN_TAC
      [`k:A ring`; `r:(A->A)->complex^N^N`; `s:A->bool`; `l:A ring`;
       `G:(A->A)group`; `rF:(A->A)->complex^N^N`; `m:num`;
       `H:num->(A->A)->bool`; `chi:num->(A->A)->complex`; `a:num->int`;
       `z:complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `FINITE(IMAGE (r:(A->A)->complex^N^N) (group_carrier
        (galois_group(subfield_generated k {},k) I)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC b2b_artin_rep_finite_image THEN
      MAP_EVERY EXISTS_TAC [`s:A->bool`; `rF:(A->A)->complex^N^N`] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        rhs(concl th) = `subfield_generated (k:A ring) s`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\p. infsum (from 0) (\e. artin_coeff_prime_pow (k:A ring)
      (r:(A->A)->complex^N^N) p e * inv(Cx(&p) cpow z) pow e)`;
      `\i p. inv(cproduct {v | prime_ideal (ring_of_integers
        (subring_generated l (fixed_field l ((H:num->(A->A)->bool) i)))) v /\
        ~(v = {ring_0 (subring_generated l (fixed_field l
        ((H:num->(A->A)->bool) i)))}) /\ ring_of_num (subring_generated l
        (fixed_field l ((H:num->(A->A)->bool) i))) p IN v} (\v. Cx(&1) -
        artin_local_value (subring_generated l (fixed_field l
        ((H:num->(A->A)->bool) i)),l) I ((chi:num->(A->A)->complex) i) v *
        inv(Cx(&p) cpow z) pow residue_degree (integer_ring,ring_of_integers
        (subring_generated l (fixed_field l ((H:num->(A->A)->bool) i))))
        (ring_of_int (subring_generated l (fixed_field l
        ((H:num->(A->A)->bool) i)))) v))`;
      `\i. artin_abelian_lseries (subring_generated l (fixed_field l
        ((H:num->(A->A)->bool) i)),l) I ((chi:num->(A->A)->complex) i) z`;
      `infsum (from 1) (\n. artin_coeff (k:A ring) (r:(A->A)->complex^N^N) n /
        Cx(&n) cpow z)`; `m:num`;
      `\i. num_of_int(int_max (--((a:num->int) i)) (&0))`;
      `\i. num_of_int(int_max ((a:num->int) i) (&0))`] b2b_limit_identity) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `s:A->bool`; `l:A
        ring`;
       `G:(A->A)group`; `rF:(A->A)->complex^N^N`; `m:num`;
       `H:num->(A->A)->bool`; `chi:num->(A->A)->complex`; `a:num->int`;
       `z:complex`; `p:num`]
        b2b_prime_local_identity) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `z:complex`]
        b2b_artin_euler_limit) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC b2b_primes_tail_limit THEN
      MATCH_MP_TAC ARTIN_ABELIAN_LSERIES_EULER_PRODUCT_PRIMES THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        fst(dest_var(lhs(concl th))) = "G")) THEN
      MP_TAC(ISPECL [`l:A ring`; `(H:num->(A->A)->bool) i`;
                     `(chi:num->(A->A)->complex) i`] b2b_fixed_subring_facts)
                       THEN
      ASM_SIMP_TAC[]]);;
