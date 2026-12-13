(* ========================================================================= *)
(* Local compatibility of the idelic Artin map with inertia.                 *)
(*                                                                           *)
(* For an abelian extension l/k of number fields and a map art with the      *)
(* interface of IDELIC_ARTIN_MAP_ABELIAN (FLT/cft_artin.ml),                 *)
(* IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN: the image under art of the idele  *)
(* with a unit c at P and 1 elsewhere, divided by the power of an            *)
(* arithmetic Frobenius ph at Q above P given by the valuation of that       *)
(* idele, lies in the inertia group at Q. Route: otherwise a subgroup N      *)
(* containing the inertia group, with cyclic quotient, separates it          *)
(* (FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_SEPARATING); over the fixed field   *)
(* of N the restriction of art satisfies the cyclic case                     *)
(* IDELIC_ARTIN_MAP_LOCAL_INERTIA_CYCLIC of FLT/idelic_compositum.ml, the    *)
(* inertia group there is trivial (FIXED_FIELD_INERTIA_GROUP_TRIVIAL), and   *)
(* so the element lies in N.                                                 *)
(*                                                                           *)
(* Section 3: the reduction of the abelian case to the cyclic case on the    *)
(* idelic side.                                                              *)
(* INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS_OF_CYCLIC: for l/k,     *)
(* art, P and Q as above, kp the completion of k at P, up its units of       *)
(* valuation 0 and jp the map sending c to the idele with c at P and 1       *)
(* elsewhere: if for every cyclic extension l' of k whose degree divides     *)
(* [l:k], every art' with the same interface and every prime W' of l' above  *)
(* P the inertia group at W' lies in IMAGE (art' o jp) up (CYC), then the    *)
(* inertia group at Q lies in IMAGE (art o jp) up. Route: IMAGE (art o jp)   *)
(* up is a subgroup (a local lemma: up is a subgroup of the units of kp); an *)
(* element of the inertia group outside it is separated by a subgroup N with *)
(* cyclic quotient (FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_SEPARATING), and    *)
(* CYC over the fixed field of N, for the restriction of art                 *)
(* (IDELIC_ARTIN_MAP_RESTRICT, INERTIA_GROUP_RESTRICTION_EMBEDDING), puts    *)
(* the element in N.                                                         *)
(* ========================================================================= *)

needs "FLT/cft_artin.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 1. Fixed fields of subgroups containing an inertia group: Q is    *)
(* unramified over the fixed field (inertia tower INERTIA_GROUP_TOWER, the   *)
(* cardinalities of NUMBER_FIELD_DECOMPOSITION_GROUP and the ramification    *)
(* tower RAMIFICATION_INDEX_TOWER).                                          *)
(* ------------------------------------------------------------------------- *)

let FIXED_FIELD_INERTIA_GROUP_TRIVIAL =
  let mcancel = prove
  (`!c:num x:num. ~(c = 0) /\ c = c * x ==> x = 1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:num`; `x:num`; `1:num`] EQ_MULT_LCANCEL) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_MESON_TAC[]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) N P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        N subgroup_of galois_group(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) SUBSET N
        ==> group_carrier
             (inertia_group(k,subfield_generated l (fixed_field l N)) h
               (ring_of_integers(subfield_generated l (fixed_field l N)))
               {y | y IN ring_carrier
                          (ring_of_integers
                            (subfield_generated l (fixed_field l N))) /\
                    y IN Q}) = {I}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:A->bool) SUBSET ring_carrier(ring_of_integers k) /\
    ring_0(k:A ring) IN P`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; PRIME_IMP_RING_IDEAL];
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
        IN_RING_IDEAL_0) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(inertia_group(k,l) (h:A->B)
             (ring_of_integers l) Q)) /\
    (I:B->B) IN group_carrier(inertia_group(k,l) (h:A->B)
             (ring_of_integers l) Q)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
      REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      MP_TAC(ISPEC `inertia_group(k,l) (h:A->B) (ring_of_integers l) Q`
        GROUP_ID) THEN
      REWRITE_TAC[INERTIA_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(CARD(group_carrier(inertia_group(k,l) (h:A->B)
          (ring_of_integers l) Q)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `I:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `N:(B->B)->bool`] GALOIS_EXTENSION_ABELIAN_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `tf = subfield_generated (l:B ring) (fixed_field l N)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(tf:B ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(k,tf) (h:A->B) /\ ring_monomorphism(tf,l) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_IMP_MONOMORPHISM THEN
    MATCH_MP_TAC GALOIS_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers tf) (h:A->B) /\
    ring_monomorphism(ring_of_integers tf,ring_of_integers l) (I:B->B) /\
    ring_homomorphism(ring_of_integers k,ring_of_integers tf) (h:A->B) /\
    ring_homomorphism(ring_of_integers tf,ring_of_integers l) (I:B->B) /\
    dedekind_domain(ring_of_integers(tf:B ring)) /\
    dedekind_domain(ring_of_integers(l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_RING_OF_INTEGERS;
                 DEDEKIND_RING_OF_INTEGERS;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers tf)
     {y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(tf:B ring)`; `ring_of_integers(l:B ring)`;
                   `I:B->B`; `Q:B->bool`] PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) P SUBSET
    {y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ring_of_integers(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~({y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q} =
      {ring_0 tf})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `tf:B ring`; `P:A->bool`;
           `{y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q}`]
      NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(galois_group(tf,l) (I:B->B)) = N`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`; `tf:B ring`;
                 `l:B ring`; `ring_of_integers(l:B ring)`; `Q:B->bool`]
    INERTIA_GROUP_TOWER) THEN
  REWRITE_TAC[I_O_ID] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; PRIME_IMP_RING_IDEAL] THEN
    MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET t ==> s INTER t = s`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                 `ring_of_integers(tf:B ring)`; `ring_of_integers(l:B ring)`;
                 `h:A->B`; `I:B->B`; `Q:B->bool`]
    RAMIFICATION_INDEX_TOWER) THEN
  REWRITE_TAC[I_O_ID; I_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    UNDISCH_TAC `~(P:A->bool = {ring_0 k})` THEN
    UNDISCH_TAC `IMAGE (h:A->B) P SUBSET Q` THEN
    UNDISCH_TAC `(P:A->bool) SUBSET ring_carrier(ring_of_integers k)` THEN
    UNDISCH_TAC `ring_0(k:A ring) IN P` THEN SET_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `tf:B ring`; `P:A->bool`;
           `{y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q}`]
    NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers k,ring_of_integers l) (h:A->B) Q =
    CARD(group_carrier(inertia_group(k,l) h (ring_of_integers l) Q)) /\
    ramification_index (ring_of_integers tf,ring_of_integers l) (I:B->B) Q =
    CARD(group_carrier(inertia_group(k,l) h (ring_of_integers l) Q))`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                     `Q:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1 o CONJUNCT2);
      MP_TAC(ISPECL [`I:B->B`; `tf:B ring`; `l:B ring`;
           `{y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q}`;
           `Q:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
      ASM_REWRITE_TAC[IMAGE_I] THEN ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1 o CONJUNCT2)];
    ALL_TAC] THEN
  MATCH_MP_TAC mcancel THEN
  EXISTS_TAC `CARD(group_carrier(inertia_group(k,l) (h:A->B)
                (ring_of_integers l) Q))` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Section 2. The abelian case of the local inertia property of the idelic   *)
(* Artin map, by reduction to the cyclic case.                               *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN = prove
 (`!k:A ring l:B ring h
   (art:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) P Q (ph:B->B)
   (c:(num->A->bool)#(num->A->bool)->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
         art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        ph IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN ring_carrier(ring_of_integers l)
             ==> ring_sub l (ph x)
                  (ring_pow l x (ideal_norm (ring_of_integers k) P)) IN Q) /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  c
        ==> group_div (galois_group(k,l) h)
             (art (ring_1(infinite_adele_ring k),
                   RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                ~(Q = {ring_0 k})}
                    (\Q. if Q = P then c
                         else ring_1(fraction_ring(adic_completion_ring
                                                   (ring_of_integers k) Q)))))
             (group_zpow (galois_group(k,l) h) ph
               (finite_adele_valuation (ring_of_integers k) P
                 (RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                               ~(Q = {ring_0 k})}
                   (\Q. if Q = P then c
                        else ring_1(fraction_ring(adic_completion_ring
                                                  (ring_of_integers k) Q))))))
            IN group_carrier(inertia_group(k,l) h (ring_of_integers l) Q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h)) /\
    group_carrier(inertia_group(k:A ring,l:B ring) h (ring_of_integers l) Q)
    subgroup_of galois_group(k,l) h /\
    (P:A->bool) SUBSET ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED];
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; PRIME_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_1(infinite_adele_ring k),
     RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
      (\Q. if Q = P then c
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q))))
    IN group_carrier(unit_group(adele_ring(k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LOCAL_IDELES_UNIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `x0 = (ring_1(infinite_adele_ring k),
     RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
      (\Q. if Q = P then c
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers (k:A ring)) Q))))` THEN
  ABBREV_TAC
   `v0 = finite_adele_valuation (ring_of_integers k) P
          (RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                            ~(Q = {ring_0 k})}
            (\Q. if Q = P then c
                 else ring_1(fraction_ring(adic_completion_ring
                                    (ring_of_integers (k:A ring)) Q))))` THEN
  SUBGOAL_THEN
   `(art:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x0 IN
    group_carrier(galois_group(k:A ring,l:B ring) h) /\
    group_zpow (galois_group(k:A ring,l:B ring) h) ph v0 IN
    group_carrier(galois_group(k,l) h)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
      EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_ZPOW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (galois_group(k:A ring,l:B ring) h)
      ((art:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x0)
      (group_zpow (galois_group(k,l) h) ph v0) IN
    group_carrier(galois_group(k,l) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REFUTE_THEN ASSUME_TAC THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
     `group_carrier(inertia_group(k:A ring,l:B ring) h
                     (ring_of_integers l) Q)`;
     `group_div (galois_group(k:A ring,l:B ring) h)
       ((art:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x0)
       (group_zpow (galois_group(k,l) h) ph v0)`]
    FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_SEPARATING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:(B->B)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                            `N:(B->B)->bool`]
    GALOIS_EXTENSION_ABELIAN_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                            `N:(B->B)->bool`]
    FIXED_FIELD_GALOIS_GROUP_SUBFIELD) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `cyclic_group(galois_group(k:A ring,
       subfield_generated l (fixed_field l (N:(B->B)->bool))) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
       `galois_group(k:A ring,
          subfield_generated l (fixed_field l (N:(B->B)->bool))) h`;
       `(\s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                      else x)`] FIRST_GROUP_EPIMORPHISM_THEOREM) THEN
    REWRITE_TAC[group_kernel; CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[group_epimorphism] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!s y. s IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
           y IN ring_carrier(subfield_generated l
                  (fixed_field l (N:(B->B)->bool)))
           ==> s(I y) =
               I((\s:B->B x:B. if x IN fixed_field l N then s x else x) s y)`
  (LABEL_TAC "itw") THENL
   [ASM_REWRITE_TAC[I_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
       `subfield_generated l (fixed_field l (N:(B->B)->bool))`;
       `h:A->B`; `h:A->B`; `I:B->B`;
       `art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
       `(\s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                      else x)`] IDELIC_ARTIN_MAP_RESTRICT) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ABBREV_TAC `tf = subfield_generated (l:B ring) (fixed_field l N)` THEN
  ABBREV_TAC
   `rr = (\s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                      else x)` THEN
  SUBGOAL_THEN
   `(rr:(B->B)->B->B) ph IN group_carrier(galois_group(k:A ring,tf) h) /\
    ring_homomorphism(ring_of_integers tf,ring_of_integers l) (I:B->B) /\
    ring_homomorphism(ring_of_integers k,ring_of_integers tf) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers tf)
     {y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q} /\
    IMAGE (h:A->B) P SUBSET
     {y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(tf:B ring)`;
                     `ring_of_integers(l:B ring)`;
                     `I:B->B`; `Q:B->bool`]
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN ACCEPT_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `ring_of_integers(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(a:A) IN P` THEN
        UNDISCH_TAC `(P:A->bool) SUBSET ring_carrier(ring_of_integers k)` THEN
        SET_TAC[];
        UNDISCH_TAC `(a:A) IN P` THEN
        UNDISCH_TAC `IMAGE (h:A->B) P SUBSET Q` THEN SET_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tf:B ring`; `l:B ring`; `h:A->B`;
                  `h:A->B`; `I:B->B`; `rr:(B->B)->B->B`; `P:A->bool`;
                  `Q:B->bool`; `ph:B->B`] FROBENIUS_CONGRUENCE_RESTRICTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    USE_THEN "itw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[I_THM] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tf:B ring`; `h:A->B`;
     `(rr:(B->B)->B->B) o (art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)`;
     `P:A->bool`;
     `{y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q}`;
     `(rr:(B->B)->B->B) ph`; `c:(num->A->bool)#(num->A->bool)->bool`]
    IDELIC_ARTIN_MAP_LOCAL_INERTIA_CYCLIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `N:(B->B)->bool`; `P:A->bool`; `Q:B->bool`]
                     FIXED_FIELD_INERTIA_GROUP_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_SING; o_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(rr:(B->B)->B->B)
     (group_div (galois_group(k:A ring,l:B ring) h)
       ((art:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x0)
       (group_zpow (galois_group(k,l) h) ph v0)) = I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
                   `galois_group(k:A ring,tf:B ring) h`; `rr:(B->B)->B->B`]
      GROUP_HOMOMORPHISM_DIV) THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
                   `galois_group(k:A ring,tf:B ring) h`; `rr:(B->B)->B->B`]
      GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(group_div (galois_group(k:A ring,l:B ring) h)
       ((art:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x0)
       (group_zpow (galois_group(k,l) h) ph v0) IN N)` THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `N:(B->B)->bool`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(rr:(B->B)->B->B)
     (group_div (galois_group(k:A ring,l:B ring) h)
       ((art:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x0)
       (group_zpow (galois_group(k,l) h) ph v0)) = I` THEN
  EXPAND_TAC "rr" THEN BETA_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 3. The abelian case of the inclusion of the inertia group in      *)
(* the image of the local units under the idelic Artin map, by               *)
(* reduction to the cyclic case.                                             *)
(* ------------------------------------------------------------------------- *)

let INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS_OF_CYCLIC =
  let lemma = prove
   (`!r (P:A->bool).
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
     ==> {c | ring_unit (fraction_ring(adic_completion_ring r P)) c /\
              dedekind_valuation
               (adic_completion_ring r P,
                fraction_ring(adic_completion_ring r P))
               (ring_fractionate (adic_completion_ring r P)
                 {a | ring_regular (adic_completion_ring r P) a})
               (ideal_generated (adic_completion_ring r P)
                 (IMAGE (adic_completion_ring_map r P) P))
               c = &0}
         subgroup_of unit_group(fraction_ring(adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [field_of_fractions]
      (last(CONJUNCTS th)))) THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_UNIT_1; RING_UNIT_INV; RING_UNIT_MUL;
               DEDEKIND_VALUATION_1] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[DEDEKIND_VALUATION_INV; DEDEKIND_VALUATION_MUL; INT_NEG_0;
               INT_ADD_LID]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B)
   (art:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
   (P:A->bool) (Q:B->bool)
   (kp:((num->A->bool)#(num->A->bool)->bool)ring)
   (up:((num->A->bool)#(num->A->bool)->bool)->bool)
   (jp:((num->A->bool)#(num->A->bool)->bool)->
       ((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
         art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        kp = fraction_ring(adic_completion_ring (ring_of_integers k) P) /\
        up = {c | ring_unit kp c /\
                  dedekind_valuation
                   (adic_completion_ring (ring_of_integers k) P,kp)
                   (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) P)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) P) a})
                   (ideal_generated
                     (adic_completion_ring (ring_of_integers k) P)
                     (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                            P))
                   c = &0} /\
        jp = (\c. (ring_1(infinite_adele_ring k),
                   RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                    ~(Q = {ring_0 k})}
                    (\Q. if Q = P then c
                         else ring_1(fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) Q))))) /\
        (!(l':B ring) (h':A->B)
          (art':((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
          (W':B->bool).
            number_field l' /\ ring_homomorphism(k,l') h' /\
            galois_extension(k,l') h' /\ cyclic_group(galois_group(k,l') h') /\
            CARD(group_carrier(galois_group(k,l') h')) divides
            CARD(group_carrier(galois_group(k,l) h)) /\
            group_homomorphism(unit_group(adele_ring k),galois_group(k,l') h')
             art' /\
            (!x. x IN principal_ideles k
                 ==> art' x = group_id(galois_group(k,l') h')) /\
            (?S m0.
               FINITE S /\
               (!P. P IN S
                    ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k})) /\
               (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                      ~(P IN S) /\
                      prime_ideal (ring_of_integers l') Q /\ IMAGE h' P SUBSET Q
                      ==> group_carrier(inertia_group(k,l') h'
                                         (ring_of_integers l') Q) = {I}) /\
               ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
               (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                    m0 SUBSET P
                    ==> P IN S) /\
               !x. idele_adjuster k m0 x (ring_1 k)
                   ==> art' x = idele_frobenius_outside (k,l') h' S x) /\
            prime_ideal (ring_of_integers l') W' /\ IMAGE h' P SUBSET W'
            ==> group_carrier(inertia_group(k,l') h' (ring_of_integers l') W')
                SUBSET IMAGE (art' o jp) up)
        ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) SUBSET
            IMAGE (art o jp) up`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h)) /\
    group_carrier(inertia_group(k:A ring,l:B ring) h (ring_of_integers l) Q)
    subgroup_of galois_group(k,l) h /\
    (P:A->bool) SUBSET ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED];
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; PRIME_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(up:((num->A->bool)#(num->A->bool)->bool)->bool) subgroup_of
    unit_group(kp:((num->A->bool)#(num->A->bool)->bool)ring)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC lemma THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (unit_group(kp:((num->A->bool)#(num->A->bool)->bool)ring),
      galois_group(k:A ring,l:B ring) h)
     ((art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) o jp)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOCAL_IDELES_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    mem (fst(dest_var(lhs(concl th)))) ["kp"; "up"; "jp"]))) THEN
  SUBGOAL_THEN
   `IMAGE ((art:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) o jp)
          (up:((num->A->bool)#(num->A->bool)->bool)->bool)
    subgroup_of galois_group(k:A ring,l:B ring) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `unit_group(kp:((num->A->bool)#(num->A->bool)->bool)ring)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(s:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
      `group_carrier(inertia_group(k:A ring,l:B ring) h
                      (ring_of_integers l) Q)`] SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REFUTE_THEN ASSUME_TAC THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
    `IMAGE ((art:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) o jp)
           (up:((num->A->bool)#(num->A->bool)->bool)->bool)`;
    `s:B->B`] FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_SEPARATING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:(B->B)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `N:(B->B)->bool`]
    GALOIS_EXTENSION_ABELIAN_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `N:(B->B)->bool`]
    FIXED_FIELD_GALOIS_GROUP_SUBFIELD) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `cyclic_group(galois_group(k:A ring,
       subfield_generated l (fixed_field l (N:(B->B)->bool))) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
       `galois_group(k:A ring,
          subfield_generated l (fixed_field l (N:(B->B)->bool))) h`;
       `(\s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                      else x)`] FIRST_GROUP_EPIMORPHISM_THEOREM) THEN
    REWRITE_TAC[group_kernel; CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[group_epimorphism] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!t y. t IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
           y IN ring_carrier(subfield_generated l
                  (fixed_field l (N:(B->B)->bool)))
           ==> t(I y) =
               I((\s:B->B x:B. if x IN fixed_field l N then s x else x) t y)`
  (LABEL_TAC "itw") THENL
   [ASM_REWRITE_TAC[I_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
       `subfield_generated l (fixed_field l (N:(B->B)->bool))`;
       `h:A->B`; `h:A->B`; `I:B->B`;
       `art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
       `(\s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                      else x)`] IDELIC_ARTIN_MAP_RESTRICT) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ABBREV_TAC `tf = subfield_generated (l:B ring) (fixed_field l N)` THEN
  ABBREV_TAC
   `rr = (\s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                      else x)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers tf,ring_of_integers l) (I:B->B) /\
    ring_homomorphism(ring_of_integers k,ring_of_integers tf) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers tf)
     {y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q} /\
    IMAGE (h:A->B) P SUBSET
     {y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(tf:B ring)`;
                     `ring_of_integers(l:B ring)`;
                     `I:B->B`; `Q:B->bool`]
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN ACCEPT_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `ring_of_integers(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(a:A) IN P` THEN
        UNDISCH_TAC `(P:A->bool) SUBSET ring_carrier(ring_of_integers k)` THEN
        SET_TAC[];
        UNDISCH_TAC `(a:A) IN P` THEN
        UNDISCH_TAC `IMAGE (h:A->B) P SUBSET Q` THEN SET_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(galois_group(k:A ring,tf:B ring) h)) divides
    CARD(group_carrier(galois_group(k:A ring,l:B ring) h))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `tf:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `tf:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC
     `extension_degree(k:A ring,tf:B ring) h * CARD(N:(B->B)->bool) =
      CARD(group_carrier(galois_group(k:A ring,l:B ring) h))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_ACCEPT_TAC(NUMBER_RULE `!a b:num. (a:num) divides (a:num) * b`);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tf:B ring`; `l:B ring`; `h:A->B`; `h:A->B`;
                 `I:B->B`; `rr:(B->B)->B->B`; `Q:B->bool`; `s:B->B`]
    INERTIA_GROUP_RESTRICTION_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    TRY(REPEAT STRIP_TAC THEN USE_THEN "itw" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]);
    REWRITE_TAC[I_THM] THEN DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`tf:B ring`; `h:A->B`;
    `(rr:(B->B)->B->B) o (art:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)`;
    `{y | y IN ring_carrier(ring_of_integers tf) /\ (y:B) IN Q}`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(rr:(B->B)->B->B) s` o REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[IN_IMAGE; o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(num->A->bool)#(num->A->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(art:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
    (jp(u:(num->A->bool)#(num->A->bool)->bool)) IN N`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE ((art:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) o jp)
            (up:((num->A->bool)#(num->A->bool)->bool)->bool) SUBSET N` THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `u:(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(art:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
    (jp(u:(num->A->bool)#(num->A->bool)->bool)) IN
    group_carrier(galois_group(k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `N:(B->B)->bool`]
      SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rr:(B->B)->B->B)
     (group_div (galois_group(k:A ring,l:B ring) h) s
       ((art:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
        (jp(u:(num->A->bool)#(num->A->bool)->bool)))) = I`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(rr:(B->B)->B->B)
       ((art:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
        (jp(u:(num->A->bool)#(num->A->bool)->bool))) IN
      group_carrier(galois_group(k:A ring,tf:B ring) h)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_IMAGE_IN_CARRIER THEN
      EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
                   `galois_group(k:A ring,tf:B ring) h`; `rr:(B->B)->B->B`]
      GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GROUP_DIV_REFL;
                                      CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (galois_group(k:A ring,l:B ring) h) s
     ((art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
      (jp(u:(num->A->bool)#(num->A->bool)->bool))) IN N`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(rr:(B->B)->B->B)
       (group_div (galois_group(k:A ring,l:B ring) h) s
         ((art:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
          (jp(u:(num->A->bool)#(num->A->bool)->bool)))) = I` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `N:(B->B)->bool`)) THEN
    EXPAND_TAC "rr" THEN BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_DIV];
    ALL_TAC] THEN
  UNDISCH_TAC `~((s:B->B) IN N)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `s = group_mul (galois_group(k:A ring,l:B ring) h)
         (group_div (galois_group(k,l) h) s
           ((art:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
            (jp(u:(num->A->bool)#(num->A->bool)->bool))))
         (art(jp u))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(N:(B->B)->bool) subgroup_of galois_group(k:A ring,l:B ring) h` THEN
  REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
