(* ========================================================================= *)
(* Local compatibility of the idelic Artin map with inertia.                 *)
(*                                                                           *)
(* INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS: for an abelian         *)
(* extension l/k of number fields, a map art with the interface of           *)
(* IDELIC_ARTIN_MAP_ABELIAN (FLT/cft_artin.ml), a nonzero prime P of k and   *)
(* a prime Q of l above P, kp the completion of k at P, up its units of      *)
(* valuation 0 and jp the map sending c to the idele with c at P and 1       *)
(* elsewhere, the inertia group at Q lies in IMAGE (art o jp) up. Route: the *)
(* reduction INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS_OF_CYCLIC     *)
(* (FLT/cft_local.ml) leaves its antecedent CYC, and conjunct (3) of         *)
(* DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE (FLT/localunitnorm.ml),  *)
(* for cyclic extensions of any degree, gives IMAGE (art' o                  *)
(* jp) up = the inertia group at each prime W' of l' above P.                *)
(* INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS_ODD, the odd-degree     *)
(* case, is kept under its name as a corollary.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

needs "FLT/cft_local.ml";;
needs "FLT/localunitnorm.ml";;

let INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS = prove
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
                                                 (ring_of_integers k) Q)))))
        ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) SUBSET
            IMAGE (art o jp) up`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MATCH_MP_TAC
   (SPEC_ALL INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS_OF_CYCLIC) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':B ring`; `h':A->B`;
    `art':((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
    `P:A->bool`; `W':B->bool`;
    `kp:((num->A->bool)#(num->A->bool)->bool)ring`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l':B ring))
                                        (W':B->bool))`;
    `adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l':B ring))
      (h':A->B) (P:A->bool) (W':B->bool)`;
    `up:((num->A->bool)#(num->A->bool)->bool)->bool`;
    `jp:((num->A->bool)#(num->A->bool)->bool)->
        ((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The local norm index bound for abelian extensions: at most |D_Q| unit     *)
(* classes of K_P modulo the norms of L_Q.                                   *)
(* ------------------------------------------------------------------------- *)

let QUOTIENT_GROUP_COSET_REPRESENTATIVES_HAS_SIZE = prove
 (`!(G:A group) N n.
        N normal_subgroup_of G /\
        group_carrier(quotient_group G N) HAS_SIZE n
        ==> ?cs. FINITE cs /\ CARD cs <= n /\ cs SUBSET group_carrier G /\
                 !a. a IN group_carrier G
                     ==> ?c y. c IN cs /\ y IN N /\ a = group_mul G y c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1 QUOTIENT_GROUP)) THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; HAS_SIZE])) THEN
  EXISTS_TAC `IMAGE (\X:A->bool. @c. c IN X)
                {right_coset G N x |x| x IN group_carrier G}` THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> ?m. m IN N /\ (@c. c IN right_coset G N x) = group_mul G m x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `N:A->bool`; `x:A`] IN_RIGHT_COSET_SELF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE o
      EXISTS(`?c:A. c IN right_coset G N x`, `x:A`)) THEN
    REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE];
    ASM_SMT_TAC[CARD_IMAGE_LE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_SMT_TAC[subgroup_of; SUBSET];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(m:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`(@c. c IN right_coset G N a):A`; `group_inv G (m:A)`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `right_coset G N (a:A)` THEN
      BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_SMT_TAC[subgroup_of];
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID]]]);;

let ALGEBRA_NORM_UNIT_IMAGE_NORMAL_SUBGROUP = prove
 (`!(kp:A ring) (lw:B ring) hw.
        ring_homomorphism(kp,lw) hw /\ (?n g. free_basis (kp,lw) hw n g)
        ==> IMAGE (algebra_norm (kp,lw) hw) (group_carrier(unit_group lw))
            normal_subgroup_of unit_group kp`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `unit_group(lw:B ring)` THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  ASM_SIMP_TAC[ALGEBRA_NORM_UNIT; ALGEBRA_NORM_MUL; RING_UNIT_IN_CARRIER]);;

let LOCAL_NORM_INDEX_LE_DECOMPOSITION_CYCLIC =
  let vl_kp = `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (P:A->bool))` in
  let vl_lw = `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
      (Q:B->bool))` in
  let vl_hw = `adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring))
                 (h:A->B) P Q` in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) P Q.
          number_field (k:A ring) /\ number_field (l:B ring) /\
              ring_homomorphism(k,l) (h:A->B) /\
          galois_extension(k,l) h /\
          prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) (Q:B->bool) /\ IMAGE h P SUBSET Q /\
          cyclic_group(decomposition_group(k,l) h Q)
          ==> ?cs. FINITE cs /\ CARD cs <=
              CARD(group_carrier(decomposition_group(k,l) h Q)) /\
               (!c. c IN cs ==> ring_unit (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P)) c) /\
               !a. ring_unit (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P)) a
                   ==> ?c b. c IN cs /\
                             b IN ring_carrier
                                 (fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)) /\
                             ring_mul (fraction_ring(adic_completion_ring
                                 (ring_of_integers l) Q))
                              (ring_product (fraction_ring(adic_completion_ring
                                  (ring_of_integers l) Q))
                                (group_carrier(decomposition_group(k,l) h Q))
                                (\f. adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                        Q Q b))
                              (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P Q c)
                                    =
                             adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h P Q a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `t:B->B` STRIP_ASSUME_TAC o
      REWRITE_RULE[cyclic_group]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_COMPLETION_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
                MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    MP_TAC(ISPECL [vl_kp; vl_lw; vl_hw] ALGEBRA_NORM_UNIT_IMAGE_NORMAL_SUBGROUP)
        THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
                   `t:B->B`; vl_kp; vl_lw; vl_hw]
      DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(fun th2 -> FIRST_X_ASSUM(fun th1 ->
      MP_TAC(MATCH_MP QUOTIENT_GROUP_COSET_REPRESENTATIVES_HAS_SIZE (CONJ th1
          th2)))) THEN
    REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `cs:((num->A->bool)#(num->A->bool)->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `cs:((num->A->bool)#(num->A->bool)->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:(num->A->bool)#(num->A->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)#(num->A->bool)->bool`
     (X_CHOOSE_THEN `y:(num->A->bool)#(num->A->bool)->bool` MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b:(num->B->bool)#(num->B->bool)->bool` STRIP_ASSUME_TAC)
     ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`c:(num->A->bool)#(num->A->bool)->bool`;
                          `b:(num->B->bool)#(num->B->bool)->bool`] THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
                   `b:(num->B->bool)#(num->B->bool)->bool`]
      NUMBER_FIELD_COMPLETION_NORM_PRODUCT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [vl_kp; vl_lw; vl_hw] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; RING_UNIT_IN_CARRIER;
                                      ALGEBRA_TRACE_NORM_IN_CARRIER]));;

let DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) Q H1.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        H1 subgroup_of decomposition_group(k,l) h Q
        ==> number_field(subfield_generated l (fixed_field l H1)) /\
            ring_homomorphism(k,subfield_generated l (fixed_field l H1)) h /\
            ring_homomorphism(subfield_generated l (fixed_field l H1),l) I /\
            galois_extension(k,subfield_generated l (fixed_field l H1)) h /\
            abelian_group(galois_group(k,subfield_generated l (fixed_field l
                H1)) h) /\
            galois_extension(subfield_generated l (fixed_field l H1),l) I /\
            group_carrier(galois_group(subfield_generated l (fixed_field l
                H1),l) I) = H1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(H1:(B->B)->bool) subgroup_of galois_group(k:A ring,l:B ring) h`
      ASSUME_TAC THENL
   [UNDISCH_TAC `(H1:(B->B)->bool) subgroup_of decomposition_group(k:A ring,l:B
       ring) h Q` THEN
    REWRITE_TAC[decomposition_group] THEN
        SMT_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW)
       THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H1:(B->B)->bool`]
      GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `fixed_field (l:B ring)
      (H1:(B->B)->bool)`]
    NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
      THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `fixed_field (l:B ring)
      (H1:(B->B)->bool)`]
    GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_ABELIANNESS) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC ABELIAN_QUOTIENT_GROUP THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
      `subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))`; `l:B
          ring`]
      GALOIS_EXTENSION_INTERMEDIATE) THEN
    ASM_SIMP_TAC[field_extension; I_O_ID; NUMBER_FIELD_IMP_FIELD]]);;

let DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES =
  let vl_m = `subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))`
      in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) P Q H1.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
          H1 subgroup_of decomposition_group(k,l) h Q
          ==> prime_ideal (ring_of_integers (subfield_generated (l:B ring)
              (fixed_field l (H1:(B->B)->bool)))) {y | y IN
                  ring_carrier(ring_of_integers (subfield_generated (l:B ring)
                      (fixed_field l (H1:(B->B)->bool)))) /\ I y IN (Q:B->bool)}
                          /\ ~({y | y IN ring_carrier(ring_of_integers
                              (subfield_generated (l:B ring) (fixed_field l
                                  (H1:(B->B)->bool)))) /\ I y IN (Q:B->bool)} =
                                      {ring_0 (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))}) /\
              IMAGE h P SUBSET {y | y IN ring_carrier(ring_of_integers
                  (subfield_generated (l:B ring) (fixed_field l
                      (H1:(B->B)->bool)))) /\ I y IN (Q:B->bool)} /\ IMAGE I {y
                          | y IN ring_carrier(ring_of_integers
                              (subfield_generated (l:B ring) (fixed_field l
                                  (H1:(B->B)->bool)))) /\ I y IN (Q:B->bool)}
                                      SUBSET Q /\
              group_carrier(decomposition_group((subfield_generated (l:B ring)
                  (fixed_field l (H1:(B->B)->bool))),l) I Q) = H1 /\
              CARD(group_carrier(decomposition_group(k,(subfield_generated (l:B
                  ring) (fixed_field l (H1:(B->B)->bool)))) h {y | y IN
                      ring_carrier(ring_of_integers (subfield_generated (l:B
                          ring) (fixed_field l (H1:(B->B)->bool)))) /\ I y IN
                              (Q:B->bool)})) * CARD H1 =
              CARD(group_carrier(decomposition_group(k,l) h Q))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
        `H1:(B->B)->bool`] DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(H1:(B->B)->bool) subgroup_of galois_group(k:A ring,l:B ring)
        h` ASSUME_TAC THENL
     [UNDISCH_TAC `(H1:(B->B)->bool) subgroup_of decomposition_group(k:A
         ring,l:B ring) h Q` THEN
      REWRITE_TAC[decomposition_group] THEN
          MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV];
      ALL_TAC] THEN
    SUBGOAL_THEN `finite_extension(k:A ring,l:B ring) h` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW)
         THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H1:(B->B)->bool`]
        GALOIS_GROUP_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `fixed_field (l:B ring)
        (H1:(B->B)->bool)`;
                   `P:A->bool`; `Q:B->bool`]
                       NUMBER_FIELD_PRIME_IDEAL_INTERMEDIATE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
    SUBGOAL_THEN `{y | y IN ring_carrier(ring_of_integers (subfield_generated
        (l:B ring) (fixed_field l (H1:(B->B)->bool)))) /\ I y IN (Q:B->bool)} =
            Q INTER fixed_field l H1` SUBST1_TAC THENL
     [REWRITE_TAC[I_THM] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 (subfield_generated (l:B ring) (fixed_field l
        (H1:(B->B)->bool))) = ring_0(l:B ring)` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; I_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IMAGE_I; INTER_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[DECOMPOSITION_GROUP] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(H1:(B->B)->bool) subgroup_of decomposition_group(k:A
          ring,l:B ring) h Q` THEN
      REWRITE_TAC[subgroup_of; DECOMPOSITION_GROUP] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Q:B->bool = {ring_0 l})` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(Q INTER fixed_field l (H1:(B->B)->bool) =
         {ring_0 l})` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `fixed_field l (H1:(B->B)->bool)
          subfield_of l` THEN
      SIMP_TAC[subfield_of; subring_of] THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `fixed_field (l:B ring)
        (H1:(B->B)->bool)`]
      GALOIS_GROUP_RESTRICTION) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `fixed_field (l:B ring)
        (H1:(B->B)->bool)`]
      NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; vl_m; `l:B ring`; `h:A->B`; `I:B->B`;
      `\(f:B->B) (x:B). if x IN fixed_field l (H1:(B->B)->bool) then f x else
          x`; `Q:B->bool`]
      DECOMPOSITION_GROUP_RESTRICTION_ONTO) THEN
    REWRITE_TAC[I_O_ID; I_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[group_epimorphism]))
          THEN
      SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `{y | y IN ring_carrier(ring_of_integers (subfield_generated
        (l:B ring) (fixed_field l (H1:(B->B)->bool)))) /\ y IN Q} = Q INTER
            fixed_field l H1`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        AP_TERM_TAC THEN
    UNDISCH_TAC `(H1:(B->B)->bool) subgroup_of decomposition_group(k:A ring,l:B
        ring) h Q` THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(lhand(concl th))))) = "group_kernel"
          with _ -> false)) THEN
    ASM_REWRITE_TAC[group_kernel; CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
        subgroup_of; DECOMPOSITION_GROUP] THEN
    ASM SET_TAC[]);;

let DECOMPOSITION_SUBGROUP_FIXED_FIELD_CYCLIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) P Q (g:B->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
        ==> cyclic_group(decomposition_group((subfield_generated (l:B ring)
            (fixed_field l
              (group_carrier(subgroup_generated (decomposition_group(k,l) h Q)
                  {g})))),l) I Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
    `group_carrier(subgroup_generated (decomposition_group(k:A ring,l:B ring)
        (h:A->B) (Q:B->bool)) {g:B->B})`]
    DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES) THEN
  ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `decomposition_group((subfield_generated (l:B ring) (fixed_field l
       (group_carrier(subgroup_generated (decomposition_group(k:A ring,l)
           (h:A->B) (Q:B->bool)) {g:B->B})))),l) I Q =
    subgroup_generated (decomposition_group(k,l) h Q) {g}`
  SUBST1_TAC THENL
   [REWRITE_TAC[GROUPS_EQ] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[decomposition_group; galois_group; CONJUNCT2
        SUBGROUP_GENERATED];
    REWRITE_TAC[CYCLIC_GROUP_GENERATED]]);;

let DECOMPOSITION_SUBGROUP_PRODUCT_COSET_SPLIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Q:B->bool) (H1:(B->B)->bool) b.
        number_field l /\ prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0
            l}) /\
        H1 subgroup_of decomposition_group(k,l) h Q /\
        FINITE(group_carrier(decomposition_group(k,l) h Q)) /\
        b IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            l) Q))
        ==> ring_product (fraction_ring(adic_completion_ring (ring_of_integers
            l) Q))
              (group_carrier(decomposition_group(k,l) h Q))
              (\f. adic_completion_field_hom (ring_of_integers
                  l,ring_of_integers l) f Q Q b) =
            ring_product (fraction_ring(adic_completion_ring (ring_of_integers
                l) Q))
              (IMAGE (\g. left_coset (decomposition_group(k,l) h Q) g H1)
                     (group_carrier(decomposition_group(k,l) h Q)))
              (\X. adic_completion_field_hom (ring_of_integers
                  l,ring_of_integers l) (@g. g IN X) Q Q
                    (ring_product (fraction_ring(adic_completion_ring
                        (ring_of_integers l) Q)) H1
                      (\t. adic_completion_field_hom (ring_of_integers
                          l,ring_of_integers l) t Q Q b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `D = decomposition_group(k:A ring,l:B ring) (h:A->B) (Q:B->bool)`
      THEN
  SUBGOAL_THEN `group_mul D = ((o):(B->B)->(B->B)->(B->B))` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[DECOMPOSITION_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!f:B->B. f IN group_carrier D ==>
      f IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) /\ IMAGE f
          (Q:B->bool) = Q /\
      ring_homomorphism(l,l) f` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(f:B->B) IN group_carrier(galois_group(k:A ring,l:B ring)
        (h:A->B))` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:B->B. f IN group_carrier D ==>
      ring_homomorphism(fraction_ring(adic_completion_ring (ring_of_integers l)
          (Q:B->bool)),
                        fraction_ring(adic_completion_ring (ring_of_integers l)
                            Q))
        (adic_completion_field_hom (ring_of_integers (l:B ring),ring_of_integers
            l) f Q Q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN MATCH_MP_TAC
       RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`; `Q:B->bool`; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET_REFL]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(s:B->B) (t:B->B) x.
      s IN group_carrier D /\ t IN group_carrier D /\
      x IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
          (l:B ring)) (Q:B->bool)))
      ==> adic_completion_field_hom (ring_of_integers l,ring_of_integers l) s Q
          Q
            (adic_completion_field_hom (ring_of_integers l,ring_of_integers l) t
                Q Q x) =
          adic_completion_field_hom (ring_of_integers l,ring_of_integers l) (s o
              t) Q Q x`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:B->B`; `t:B->B`] THEN GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_COMPOSE THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; CONJUNCT1 RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(H1:(B->B)->bool) SUBSET group_carrier D /\ FINITE H1`
      STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier D = UNIONS {(\X:(B->B)->bool. X) i |
                  i IN IMAGE (\g:B->B. left_coset D g (H1:(B->B)->bool))
                      (group_carrier D)}`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THENL
   [MP_TAC(ISPECL [`D:(B->B)group`; `H1:(B->B)->bool`] UNIONS_LEFT_COSETS) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_UNIONS_PAIRWISE_DISJOINT o
      lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; LEFT_COSET_AS_IMAGE] THEN
    MP_TAC(ISPECL [`D:(B->B)group`; `H1:(B->B)->bool`]
        PAIRWISE_DISJOINT_LEFT_COSETS) THEN
    ASM_REWRITE_TAC[SIMPLE_IMAGE; ETA_AX; LEFT_COSET_AS_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(@g:B->B. g IN left_coset D x (H1:(B->B)->bool)) IN left_coset D
      x H1` MP_TAC THENL
   [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:B->B` THEN
    ASM_SIMP_TAC[IN_LEFT_COSET_SELF];
    ALL_TAC] THEN
  SPEC_TAC(`@g:B->B. g IN left_coset D x (H1:(B->B)->bool)`,`s:B->B`) THEN
  X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(s:B->B) IN group_carrier D` ASSUME_TAC THENL
   [UNDISCH_TAC `(s:B->B) IN left_coset D x (H1:(B->B)->bool)` THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN ASM_SMT_TAC[GROUP_MUL;
        SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `left_coset D x (H1:(B->B)->bool) = IMAGE (group_mul D (s:B->B))
      H1` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM LEFT_COSET_AS_IMAGE] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`D:(B->B)group`; `H1:(B->B)->bool`; `s:B->B`; `x:B->B`]
        LEFT_COSETS_EQ) THEN
    ASM_REWRITE_TAC[IN_DISJOINT] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `s:B->B` THEN ASM_SIMP_TAC[IN_LEFT_COSET_SELF];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:B->B`; `v:B->B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`D:(B->B)group`; `s:B->B`; `u:B->B`; `v:B->B`]
        GROUP_MUL_LCANCEL) THEN
    ASM_SMT_TAC[SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(fraction_ring(adic_completion_ring (ring_of_integers (l:B
       ring)) (Q:B->bool)),
                      fraction_ring(adic_completion_ring (ring_of_integers l)
                          Q))
      (adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
          (s:B->B) Q Q)`
  (MP_TAC o ISPECL
   [`\t:B->B. adic_completion_field_hom (ring_of_integers (l:B
       ring),ring_of_integers l) t (Q:B->bool) Q b`;
    `H1:(B->B)->bool`] o MATCH_MP RING_HOMOMORPHISM_PRODUCT) THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        (Q:B->bool))` THEN
    ASM_SMT_TAC[SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:B->B) IN group_carrier D` ASSUME_TAC THENL [ASM SET_TAC[];
      ALL_TAC] THEN
  ASM_SIMP_TAC[o_THM]);;

let LOCAL_NORM_DECOMPOSITION_PRODUCT_TOWER =
  let vl_m = `subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))`
      in
  let vl_q = `{y | y IN ring_carrier(ring_of_integers(subfield_generated (l:B
      ring)
                                       (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}` in
  let vl_cs_tm = `!(k:A ring) (l:B ring) (h:A->B) (Q:B->bool) (H1:(B->B)->bool)
      b.
          number_field l /\ prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0
              l}) /\
          H1 subgroup_of decomposition_group(k,l) h Q /\
          FINITE(group_carrier(decomposition_group(k,l) h Q)) /\
          b IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
              l) Q))
          ==> ring_product (fraction_ring(adic_completion_ring (ring_of_integers
              l) Q))
                (group_carrier(decomposition_group(k,l) h Q))
                (\f. adic_completion_field_hom (ring_of_integers
                    l,ring_of_integers l) f Q Q b) =
              ring_product (fraction_ring(adic_completion_ring (ring_of_integers
                  l) Q))
                (IMAGE (\g. left_coset (decomposition_group(k,l) h Q) g H1)
                       (group_carrier(decomposition_group(k,l) h Q)))
                (\X. adic_completion_field_hom (ring_of_integers
                    l,ring_of_integers l) (@g. g IN X) Q Q
                      (ring_product (fraction_ring(adic_completion_ring
                          (ring_of_integers l) Q)) H1
                        (\t. adic_completion_field_hom (ring_of_integers
                            l,ring_of_integers l) t Q Q b)))` in
  let vl_b = last(fst(strip_forall vl_cs_tm)) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (Q:B->bool) (H1:(B->B)->bool)
       b.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
          H1 subgroup_of decomposition_group(k,l) h Q /\
          b IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
              l) Q))
          ==> ring_product (fraction_ring(adic_completion_ring (ring_of_integers
              l) Q))
                (group_carrier(decomposition_group(k,l) h Q))
                (\f. adic_completion_field_hom (ring_of_integers
                    l,ring_of_integers l) f Q Q b) =
              adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
                  h P Q
               (algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P),
                  fraction_ring(adic_completion_ring
                    (ring_of_integers (subfield_generated l (fixed_field l H1)))
                    {y | y IN ring_carrier(ring_of_integers (subfield_generated
                        l (fixed_field l H1))) /\
                         I y IN Q}))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers (subfield_generated l
                       (fixed_field l H1))) h P
                   {y | y IN ring_carrier(ring_of_integers (subfield_generated l
                       (fixed_field l H1))) /\
                        I y IN Q})
                 (algebra_norm
                   (fraction_ring(adic_completion_ring
                      (ring_of_integers (subfield_generated l (fixed_field l
                          H1)))
                      {y | y IN ring_carrier(ring_of_integers
                          (subfield_generated l (fixed_field l H1))) /\
                           I y IN Q}),
                    fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                   (adic_completion_field_hom
                     (ring_of_integers (subfield_generated l (fixed_field l
                         H1)),ring_of_integers l) I
                     {y | y IN ring_carrier(ring_of_integers (subfield_generated
                         l (fixed_field l H1))) /\
                          I y IN Q} Q) b))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
        `H1:(B->B)->bool`]
      DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
        `H1:(B->B)->bool`]
      DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `~(Q = {ring_0(l:B ring)})` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(decomposition_group(k:A ring,l:B ring)
        (h:A->B) (Q:B->bool)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))` THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; SUBSET; IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW)
          THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
        `H1:(B->B)->bool`; vl_b]
      DECOMPOSITION_SUBGROUP_PRODUCT_COSET_SPLIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [vl_m; `l:B ring`; `I:B->B`; vl_q; `Q:B->bool`; vl_b]
      NUMBER_FIELD_COMPLETION_NORM_PRODUCT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC LOCAL_COSET_PRODUCT_FIXED_FIELD_NORM THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]);;

let LOCAL_NORM_DECOMPOSITION_PRODUCT_UNIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (Q:B->bool) a c b.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        FINITE(group_carrier(decomposition_group(k,l) h Q)) /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P)) a
            /\
        c IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) P)) /\
        b IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            l) Q)) /\
        ring_mul (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
          (ring_product (fraction_ring(adic_completion_ring (ring_of_integers l)
              Q))
            (group_carrier(decomposition_group(k,l) h Q))
            (\f. adic_completion_field_hom (ring_of_integers l,ring_of_integers
                l) f Q Q b))
          (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
              Q c) =
        adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P Q
            a
        ==> ring_unit (fraction_ring(adic_completion_ring (ring_of_integers l)
            Q)) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
        (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
  SUBGOAL_THEN
   `adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers (l:B
       ring)) (h:A->B)
      (P:A->bool) (Q:B->bool) c IN
          ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
              Q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (P:A->bool))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
       (Q:B->bool)))
      (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
          l) (h:A->B) (P:A->bool) Q a)`
  MP_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (P:A->bool))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  ASM_SIMP_TAC[RING_UNIT_MUL_EQ; RING_PRODUCT; RING_UNIT_PRODUCT] THEN
  DISCH_THEN(MP_TAC o SPEC `I:B->B` o CONJUNCT1) THEN
  REWRITE_TAC[REWRITE_RULE[CONJUNCT1(CONJUNCT2 DECOMPOSITION_GROUP)]
    (ISPEC `decomposition_group(k:A ring,l:B ring) (h:A->B) (Q:B->bool)`
        GROUP_ID)] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_HOM_I; DEDEKIND_RING_OF_INTEGERS; CONJUNCT1
      RING_OF_INTEGERS]);;

let RING_MONOMORPHISM_MUL_EQ = prove
 (`!r r' (f:A->B). ring_monomorphism(r,r') f
     ==> !x y z. x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier
         r
                 ==> (ring_mul r' (f x) (f y) = f z <=> ring_mul r x y = z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_THEN(fun th ->
      ASM_SIMP_TAC[GSYM th]) THEN
  EQ_TAC THENL [DISCH_TAC; SIMP_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[RING_MUL]);;

let LOCAL_NORM_INDEX_LE_DECOMPOSITION_TOWER_ELEMENT =
  let vl_m = `subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))`
      in
  let vl_q = `{y | y IN ring_carrier(ring_of_integers(subfield_generated (l:B
      ring)
                                       (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}` in
  let vl_ce_tm = `!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (Q:B->bool)
      (H1:(B->B)->bool) a c1 b1 c2 b2.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
          H1 subgroup_of decomposition_group(k,l) h Q /\
          a IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
              k) P)) /\ c1 IN ring_carrier(fraction_ring(adic_completion_ring
                  (ring_of_integers k) P)) /\
          b1 IN ring_carrier(fraction_ring(adic_completion_ring
              (ring_of_integers (subfield_generated l (fixed_field l H1))) {y |
                  y IN ring_carrier(ring_of_integers (subfield_generated l
                      (fixed_field l H1))) /\ I y IN Q})) /\ c2 IN
                          ring_carrier(fraction_ring(adic_completion_ring
                              (ring_of_integers (subfield_generated l
                                  (fixed_field l H1))) {y | y IN
                                      ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q})) /\
          b2 IN ring_carrier(fraction_ring(adic_completion_ring
              (ring_of_integers l) Q))
          ==> ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
              (subfield_generated l (fixed_field l H1))) {y | y IN
                  ring_carrier(ring_of_integers (subfield_generated l
                      (fixed_field l H1))) /\ I y IN Q}))
               (ring_product (fraction_ring(adic_completion_ring
                   (ring_of_integers (subfield_generated l (fixed_field l H1)))
                       {y | y IN ring_carrier(ring_of_integers
                           (subfield_generated l (fixed_field l H1))) /\ I y IN
                               Q}))
        (group_carrier(decomposition_group(k,subfield_generated l (fixed_field l
            H1)) h {y | y IN ring_carrier(ring_of_integers (subfield_generated l
                (fixed_field l H1))) /\ I y IN Q}))
                 (\f. adic_completion_field_hom (ring_of_integers
                     (subfield_generated l (fixed_field l H1)),ring_of_integers
                         (subfield_generated l (fixed_field l H1))) f {y | y IN
                             ring_carrier(ring_of_integers (subfield_generated l
                                 (fixed_field l H1))) /\ I y IN Q} {y | y IN
                                     ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} b1))
               (adic_completion_field_hom (ring_of_integers k,ring_of_integers
                   (subfield_generated l (fixed_field l H1))) h P {y | y IN
                       ring_carrier(ring_of_integers (subfield_generated l
                           (fixed_field l H1))) /\ I y IN Q} c1) =
                               adic_completion_field_hom (ring_of_integers
                                   k,ring_of_integers (subfield_generated l
                                       (fixed_field l H1))) h P {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} a /\
              ring_mul (fraction_ring(adic_completion_ring (ring_of_integers l)
                  Q))
               (ring_product (fraction_ring(adic_completion_ring
                   (ring_of_integers l) Q))
                       (group_carrier(decomposition_group(subfield_generated l
                           (fixed_field l H1),l) I Q))
                 (\f. adic_completion_field_hom (ring_of_integers
                     l,ring_of_integers l) f Q Q b2))
               (adic_completion_field_hom (ring_of_integers (subfield_generated
                   l (fixed_field l H1)),ring_of_integers l) I {y | y IN
                       ring_carrier(ring_of_integers (subfield_generated l
                           (fixed_field l H1))) /\ I y IN Q} Q c2) =
                               adic_completion_field_hom (ring_of_integers
                                   (subfield_generated l (fixed_field l
                                       H1)),ring_of_integers l) I {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} Q b1
              ==> ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
                  l) Q))
                   (ring_product (fraction_ring(adic_completion_ring
                       (ring_of_integers l) Q))
                           (group_carrier(decomposition_group(k,l) h Q))
                     (\f. adic_completion_field_hom (ring_of_integers
                         l,ring_of_integers l) f Q Q b2))
                   (adic_completion_field_hom (ring_of_integers
                       k,ring_of_integers l) h P Q (ring_mul
                           (fraction_ring(adic_completion_ring (ring_of_integers
                               k) P)) c1
        (algebra_norm(fraction_ring(adic_completion_ring (ring_of_integers k)
            P),fraction_ring(adic_completion_ring (ring_of_integers
                (subfield_generated l (fixed_field l H1))) {y | y IN
                    ring_carrier(ring_of_integers (subfield_generated l
                        (fixed_field l H1))) /\ I y IN Q}))
                            (adic_completion_field_hom (ring_of_integers
                                k,ring_of_integers (subfield_generated l
                                    (fixed_field l H1))) h P {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q}) c2))) =
                                        adic_completion_field_hom
                                        (ring_of_integers k,ring_of_integers l)
                                        h P Q a` in
  let vl_ce_vars = fst(strip_forall vl_ce_tm) in
  let vl_b1 = el 8 vl_ce_vars and vl_b2 = el 10 vl_ce_vars in
  prove
   (vl_ce_tm,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
        `H1:(B->B)->bool`]
      DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
        `H1:(B->B)->bool`]
      DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; vl_m; `h:A->B`; `P:A->bool`; vl_q]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> let mth = CONJUNCT1(CONJUNCT2(CONJUNCT2 th)) in
      ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_MUL_EQ mth) THEN
      ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM mth)) THEN
    MP_TAC(ISPECL [vl_m; `l:B ring`; `I:B->B`; vl_q; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_MUL_EQ o CONJUNCT1 o
        CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_MUL_EQ o CONJUNCT1 o
        CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; vl_m; `h:A->B`; `P:A->bool`; vl_q; vl_b1]
      NUMBER_FIELD_COMPLETION_NORM_PRODUCT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [vl_m; `l:B ring`; `I:B->B`; vl_q; `Q:B->bool`; vl_b2]
      NUMBER_FIELD_COMPLETION_NORM_PRODUCT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
        `H1:(B->B)->bool`; vl_b2]
      LOCAL_NORM_DECOMPOSITION_PRODUCT_TOWER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_MUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[ALGEBRA_NORM_MUL; ALGEBRA_TRACE_NORM_IN_CARRIER; GSYM
        RING_MUL_ASSOC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]);;

let RING_MONOMORPHISM_UNIT_RIGHT = prove
 (`!r r' (f:A->B) x c a.
        ring_monomorphism(r,r') f /\ x IN ring_carrier r /\ c IN ring_carrier r
            /\
        ring_unit r a /\ ring_mul r' (f x) (f c) = f a
        ==> ring_unit r c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_MUL_EQ) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `c:A`; `a:A`]) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(fun th -> UNDISCH_TAC `ring_unit r (a:A)` THEN REWRITE_TAC[SYM th])
      THEN
  ASM_SIMP_TAC[RING_UNIT_MUL_EQ]);;

let LOCAL_NORM_INDEX_LE_DECOMPOSITION_TOWER =
  let vl_m = `subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))`
      in
  let vl_q = `{y | y IN ring_carrier(ring_of_integers(subfield_generated (l:B
      ring)
                                       (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}` in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (Q:B->bool) (H1:(B->B)->bool).
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
          H1 subgroup_of decomposition_group(k,l) h Q /\
          cyclic_group(decomposition_group(subfield_generated l (fixed_field l
              H1),l) I Q) /\
          (?cs. FINITE cs /\ CARD cs <=
              CARD(group_carrier(decomposition_group(k,subfield_generated l
                  (fixed_field l H1)) h {y | y IN ring_carrier(ring_of_integers
                      (subfield_generated l (fixed_field l H1))) /\ I y IN Q}))
                          /\
                (!c. c IN cs ==> ring_unit (fraction_ring(adic_completion_ring
                    (ring_of_integers k) P)) c) /\
                !a. ring_unit (fraction_ring(adic_completion_ring
                    (ring_of_integers k) P)) a
                    ==> ?c b. c IN cs /\ b IN ring_carrier
                        (fraction_ring(adic_completion_ring (ring_of_integers
                            (subfield_generated l (fixed_field l H1))) {y | y IN
                                ring_carrier(ring_of_integers
                                    (subfield_generated l (fixed_field l H1)))
                                        /\ I y IN Q})) /\
                              ring_mul (fraction_ring(adic_completion_ring
                                  (ring_of_integers (subfield_generated l
                                      (fixed_field l H1))) {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q}))
                               (ring_product (fraction_ring(adic_completion_ring
                                   (ring_of_integers (subfield_generated l
                                       (fixed_field l H1))) {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q}))
        (group_carrier(decomposition_group(k,subfield_generated l (fixed_field l
            H1)) h {y | y IN ring_carrier(ring_of_integers (subfield_generated l
                (fixed_field l H1))) /\ I y IN Q}))
                                 (\f. adic_completion_field_hom
                                       (ring_of_integers (subfield_generated l
                                        (fixed_field l H1)),ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) f {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} b))
                               (adic_completion_field_hom (ring_of_integers
                                   k,ring_of_integers (subfield_generated l
                                       (fixed_field l H1))) h P {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} c) =
                                        adic_completion_field_hom
                                        (ring_of_integers k,ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) h P {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} a)
          ==> ?cs. FINITE cs /\ CARD cs <=
              CARD(group_carrier(decomposition_group(k,l) h Q)) /\
                   (!c. c IN cs ==> ring_unit
                       (fraction_ring(adic_completion_ring (ring_of_integers k)
                           P)) c) /\
                   !a. ring_unit (fraction_ring(adic_completion_ring
                       (ring_of_integers k) P)) a
                       ==> ?c b. c IN cs /\ b IN ring_carrier
                           (fraction_ring(adic_completion_ring (ring_of_integers
                               l) Q)) /\
                                 ring_mul (fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q))
                                  (ring_product
                                      (fraction_ring(adic_completion_ring
                                        (ring_of_integers l) Q))
                                        (group_carrier(decomposition_group(k,l)
                                        h Q))
                                    (\f. adic_completion_field_hom
                                          (ring_of_integers l,ring_of_integers
                                        l) f Q Q b))
                                  (adic_completion_field_hom (ring_of_integers
                                      k,ring_of_integers l) h P Q c) =
                                        adic_completion_field_hom
                                        (ring_of_integers k,ring_of_integers l)
                                        h P Q a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
        `H1:(B->B)->bool`]
      DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
        `H1:(B->B)->bool`]
      DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(decomposition_group(k:A
        ring,subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool)))
            (h:A->B) {y | y IN ring_carrier(ring_of_integers (subfield_generated
                (l:B ring) (fixed_field l (H1:(B->B)->bool)))) /\ I y IN
                    (Q:B->bool)}))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(galois_group(k:A ring,subfield_generated (l:B
          ring) (fixed_field l (H1:(B->B)->bool))) (h:A->B))` THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; SUBSET; IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MP_TAC(ISPECL [`k:A ring`; vl_m; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [vl_m; `l:B ring`; `I:B->B`; vl_q; `Q:B->bool`]
      LOCAL_NORM_INDEX_LE_DECOMPOSITION_CYCLIC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `cs2:((num->B->bool)#(num->B->bool)->bool)->bool`
        STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{c | c IN IMAGE (\z. ring_mul
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (P:A->bool))) (FST z)
                (algebra_norm(fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring))
                        (P:A->bool)),fraction_ring(adic_completion_ring
                            (ring_of_integers (subfield_generated (l:B ring)
                                (fixed_field l (H1:(B->B)->bool)))) {y | y IN
                                    ring_carrier(ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}))
                                        (adic_completion_field_hom
                                        (ring_of_integers (k:A
                                        ring),ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool))))
                                        (h:A->B) (P:A->bool) {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}) (SND z)))
                       ((cs:((num->A->bool)#(num->A->bool)->bool)->bool) CROSS
                           (cs2:((num->B->bool)#(num->B->bool)->bool)->bool)) /\
                               ring_unit (fraction_ring(adic_completion_ring
                                   (ring_of_integers (k:A ring)) (P:A->bool)))
                                       c}` THEN
    SUBGOAL_THEN `FINITE(IMAGE (\z. ring_mul (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (P:A->bool))) (FST z)
            (algebra_norm(fraction_ring(adic_completion_ring (ring_of_integers
                (k:A ring)) (P:A->bool)),fraction_ring(adic_completion_ring
                    (ring_of_integers (subfield_generated (l:B ring)
                        (fixed_field l (H1:(B->B)->bool)))) {y | y IN
                            ring_carrier(ring_of_integers (subfield_generated
                                (l:B ring) (fixed_field l (H1:(B->B)->bool))))
                                    /\ I y IN (Q:B->bool)}))
                                        (adic_completion_field_hom
                                        (ring_of_integers (k:A
                                        ring),ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool))))
                                        (h:A->B) (P:A->bool) {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}) (SND z)))
                       ((cs:((num->A->bool)#(num->A->bool)->bool)->bool) CROSS
                           (cs2:((num->B->bool)#(num->B->bool)->bool)->bool)))`
                               ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `CARD(IMAGE (\z. ring_mul (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (P:A->bool))) (FST z)
              (algebra_norm(fraction_ring(adic_completion_ring (ring_of_integers
                  (k:A ring)) (P:A->bool)),fraction_ring(adic_completion_ring
                      (ring_of_integers (subfield_generated (l:B ring)
                          (fixed_field l (H1:(B->B)->bool)))) {y | y IN
                              ring_carrier(ring_of_integers (subfield_generated
                                  (l:B ring) (fixed_field l (H1:(B->B)->bool))))
                                      /\ I y IN (Q:B->bool)}))
                                        (adic_completion_field_hom
                                        (ring_of_integers (k:A
                                        ring),ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool))))
                                        (h:A->B) (P:A->bool) {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}) (SND z)))
                       ((cs:((num->A->bool)#(num->A->bool)->bool)->bool) CROSS
                           (cs2:((num->B->bool)#(num->B->bool)->bool)->bool)))`
                               THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN
        CONJ_TAC THENL [REWRITE_TAC[SUBSET_RESTRICT]; FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD((cs:((num->A->bool)#
          (num->A->bool)->bool)->bool) CROSS (cs2:((num->B->bool)#
              (num->B->bool)->bool)->bool))` THEN
      CONJ_TAC THENL [MATCH_MP_TAC CARD_IMAGE_LE THEN
          ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARD_CROSS] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_binary "*" o lhs o concl)) THEN
      MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `CARD(group_carrier(decomposition_group(subfield_generated (l:B
          ring) (fixed_field l (H1:(B->B)->bool)),l) (I:B->B) (Q:B->bool)))`
              THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[LE_REFL]];
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    X_GEN_TAC `a:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `ring_unit
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (P:A->bool))) (a:(num->A->bool)#(num->A->bool)->bool)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:(num->A->bool)#(num->A->bool)->bool`
        (X_CHOOSE_THEN `b1:(num->B->bool)#(num->B->bool)->bool`
            STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; vl_m; `h:A->B`; `P:A->bool`; vl_q;
        `a:(num->A->bool)#(num->A->bool)->bool`; `c1:(num->A->bool)#
            (num->A->bool)->bool`; `b1:(num->B->bool)#(num->B->bool)->bool`]
      LOCAL_NORM_DECOMPOSITION_PRODUCT_UNIT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:(num->B->bool)#(num->B->bool)->bool`
        (X_CHOOSE_THEN `b2:(num->B->bool)#(num->B->bool)->bool`
            STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
        `H1:(B->B)->bool`;
                   `a:(num->A->bool)#(num->A->bool)->bool`; `c1:(num->A->bool)#
                       (num->A->bool)->bool`; `b1:(num->B->bool)#
                           (num->B->bool)->bool`; `c2:(num->B->bool)#
                               (num->B->bool)->bool`; `b2:(num->B->bool)#
                                   (num->B->bool)->bool`]
        LOCAL_NORM_INDEX_LE_DECOMPOSITION_TOWER_ELEMENT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `ring_unit (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (P:A->bool))) (ring_mul
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                (P:A->bool))) (c1:(num->A->bool)#(num->A->bool)->bool)
                    (algebra_norm(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring))
                            (P:A->bool)),fraction_ring(adic_completion_ring
                                (ring_of_integers (subfield_generated (l:B ring)
                                    (fixed_field l (H1:(B->B)->bool)))) {y | y
                                        IN ring_carrier(ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}))
                                        (adic_completion_field_hom
                                        (ring_of_integers (k:A
                                        ring),ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool))))
                                        (h:A->B) (P:A->bool) {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}) (c2:(num->B->bool)#
                                        (num->B->bool)->bool)))` ASSUME_TAC
                                        THENL
     [MATCH_MP_TAC(ISPECL [`fraction_ring(adic_completion_ring (ring_of_integers
         (k:A ring)) (P:A->bool))`; `fraction_ring(adic_completion_ring
             (ring_of_integers (l:B ring)) (Q:B->bool))`;
                 `adic_completion_field_hom (ring_of_integers (k:A
                     ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool)
                         (Q:B->bool)`;
                             `algebra_norm(fraction_ring(adic_completion_ring
                                 (ring_of_integers (k:A ring))
        (P:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers
            (subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))))
                {y | y IN ring_carrier(ring_of_integers (subfield_generated (l:B
                    ring) (fixed_field l (H1:(B->B)->bool)))) /\ I y IN
                        (Q:B->bool)})) (adic_completion_field_hom
                            (ring_of_integers (k:A ring),ring_of_integers
                                (subfield_generated (l:B ring) (fixed_field l
                                    (H1:(B->B)->bool)))) (h:A->B) (P:A->bool) {y
                                        | y IN ring_carrier(ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)})
        (algebra_norm(fraction_ring(adic_completion_ring (ring_of_integers
            (subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))))
                {y | y IN ring_carrier(ring_of_integers (subfield_generated (l:B
                    ring) (fixed_field l (H1:(B->B)->bool)))) /\ I y IN
                        (Q:B->bool)}),fraction_ring(adic_completion_ring
                            (ring_of_integers (l:B ring)) (Q:B->bool)))
                                (adic_completion_field_hom (ring_of_integers
                                    (subfield_generated (l:B ring) (fixed_field
                                        l (H1:(B->B)->bool))),ring_of_integers
                                        (l:B ring)) (I:B->B) {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)} (Q:B->bool))
                                        (b2:(num->B->bool)#
                                        (num->B->bool)->bool))`;
                           `ring_mul (fraction_ring(adic_completion_ring
                               (ring_of_integers (k:A ring)) (P:A->bool)))
                                   (c1:(num->A->bool)#(num->A->bool)->bool)
        (algebra_norm(fraction_ring(adic_completion_ring (ring_of_integers (k:A
            ring)) (P:A->bool)),fraction_ring(adic_completion_ring
                (ring_of_integers (subfield_generated (l:B ring) (fixed_field l
                    (H1:(B->B)->bool)))) {y | y IN ring_carrier(ring_of_integers
                        (subfield_generated (l:B ring) (fixed_field l
                            (H1:(B->B)->bool)))) /\ I y IN (Q:B->bool)}))
                                (adic_completion_field_hom (ring_of_integers
                                    (k:A ring),ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool))))
                                        (h:A->B) (P:A->bool) {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}) (c2:(num->B->bool)#
                                        (num->B->bool)->bool))`;
                                        `a:(num->A->bool)#(num->A->bool)->bool`]
                                        RING_MONOMORPHISM_UNIT_RIGHT) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
          CONJUNCT2 o CONJUNCT2)] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
          `H1:(B->B)->bool`; `b2:(num->B->bool)#(num->B->bool)->bool`]
        LOCAL_NORM_DECOMPOSITION_PRODUCT_TOWER) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
      ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_MUL;
          RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_mul (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (P:A->bool))) (c1:(num->A->bool)#
            (num->A->bool)->bool)
                (algebra_norm(fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring))
                        (P:A->bool)),fraction_ring(adic_completion_ring
                            (ring_of_integers (subfield_generated (l:B ring)
                                (fixed_field l (H1:(B->B)->bool)))) {y | y IN
                                    ring_carrier(ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}))
                                        (adic_completion_field_hom
                                        (ring_of_integers (k:A
                                        ring),ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool))))
                                        (h:A->B) (P:A->bool) {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}) (c2:(num->B->bool)#
                                        (num->B->bool)->bool))`;
                                        `b2:(num->B->bool)#
                                        (num->B->bool)->bool`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST; SND]
        THEN
    MAP_EVERY EXISTS_TAC [`c1:(num->A->bool)#(num->A->bool)->bool`;
        `c2:(num->B->bool)#(num->B->bool)->bool`] THEN ASM_REWRITE_TAC[]);;

let MULT_EQ_LT_FACTOR = prove
 (`!m c n. m * c = n /\ 2 <= c /\ ~(n = 0) ==> m < n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES]
      THENL
   [ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `m * 2` THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let LOCAL_NORM_INDEX_LE_DECOMPOSITION_ABELIAN =
  let vl_bt_abel_tm = 
   `!(k:A ring) (l:B ring) (h:A->B) P Q.
          number_field (k:A ring) /\ number_field (l:B ring) /\
              ring_homomorphism(k,l) (h:A->B) /\
          galois_extension(k,l) h /\
          prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) (Q:B->bool) /\ IMAGE h P SUBSET Q /\
          abelian_group(galois_group(k,l) h)
          ==> ?cs. FINITE cs /\ CARD cs <=
              CARD(group_carrier(decomposition_group(k,l) h Q)) /\
               (!c. c IN cs ==> ring_unit (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P)) c) /\
               !a. ring_unit (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P)) a
                   ==> ?c b. c IN cs /\
                             b IN ring_carrier
                                 (fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)) /\
                             ring_mul (fraction_ring(adic_completion_ring
                                 (ring_of_integers l) Q))
                              (ring_product (fraction_ring(adic_completion_ring
                                  (ring_of_integers l) Q))
                                (group_carrier(decomposition_group(k,l) h Q))
                                (\f. adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                        Q Q b))
                              (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P Q c)
                                    =
                             adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h P Q a`
                                  in
  let vl_sh_tm =
    let vs, body = strip_forall vl_bt_abel_tm in
    mk_forall(`n:num`, list_mk_forall(vs,
      mk_imp(mk_eq(`CARD(group_carrier(decomposition_group(k:A ring,l:B ring)
          (h:A->B) (Q:B->bool)))`, `n:num`), body))) in
  prove
   (vl_bt_abel_tm,
    SUBGOAL_THEN vl_sh_tm (fun th -> REPEAT GEN_TAC THEN
        MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
            `Q:B->bool`]
          (SPEC `CARD(group_carrier(decomposition_group(k:A ring,l:B ring)
              (h:A->B) (Q:B->bool)))` th)) THEN
        REWRITE_TAC[]) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
        `Q:B->bool`] THEN
    DISCH_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `cyclic_group(decomposition_group(k:A ring,l:B ring) (h:A->B)
        (Q:B->bool))` THENL
     [MATCH_MP_TAC LOCAL_NORM_INDEX_LE_DECOMPOSITION_CYCLIC THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?g:B->B. g IN group_carrier(decomposition_group(k:A ring,l:B
        ring) (h:A->B) (Q:B->bool)) /\ ~(g = I)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~cyclic_group(decomposition_group(k:A ring,l:B ring) (h:A->B)
         (Q:B->bool))` THEN
      MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
      DISCH_THEN(fun th -> MATCH_MP_TAC TRIVIAL_IMP_CYCLIC_GROUP THEN MP_TAC th)
          THEN
      REWRITE_TAC[trivial_group; CONJUNCT1(CONJUNCT2 DECOMPOSITION_GROUP)] THEN
      MP_TAC(ISPEC `decomposition_group(k:A ring,l:B ring) (h:A->B) (Q:B->bool)`
          GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 DECOMPOSITION_GROUP)] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(decomposition_group(k:A ring,l:B ring)
        (h:A->B) (Q:B->bool)))` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))` THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; SUBSET; IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW)
          THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `CARD(group_carrier(decomposition_group(k:A ring,l:B ring)
         (h:A->B) (Q:B->bool))) = n` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASSUME_TAC(ISPECL [`decomposition_group(k:A ring,l:B ring) (h:A->B)
        (Q:B->bool)`; `{g:B->B}`] SUBGROUP_SUBGROUP_GENERATED) THEN
    SUBGOAL_THEN `2 <= CARD(group_carrier(subgroup_generated
        (decomposition_group(k:A ring,l:B ring) (h:A->B) (Q:B->bool))
            {g:B->B}))` ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD{g:B->B,I}` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY] THEN ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM_REWRITE_TAC[SING_SUBSET;
             IN_SING];
          UNDISCH_TAC `(group_carrier(subgroup_generated
              (decomposition_group(k:A ring,l:B ring) (h:A->B) (Q:B->bool))
                  {g:B->B})) subgroup_of (decomposition_group(k:A ring,l:B ring)
                      (h:A->B) (Q:B->bool))` THEN
          REWRITE_TAC[subgroup_of; CONJUNCT1(CONJUNCT2 DECOMPOSITION_GROUP)]
              THEN SIMP_TAC[]];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
            `group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                (Q:B->bool))` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(group_carrier(subgroup_generated (decomposition_group(k:A
            ring,l:B ring) (h:A->B) (Q:B->bool)) {g:B->B})) subgroup_of
                (decomposition_group(k:A ring,l:B ring) (h:A->B) (Q:B->bool))`
                    THEN SIMP_TAC[subgroup_of]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
        `group_carrier(subgroup_generated (decomposition_group(k:A ring,l:B
            ring) (h:A->B) (Q:B->bool)) {g:B->B})`]
                DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
        `group_carrier(subgroup_generated (decomposition_group(k:A ring,l:B
            ring) (h:A->B) (Q:B->bool)) {g:B->B})`]
      DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
        `g:B->B`]
      DECOMPOSITION_SUBGROUP_FIXED_FIELD_CYCLIC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `CARD(group_carrier(decomposition_group(k:A
        ring,subfield_generated (l:B ring) (fixed_field l
            (group_carrier(subgroup_generated (decomposition_group(k:A ring,l:B
                ring) (h:A->B) (Q:B->bool)) {g:B->B})))) (h:A->B) {y | y IN
                    ring_carrier(ring_of_integers (subfield_generated (l:B ring)
                        (fixed_field l (group_carrier(subgroup_generated
                            (decomposition_group(k:A ring,l:B ring) (h:A->B)
                                (Q:B->bool)) {g:B->B}))))) /\ I y IN
                                    (Q:B->bool)}))`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MULT_EQ_LT_FACTOR THEN EXISTS_TAC
         `CARD(group_carrier(subgroup_generated (decomposition_group(k:A
             ring,l:B ring) (h:A->B) (Q:B->bool)) {g:B->B}))` THEN
                 ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`k:A ring`; `subfield_generated (l:B ring)
        (fixed_field l (group_carrier(subgroup_generated
            (decomposition_group(k:A ring,l:B ring) (h:A->B) (Q:B->bool))
                {g:B->B})))`; `h:A->B`; `P:A->bool`; `{y | y IN
                    ring_carrier(ring_of_integers (subfield_generated (l:B ring)
                        (fixed_field l (group_carrier(subgroup_generated
                            (decomposition_group(k:A ring,l:B ring) (h:A->B)
                                (Q:B->bool)) {g:B->B}))))) /\ I y IN
                                    (Q:B->bool)}`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
        `group_carrier(subgroup_generated (decomposition_group(k:A ring,l:B
            ring) (h:A->B) (Q:B->bool)) {g:B->B})`]
      LOCAL_NORM_INDEX_LE_DECOMPOSITION_TOWER) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
        ACCEPT_TAC]);;

let DECOMPOSITION_GROUP_ADIC_COMPLETION_FIELD_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Q:B->bool) (f:B->B).
        number_field l /\ prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0
            l}) /\
        f IN group_carrier(decomposition_group(k,l) h Q)
        ==> ring_homomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q),
              fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
                 f Q Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      STRIP_TAC THEN
  SUBGOAL_THEN `ring_isomorphism(ring_of_integers l,ring_of_integers l)
      (f:B->B)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ring_automorphism] THEN
    MATCH_MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`]
      GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                 `f:B->B`; `Q:B->bool`; `Q:B->bool`]
                     ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])]);;

let UNIT_GROUP_HOMOMORPHISM_NORM_COSET_EQ = prove
 (`!(G:C group) (kp:A ring) (lq:B ring) (psi:A->C) (iota:A->B) (nl:B->B) a c b.
        group_homomorphism(unit_group kp,G) psi /\ ring_homomorphism(kp,lq) iota
            /\
        (!a b. ring_unit kp a /\ b IN ring_carrier lq /\ nl b = iota a ==> psi a
            = group_id G) /\
        (!x. x IN ring_carrier lq ==> nl x IN ring_carrier lq) /\
        ring_unit kp a /\ ring_unit kp c /\ b IN ring_carrier lq /\
        ring_mul lq (nl b) (iota c) = iota a
        ==> psi a = psi c`,
  REPEAT GEN_TAC THEN INTRO_TAC "hom iota d2 nlc ua uc b e" THEN
  SUBGOAL_THEN `ring_unit kp (ring_mul kp (a:A) (ring_inv kp c))` (LABEL_TAC
      "un") THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul kp (ring_mul kp (a:A) (ring_inv kp c)) c = a`
      (LABEL_TAC "nc") THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID;
       RING_UNIT_IN_CARRIER; RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nl:B->B) b = (iota:A->B) (ring_mul kp a (ring_inv kp c))`
      (LABEL_TAC "nb") THENL
   [MATCH_MP_TAC(ISPECL [`lq:B ring`; `(iota:A->B) c`] RING_MUL_RCANCEL) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "nlc" MATCH_MP_TAC THEN USE_THEN "b" ACCEPT_TAC;
      MATCH_MP_TAC(ISPECL [`kp:A ring`; `lq:B ring`; `iota:A->B`]
          RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      MATCH_MP_TAC RING_UNIT_IMP_REGULAR THEN
      MATCH_MP_TAC(ISPECL [`kp:A ring`; `lq:B ring`; `iota:A->B`]
          RING_UNIT_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "e" SUBST1_TAC THEN
      MP_TAC(ISPECL [`kp:A ring`; `lq:B ring`; `iota:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
      USE_THEN "iota" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(MP_TAC o SPECL [`ring_mul kp (a:A) (ring_inv kp c)`; `c:A`])
          THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(psi:A->C) (ring_mul kp a (ring_inv kp c)) = group_id G`
      (LABEL_TAC "pn") THENL
   [USE_THEN "d2" MATCH_MP_TAC THEN EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
  USE_THEN "hom" (MP_TAC o SPECL [`ring_mul kp (a:A) (ring_inv kp c)`; `c:A`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN
      SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_MUL_LID THEN
  USE_THEN "hom" (MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let UNIT_GROUP_HOMOMORPHISM_KERNEL_NORMS_INDEX_LE = prove
 (`!(G:C group) (kp:A ring) (lq:B ring) (psi:A->C) (iota:A->B) (nl:B->B)
     (cs:A->bool) (D:C->bool).
        group_homomorphism(unit_group kp,G) psi /\ IMAGE psi {c | ring_unit kp
            c} = D /\
        ring_homomorphism(kp,lq) iota /\
        (!x. x IN ring_carrier lq ==> nl x IN ring_carrier lq) /\
        (!x y. x IN ring_carrier lq /\ y IN ring_carrier lq
               ==> nl(ring_mul lq x y) = ring_mul lq (nl x) (nl y)) /\
        nl(ring_1 lq) = ring_1 lq /\
        (!a b. ring_unit kp a /\ b IN ring_carrier lq /\ nl b = iota a ==> psi a
            = group_id G) /\
        (!a b c. ring_unit kp a /\ ring_unit kp c /\ b IN ring_carrier lq /\
                 ring_mul lq (nl b) (iota c) = iota a ==> ring_unit lq b) /\
        FINITE cs /\ CARD cs <= CARD D /\ (!c. c IN cs ==> ring_unit kp c) /\
        (!a. ring_unit kp a
             ==> ?c b. c IN cs /\ b IN ring_carrier lq /\ ring_mul lq (nl b)
                 (iota c) = iota a)
        ==> !a. ring_unit kp a /\ psi a = group_id G
                ==> ?b. b IN ring_carrier lq /\ nl b = iota a`,
  REPEAT GEN_TAC THEN INTRO_TAC
      "hom img iota nlc nlm nl1 d2 ub fin card csu rep" THEN
  SUBGOAL_THEN `!a c b. ring_unit kp a /\ ring_unit kp c /\ b IN ring_carrier lq
      /\
                        ring_mul lq ((nl:B->B) b) ((iota:A->B) c) = iota a ==>
                            (psi:A->C) a = psi c`
   (LABEL_TAC "s1") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`G:C group`; `kp:A ring`; `lq:B ring`; `psi:A->C`;
        `iota:A->B`; `nl:B->B`;
                         `a:A`; `c:A`; `b:B`]
                             UNIT_GROUP_HOMOMORPHISM_NORM_COSET_EQ) THEN
                                 ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (psi:A->C) cs = D` (LABEL_TAC "s2") THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `d:C` THEN
        EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN EXISTS_TAC `x:A`
         THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "csu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      USE_THEN "rep" (MP_TAC o C MATCH_MP (ASSUME `ring_unit kp (a:A)`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC))
          THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "s1" MATCH_MP_TAC THEN EXISTS_TAC `b:B` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN cs /\ y IN cs /\ (psi:A->C) x = psi y ==> x = y`
      (LABEL_TAC "inj") THENL
   [MP_TAC(ISPECL [`psi:A->C`; `cs:A->bool`] CARD_IMAGE_EQ_INJ) THEN
    USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN DISCH_THEN(MATCH_MP_TAC o
        fst o EQ_IMP_RULE) THEN
    REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_LE THEN USE_THEN "fin" ACCEPT_TAC;
      USE_THEN "s2" SUBST1_TAC THEN USE_THEN "card" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "rep" (MP_TAC o C MATCH_MP (ISPEC `kp:A ring` RING_UNIT_1)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `b1:B` (CONJUNCTS_THEN2
      (LABEL_TAC "c1")
    (CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "e1"))))) THEN
  SUBGOAL_THEN `ring_unit lq (b1:B)` (LABEL_TAC "ub1") THENL
   [USE_THEN "ub" MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`ring_1 kp:A`; `c1:A`]
       THEN
    ASM_SIMP_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(psi:A->C) c1 = group_id G` (LABEL_TAC "pc1") THENL
   [TRANS_TAC EQ_TRANS `(psi:A->C) (ring_1 kp)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "s1" MATCH_MP_TAC THEN EXISTS_TAC `b1:B`
         THEN
      ASM_SIMP_TAC[RING_UNIT_1];
      USE_THEN "hom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
          REWRITE_RULE[group_homomorphism]) THEN
      REWRITE_TAC[UNIT_GROUP]];
    ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  USE_THEN "rep" (MP_TAC o C MATCH_MP (ASSUME `ring_unit kp (a:A)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `c:A = c1` SUBST_ALL_TAC THENL
   [USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(psi:A->C) a` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "s1" MATCH_MP_TAC THEN EXISTS_TAC `b:B`
         THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nl:B->B) (ring_inv lq b1) = (iota:A->B) c1` (LABEL_TAC "ni")
      THENL
   [TRANS_TAC EQ_TRANS `ring_inv lq ((nl:B->B) b1)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN REPEAT CONJ_TAC
         THENL
       [USE_THEN "nlc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "nlc" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER;
            RING_UNIT_INV];
        TRANS_TAC EQ_TRANS `(nl:B->B) (ring_mul lq b1 (ring_inv lq b1))` THEN
            CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN USE_THEN "nlm" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_INV];
          ASM_SIMP_TAC[RING_MUL_RINV]]];
      MATCH_MP_TAC RING_RINV_UNIQUE THEN REPEAT CONJ_TAC THENL
       [USE_THEN "nlc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(ISPECL [`kp:A ring`; `lq:B ring`; `iota:A->B`]
            RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
        USE_THEN "e1" SUBST1_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
            ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul lq (b:B) (ring_inv lq b1)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_UNIT_IN_CARRIER; RING_UNIT_INV]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_mul lq ((nl:B->B) b) (nl(ring_inv lq b1))` THEN
      CONJ_TAC THENL
   [USE_THEN "nlm" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER;
       RING_UNIT_INV];
    USE_THEN "ni" SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* V1: the idelic Artin map is a local reciprocity map at each prime. The    *)
(* local let VL1_GFF of its proof copies                                     *)
(* GALOIS_GROUP_FINITE_FIELD_FROBENIUS_POW                                   *)
(* (FLT/lattice_twisted_count.ml:289), kept local since that file would add  *)
(* files to the closure.                                                     *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN =
  let vl_v1_t1 =
 `!(k:A ring) (l:B ring) (h:A->B)
   (art:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) P Q
   (jp:((num->A->bool)#(num->A->bool)->bool)->
       ((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
         art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
        (!x. x IN group_carrier(unit_group(adele_ring k))
             ==> (art x = group_id(galois_group(k,l) h) <=>
                  x IN group_setmul (unit_group(adele_ring k))
                        (principal_ideles k)
                        (IMAGE (idelic_norm (k,l) h)
                          (group_carrier(unit_group(adele_ring l)))))) /\
        IMAGE art (group_carrier(unit_group(adele_ring k))) =
        group_carrier(galois_group(k,l) h) /\
        (?S0 m0.
           FINITE S0 /\
           (!P. P IN S0
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S0) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S0) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S0 x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        (!c. jp c =
             (ring_1(infinite_adele_ring k),
              RESTRICTION {P' | prime_ideal (ring_of_integers k) P' /\
                                ~(P' = {ring_0 k})}
               (\P'. if P' = P then c
                     else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P'))))) /\
        (!c. ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) c
             ==> art (jp c) IN group_carrier(decomposition_group(k,l) h Q))
        ==> IMAGE (\c. art (jp c))
             {c | ring_unit
                   (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                   c} =
            group_carrier(decomposition_group(k,l) h Q) /\
            (!a. ring_unit
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  a
                 ==> (art (jp a) = group_id(galois_group(k,l) h) <=>
                      ?b. b IN
                          ring_carrier
                           (fraction_ring(adic_completion_ring
                                               (ring_of_integers l) Q)) /\
                          ring_product
                           (fraction_ring(adic_completion_ring
                                               (ring_of_integers l) Q))
                           (group_carrier(decomposition_group(k,l) h Q))
                           (\f. adic_completion_field_hom
                (ring_of_integers l,ring_of_integers l) f Q Q b) =
                          adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h P Q a)) /\
            (!H' a b. H' subgroup_of decomposition_group(k,l) h Q /\
                      ring_unit
                       (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) a /\
                      b IN ring_carrier
                            (fraction_ring(adic_completion_ring
                                                (ring_of_integers l) Q)) /\
                      (!f. f IN H' ==> adic_completion_field_hom
                (ring_of_integers l,ring_of_integers l) f Q Q b = b) /\
                      ring_product
                       (fraction_ring(adic_completion_ring
                                           (ring_of_integers l) Q))
                       (IMAGE (\d. left_coset (decomposition_group(k,l) h Q)
                                  d H')
                         (group_carrier(decomposition_group(k,l) h Q)))
                       (\cs. adic_completion_field_hom
                (ring_of_integers l,ring_of_integers l) (CHOICE cs) Q Q b) =
                      adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h P Q a
                      ==> art (jp a) IN H') /\
            IMAGE (\c. art (jp c))
             {c | ring_unit
                   (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                   c /\
                  finite_adele_valuation (ring_of_integers k) P (SND(jp c)) =
                  &0} =
            group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) /\
            (!ph c. ph IN group_carrier(galois_group(k,l) h) /\
                    (!x. x IN ring_carrier(ring_of_integers l)
                         ==> ring_sub l (ph x)
                              (ring_pow l x (ideal_norm (ring_of_integers k) P))
                             IN Q) /\
                    ring_unit
                     (fraction_ring(adic_completion_ring
                                     (ring_of_integers k) P)) c
                    ==> group_div (galois_group(k,l) h) (art (jp c))
                         (group_zpow (galois_group(k,l) h) ph
                           (finite_adele_valuation (ring_of_integers k) P
                             (SND(jp c)))) IN
                        group_carrier(inertia_group(k,l) h
                                       (ring_of_integers l) Q))` in
  let vl1_vs = fst (strip_forall vl_v1_t1) in
  let vl1_hy, vl1_cn = dest_imp (snd (strip_forall vl_v1_t1)) in
  let vl1_c5_tm = list_mk_forall (vl1_vs, mk_imp (vl1_hy, last (conjuncts
      vl1_cn))) in
  let VL1_C5 = prove (vl1_c5_tm,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN
        THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`S0:(A->bool)->bool`;
        `m0:A->bool`] THEN
    ASM_REWRITE_TAC[]) in
  let vl1_jp_tm = list_mk_forall (vl1_vs, mk_imp (vl1_hy,
    `!c:(num->A->bool)#(num->A->bool)->bool.
       SND((jp:((num->A->bool)#(num->A->bool)->bool)->
               ((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) c)
          (P:A->bool) = c`)) in
  let VL1_JP = prove (vl1_jp_tm,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION;
        IN_ELIM_THM]) in
  let vl1_c4_tm = List.nth (conjuncts vl1_cn) 3 in
  let vl1_c4s_tm =
    let l,r = dest_eq vl1_c4_tm in
    list_mk_forall (vl1_vs, mk_imp (vl1_hy,
      mk_icomb (mk_icomb (`(SUBSET):(C->bool)->(C->bool)->bool`, l), r))) in
  let VL1_C4S = prove (vl1_c4s_tm,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP VL1_C5 th) THEN STRIP_ASSUME_TAC
        th) THEN
    SUBGOAL_THEN
     `group_carrier(decomposition_group(k:A ring,l:B ring) h Q) SUBSET
      group_carrier(galois_group(k,l) h)`
    (ASSUME_TAC o REWRITE_RULE[SUBSET]) THENL
     [REWRITE_TAC[decomposition_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun vth ->
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
        NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `ph:B->B` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`ph:B->B`;
        `c:(num->A->bool)#(num->A->bool)->bool`]) THEN
      REWRITE_TAC[vth; GROUP_ZPOW_0])) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[group_div; GROUP_INV_ID] THEN MATCH_MP_TAC GROUP_MUL_RID THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]) in
  let vl1_c4p_tm =
    let l,r = dest_eq vl1_c4_tm in
    list_mk_forall (vl1_vs, mk_imp (vl1_hy,
      mk_icomb (mk_icomb (`(SUBSET):(C->bool)->(C->bool)->bool`, r), l))) in
  let VL1_C4P = prove (vl1_c4p_tm,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      REWRITE_TAC[finite_adele_valuation; MATCH_MP VL1_JP th]) THEN
    FIRST_ASSUM(fun th -> if is_forall (concl th) &&
        can (find_term (fun t -> is_const t && fst (dest_const t) =
            "RESTRICTION")) (concl th)
        then ASSUME_TAC(GEN_REWRITE_RULE I [GSYM FUN_EQ_THM] th) else NO_TAC)
            THEN
    GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [GSYM o_DEF] THEN
    MATCH_MP_TAC INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS THEN
    MAP_EVERY EXISTS_TAC [`P:A->bool`;
      `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`]
          THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`S0:(A->bool)->bool`; `m0:A->bool`] THEN
    ASM_REWRITE_TAC[]) in
  let vl1_c4f_tm = list_mk_forall (vl1_vs, mk_imp (vl1_hy, vl1_c4_tm)) in
  let VL1_C4 = prove (vl1_c4f_tm,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [ACCEPT_TAC(MATCH_MP (SPEC_ALL VL1_C4S) th);
        ACCEPT_TAC(MATCH_MP (SPEC_ALL VL1_C4P) th)])) in
  let vl1_prodtm w = find_term (fun t -> match strip_comb t with
      (Const("ring_product",_),[_;_;_]) -> true | _ -> false) w in
  let vl1_c3_tm = list_mk_forall (vl1_vs, mk_imp (vl1_hy, List.nth (conjuncts
      vl1_cn) 2)) in
  let vl1_is_jp th = try (match lhs (snd (strip_forall (concl th))) with
      Comb(Var("jp",_),_) -> true | _ -> false) with _ -> false in
  let vl1_is_prod th = try (match strip_comb (lhs (concl th)) with
      (Const("ring_product",_),[_;_;_]) -> true | _ -> false) with _ -> false in
  let vl1_is_sg th = try fst(dest_const(fst(strip_comb(concl th)))) =
      "subgroup_of" with _ -> false in
  let VL1_C3 = prove (vl1_c3_tm,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of] o check
        vl1_is_sg) THEN
    SUBGOAL_THEN
     `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers (l:B
         ring)) Q))
                (b:(num->B->bool)#(num->B->bool)->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `Q:B->bool`]
        DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD_IS_FIELD) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN DISCH_TAC
          THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN
       `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers (l:B
           ring)) Q))
          (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
              (h:A->B) P Q
            (a:(num->A->bool)#(num->A->bool)->bool))` MP_TAC THENL
       [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers (k:A
            ring)) P)` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> if vl1_is_prod th then REWRITE_TAC[GSYM th] else
          NO_TAC) THEN
      W(fun (_,w) -> match strip_comb (vl1_prodtm w) with
          (_,[r;s;f]) -> MP_TAC(ISPECL [r; s; f; `H':(B->B)->bool`]
              RING_PRODUCT_ZERO)
        | _ -> failwith "vl1 prod") THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
          REWRITE_TAC[decomposition_group;
              GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
          MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
              NUMBER_FIELD_TOWER_LAW) THEN
          ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
          REWRITE_TAC[IN_IMAGE] THEN
          EXISTS_TAC `group_id(decomposition_group(k:A ring,l:B ring) h Q)` THEN
          REWRITE_TAC[GROUP_ID] THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC LEFT_COSET_ID THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC
              CHOICE_DEF THEN
          REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
          EXISTS_TAC `group_id(decomposition_group(k:A ring,l:B ring) h Q)` THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_UNIT_0;
            FIELD_IMP_NONTRIVIAL_RING]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> if vl1_is_jp th then
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
        `art:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->B->B`;
        `P:A->bool`; `Q:B->bool`; `H':(B->B)->bool`;
        `a:(num->A->bool)#(num->A->bool)->bool`]
        IDELIC_ARTIN_MAP_LOCAL_COSET_NORM_SUBGROUP) THEN
      REWRITE_TAC[GSYM th] else NO_TAC) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; GSYM CHOICE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [MAP_EVERY EXISTS_TAC [`S0:(A->bool)->bool`; `m0:A->bool`] THEN
           ASM_REWRITE_TAC[] THEN NO_TAC;
           EXISTS_TAC `b:(num->B->bool)#(num->B->bool)->bool` THEN
           ASM_REWRITE_TAC[] THEN NO_TAC]) in
  let VL1_PROD_TRIV = prove
   (`!r (G:A group) (f:A->B) (g:(A->bool)->B).
          (!x. x IN group_carrier G ==> g {x} = f x)
          ==> ring_product r (IMAGE (\d. left_coset G d {group_id G})
              (group_carrier G)) g =
              ring_product r (group_carrier G) f`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `ring_product r (IMAGE (\d:A. {d}) (group_carrier G))
        (g:(A->bool)->B)` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(SET_RULE `(!x:A. x IN s ==> (f:A->C) x = g x) ==> IMAGE f s =
          IMAGE g s`) THEN
      SIMP_TAC[LEFT_COSET_TRIVIAL];
      W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE (lhand
          w))) THEN
      ANTS_TAC THENL [REWRITE_TAC[IN_SING; EXTENSION] THEN MESON_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[o_THM]]) in
  let vl1_c2_cn = List.nth (conjuncts vl1_cn) 1 in
  let vl1_c2b_tm = let av, bod = dest_forall vl1_c2_cn in let u, ie = dest_imp
      bod in
    let l, r = dest_iff ie in
    list_mk_forall (vl1_vs, mk_imp (vl1_hy, mk_forall (av, mk_imp (u, mk_imp (r,
        l))))) in
  let VL1_C2B = prove (vl1_c2b_tm,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP (SPEC_ALL VL1_C3) th) THEN
        STRIP_ASSUME_TAC th) THEN
    FIRST_X_ASSUM(K ALL_TAC o check vl1_is_jp) THEN
    X_GEN_TAC `a:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `b:(num->B->bool)#(num->B->bool)->bool`
        STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_id(decomposition_group(k:A ring,l:B ring) h Q) = I /\
                  group_id(galois_group(k,l) h) = I` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[decomposition_group; SUBGROUP_GENERATED; GALOIS_GROUP];
         ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`{group_id(decomposition_group(k:A ring,l:B
        ring) h Q)}`;
       `a:(num->A->bool)#(num->A->bool)->bool`; `b:(num->B->bool)#
           (num->B->bool)->bool`] o
       check (fun th -> try fst(dest_var(fst(dest_forall(concl th)))) = "H'"
           with _ -> false)) THEN
    REWRITE_TAC[IN_SING; TRIVIAL_SUBGROUP_OF; FORALL_UNWIND_THM2] THEN
    ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_I THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
      FIRST_X_ASSUM(fun th -> if vl1_is_prod th then GEN_REWRITE_TAC RAND_CONV
          [GSYM th]
                              else NO_TAC) THEN
      MATCH_MP_TAC VL1_PROD_TRIV THEN X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPEC `{x:B->B}` CHOICE_DEF) THEN REWRITE_TAC[NOT_INSERT_EMPTY;
          IN_SING]]) in
  let vl1_c1_cn = hd (conjuncts vl1_cn) in
  let vl1_c1s_tm = list_mk_forall (vl1_vs, mk_imp (vl1_hy,
    mk_icomb (mk_icomb (`(SUBSET):(C->bool)->(C->bool)->bool`, lhs vl1_c1_cn),
        rhs vl1_c1_cn))) in
  let VL1_C1S = prove (vl1_c1s_tm,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(K ALL_TAC o check
        vl1_is_jp) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    FIRST [ASM_REWRITE_TAC[] THEN NO_TAC; ASM_SIMP_TAC[]]) in
  let VL1_GFF = prove
   (`!(h:A->B) (k:A ring) (l:B ring) (f:B->B).
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\
          f IN group_carrier(galois_group(k,l) h)
          ==> ?t. t < extension_degree(k,l) h /\
                  f = group_pow (galois_group(k,l) h)
                       (\x. if x IN ring_carrier l
                            then ring_pow l x (CARD(ring_carrier k)) else x) t`,
    (* Library/galois.ml *)
    ACCEPT_TAC GALOIS_GROUP_FINITE_FIELD_FROBENIUS_POW) in
  let VL1_DFROB = prove
   (`!(h:A->B) k l b Q ph d.
       finite_extension(k,l) h /\ galois_extension(k,l) h /\
       subring_generated l (ring_carrier b) = b /\
       (!f. f IN group_carrier(galois_group(k,l) h)
            ==> IMAGE f (ring_carrier b) SUBSET ring_carrier b) /\
       maximal_ideal b Q /\ FINITE(ring_carrier(quotient_ring b Q)) /\
       ph IN group_carrier(decomposition_group(k,l) h Q) /\
       (!x. x IN ring_carrier b
            ==> ring_sub l (ph x)
                 (ring_pow l x (CARD {ring_coset b Q (h a) | a |
                                      a IN ring_carrier k /\ h a IN ring_carrier
                                        b}))
                IN Q) /\
       d IN group_carrier(decomposition_group(k,l) h Q)
       ==> ?t. group_div (galois_group(k,l) h) d (group_pow (galois_group(k,l)
           h) ph t) IN
               group_carrier(inertia_group(k,l) h b Q)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
    SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[finite_extension; field_extension;
         RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `!f. f IN group_carrier(decomposition_group(k,l) (h:A->B) Q)
                      ==> IMAGE f (ring_carrier b) SUBSET ring_carrier b`
                          ASSUME_TAC THENL
     [REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
         ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B ring`; `Q:B->bool`]
      SUBRING_GENERATED_QUOTIENT_RING_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[SYM
        th])) THEN
    ABBREV_TAC
     `kP = subring_generated (quotient_ring b Q)
            (IMAGE (ring_coset b Q o (h:A->B))
                   {a | a IN ring_carrier k /\ h a IN ring_carrier b})` THEN
    SUBGOAL_THEN `field(quotient_ring b (Q:B->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
    SUBGOAL_THEN `field_extension(kP,quotient_ring b (Q:B->bool)) I` ASSUME_TAC
        THENL
     [EXPAND_TAC "kP" THEN
         ASM_SIMP_TAC[FIELD_EXTENSION_SUBRING_GENERATED_FINITE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B ring`; `Q:B->bool`]
      DECOMPOSITION_GROUP_RESIDUE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `r = \(f:B->B) X. if X IN ring_carrier(quotient_ring b Q) then
        IMAGE f X else X` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(r:(B->B)->(B->bool)->(B->bool)) ph =
                  (\X. if X IN ring_carrier(quotient_ring b Q)
                       then ring_pow (quotient_ring b Q) X
                           (CARD(ring_carrier(kP:(B->bool)ring))) else X)`
    ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC
         `X:B->bool` THEN BETA_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `X IN ring_carrier(quotient_ring b (Q:B->bool))` THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B ring`; `Q:B->bool`;
                     `ph:B->B`; `x:B`] DECOMPOSITION_GROUP_IMAGE_RING_COSET)
                         THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`b:B ring`; `quotient_ring b (Q:B->bool)`;
                     `ring_coset b (Q:B->bool)`] RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
      DISCH_THEN(MP_TAC o SPECL [`x:B`; `CARD(ring_carrier(kP:(B->bool)ring))`])
          THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `(ph:B->B) x IN ring_carrier b` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_COSET_EQ; RING_POW] THEN
      UNDISCH_TAC `subring_generated l (ring_carrier b) = (b:B ring)` THEN
      DISCH_THEN(fun th -> ONCE_REWRITE_TAC[SYM th]) THEN
      ASM_SIMP_TAC[RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:(B->bool)->(B->bool)`; `kP:(B->bool)ring`; `quotient_ring
        b (Q:B->bool)`;
                   `(r:(B->B)->(B->bool)->(B->bool)) d`] VL1_GFF) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
         THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` (ASSUME_TAC o CONJUNCT2)) THEN
    EXISTS_TAC `t:num` THEN
    MP_TAC(ISPECL [`I:(B->bool)->(B->bool)`; `kP:(B->bool)ring`; `quotient_ring
        b (Q:B->bool)`]
      GALOIS_GROUP_FROBENIUS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_div (galois_group(k,l) h) d (group_pow
        (galois_group(k,l) h) ph t) =
                  group_div (decomposition_group(k,l) h Q) d
                   (group_pow (decomposition_group(k,l) (h:A->B) Q) ph t)`
                       SUBST1_TAC THENL
     [REWRITE_TAC[decomposition_group; GROUP_DIV_SUBGROUP_GENERATED;
         GROUP_POW_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_POW; GROUP_HOMOMORPHISM_DIV;
        GROUP_HOMOMORPHISM_POW; GROUP_DIV_REFL] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th;
                   MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_POW]) THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN MATCH_MP_TAC GROUP_POW THEN
        ASM_REWRITE_TAC[]) in
  let VL1_VAL1 = prove
   (`!(r:A ring) P
      (jp:((num->A->bool)#(num->A->bool)->bool)->D#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)).
       dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
       (!c. SND (jp c) P = c)
       ==> ?c. ring_unit (fraction_ring(adic_completion_ring r P)) c /\
               finite_adele_valuation r P (SND (jp c)) = &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] FINITE_IDELE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
        IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
        STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P` THEN
    ASM_SIMP_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[finite_adele_valuation])
        THEN
    ASM_REWRITE_TAC[finite_adele_valuation]) in
  let vl1_ty v = let s = string_of_type (type_of v) in
    if String.length s > 0 && s.[0] = ':' then String.sub s 1 (String.length s -
        1) else s in
  let vl1_A = "(art:" ^ vl1_ty (List.nth vl1_vs 3) ^ ")" and vl1_J = "(jp:" ^
      vl1_ty (List.nth vl1_vs 6) ^ ")" in
  let vl1_pt s = let b = Buffer.create 200 and n = String.length s and i = ref 0
      in
    while !i < n do
      (if s.[!i] = '@' && !i + 1 < n then
         (Buffer.add_string b (if s.[!i + 1] = 'a' then vl1_A else vl1_J); i :=
             !i + 2)
       else (Buffer.add_char b s.[!i]; incr i)) done;
    parse_term (Buffer.contents b) in
  let vl1_sg_cn = vl1_pt
      ("IMAGE (\\c. @a (@j c)) {c | ring_unit " ^
          "(fraction_ring(adic_completion_ring " ^
    "(ring_of_integers k) (P:A->bool))) c} subgroup_of galois_group(k,l) " ^
        "(h:A->B)") in
  let vl1_sg_tm = list_mk_forall (vl1_vs, mk_imp (vl1_hy, vl1_sg_cn)) in
  let VL1_SG = prove (vl1_sg_tm,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(fraction_ring(adic_completion_ring (ring_of_integers
        k) (P:A->bool)))` THEN
    REWRITE_TAC[GSYM(CONJUNCT1 UNIT_GROUP); CARRIER_SUBGROUP_OF] THEN
    REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `unit_group(adele_ring (k:A ring))` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOCAL_IDELES_HOMOMORPHISM THEN ASM_REWRITE_TAC[]) in
  let vl1_d4_tm = list_mk_forall (vl1_vs, mk_imp (vl1_hy,
    mk_icomb (mk_icomb (`(SUBSET):(C->bool)->(C->bool)->bool`, rhs vl1_c1_cn),
        lhs vl1_c1_cn))) in
  let vl1_is_sgo th = try fst(dest_const(fst(strip_comb(concl th)))) =
      "subgroup_of" with Failure _ -> false in
  let vl1_is_c4 th = is_eq (concl th) &&
    (try fst(dest_const(fst(strip_comb(rand(rhs(concl th)))))) = "inertia_group"
        with Failure _ -> false) in
  let vl1_S =
      "IMAGE (\\c. @a (@j c)) {c | ring_unit " ^
          "(fraction_ring(adic_completion_ring " ^
    "(ring_of_integers k) (P:A->bool))) c}" in
  let vl1_G = "galois_group(k,l) (h:A->B)" in
  let vl1_c1t = `c1:(num->A->bool)#(num->A->bool)->bool` in
  let VL1_D4 = prove (vl1_d4_tm,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP VL1_C4) THEN
    FIRST_ASSUM(LABEL_TAC "c5" o MATCH_MP VL1_C5) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP VL1_JP) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP VL1_SG) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    FIRST_X_ASSUM(K ALL_TAC o check vl1_is_jp) THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `d:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
        [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ph:B->B` STRIP_ASSUME_TAC)
        THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_of_integers(l:B
        ring)`; `Q:B->bool`;
                   `ph:B->B`; `d:B->B`] VL1_DFROB) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW)
         THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
        IDEAL_NORM_RESIDUE_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
          MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
      DISCH_THEN(X_CHOOSE_TAC `t:num`)] THEN
    MP_TAC(ISPEC (List.nth vl1_vs 6) (ISPECL [`ring_of_integers(k:A ring)`;
        `P:A->bool`] VL1_VAL1)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
      REWRITE_TAC[ring_of_integers; SUBRING_GENERATED] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN vl1_c1t STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN (parse_term ("d IN group_carrier(" ^ vl1_G ^
        ") /\\ ph IN group_carrier(" ^ vl1_G ^ ")"))
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[DECOMPOSITION_GROUP; IN_ELIM_THM]) THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "c5" (MP_TAC o SPECL [`ph:B->B`; vl1_c1t]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_ZPOW_1] THEN DISCH_TAC THEN
    SUBGOAL_THEN (vl1_pt
        ("!x. x IN group_carrier(inertia_group(k,l) (h:A->B) " ^
            "(ring_of_integers l) Q) ==> x IN " ^
                  vl1_S)) (LABEL_TAC "ins") THENL
     [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o
         RAND_CONV) [SYM th]) o
                  check vl1_is_c4) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (vl1_pt ("@a (@j c1) IN " ^ vl1_S)) ASSUME_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC vl1_c1t THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of] o check
        vl1_is_sgo) THEN
    SUBGOAL_THEN (vl1_pt ("@a (@j c1) IN group_carrier(" ^ vl1_G ^ ")"))
        ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (parse_term ("d = group_mul (" ^ vl1_G ^ ") (group_div (" ^
        vl1_G ^ ") d (group_pow (" ^ vl1_G ^
                  ") ph t)) (group_pow (" ^ vl1_G ^ ") ph t)")) SUBST1_TAC THENL
     [REWRITE_TAC[group_div] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID;
          GROUP_INV; GROUP_POW];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [subgroup_of] o
                check vl1_is_sgo) THEN
    CONJ_TAC THENL [USE_THEN "ins" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]
        THEN
    FIRST_ASSUM((fun th -> MP_TAC(ISPECL
      [mk_icomb(mk_icomb(mk_const("subgroup_generated",[]), rand(concl th)),
          lhand(concl th));
                                         `ph:B->B`; `t:num`] GROUP_POW)) o check
                                        vl1_is_sgo) THEN
    ASM_SIMP_TAC[GROUP_POW_SUBGROUP_GENERATED;
        CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN (vl1_pt ("ph = group_mul (" ^ vl1_G ^ ") (group_inv (" ^ vl1_G
        ^ ") (group_div (" ^ vl1_G ^
                  ") (@a (@j c1)) ph)) (@a (@j c1))")) SUBST1_TAC THENL
     [REWRITE_TAC[group_div] THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GSYM
          GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [subgroup_of] o
                check vl1_is_sgo) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [subgroup_of] o
                check vl1_is_sgo) THEN
    USE_THEN "ins" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let vl1_c1_tm = list_mk_forall (vl1_vs, mk_imp (vl1_hy, vl1_c1_cn)) in
  let VL1_C1 = prove (vl1_c1_tm,
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC
        THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP VL1_C1S); FIRST_ASSUM(ACCEPT_TAC o
         MATCH_MP VL1_D4)]) in
  let vl1_d5_tm = let av, bod = dest_forall vl1_c2_cn in let u, ie = dest_imp
      bod in
    let l, r = dest_iff ie in
    list_mk_forall (vl1_vs, mk_imp (vl1_hy, mk_forall (av, mk_imp (u, mk_imp (l,
        r))))) in
  let VL1_D5 = prove (vl1_d5_tm,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC
        th) THEN
    SUBGOAL_THEN `~(Q:B->bool = {ring_0 l})` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
         `Q:B->bool`]
        NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO) THEN
            ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(decomposition_group(k:A ring,l:B ring)
        (h:A->B) (Q:B->bool)))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))` THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; SUBSET; IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW)
          THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    SUBGOAL_THEN `!f. f IN group_carrier(decomposition_group(k:A ring,l:B ring)
        (h:A->B) (Q:B->bool))
                      ==> ring_homomorphism(fraction_ring(adic_completion_ring
                          (ring_of_integers (l:B ring))
                              (Q:B->bool)),fraction_ring(adic_completion_ring
                                  (ring_of_integers (l:B ring)) (Q:B->bool)))
                           (adic_completion_field_hom (ring_of_integers
                               l,ring_of_integers l) f Q Q)`
     (LABEL_TAC "fh") THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
          `f:B->B`] DECOMPOSITION_GROUP_ADIC_COMPLETION_FIELD_HOM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring))
            (P:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers
                (l:B ring)) (Q:B->bool))) (adic_completion_field_hom
                    (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                        (h:A->B) (P:A->bool) (Q:B->bool))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
          CONJUNCT1 o CONJUNCT2 o CONJUNCT2);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      LOCAL_NORM_INDEX_LE_DECOMPOSITION_ABELIAN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `cs:((num->A->bool)#(num->A->bool)->bool)->bool`
        STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) (h:A->B)`;
        `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            (P:A->bool))`; `fraction_ring(adic_completion_ring (ring_of_integers
                (l:B ring)) (Q:B->bool))`;
       `\c:(num->A->bool)#(num->A->bool)->bool. (art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
                  ((jp:((num->A->bool)#
                      (num->A->bool)->bool)->((A->complex)->complex)#
                          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) c)`;
       `adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
           (l:B ring)) (h:A->B) (P:A->bool) (Q:B->bool)`;
       `\b:(num->B->bool)#(num->B->bool)->bool. ring_product
           (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
               (Q:B->bool)))
          (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
              (Q:B->bool)))
          (\f. adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
              f Q Q b)`;
       `cs:((num->A->bool)#(num->A->bool)->bool)->bool`;
       `group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
           (Q:B->bool))`] UNIT_GROUP_HOMOMORPHISM_KERNEL_NORMS_INDEX_LE) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE
           THEN
        EXISTS_TAC `unit_group(adele_ring (k:A ring))` THEN ASM_REWRITE_TAC[]
            THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC LOCAL_IDELES_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
        ACCEPT_TAC(MATCH_MP (SPECL vl1_vs VL1_C1) (ASSUME vl1_hy));
        ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_PRODUCT];
        MAP_EVERY X_GEN_TAC [`x:(num->B->bool)#(num->B->bool)->bool`;
            `y:(num->B->bool)#(num->B->bool)->bool`] THEN STRIP_TAC THEN
        TRANS_TAC EQ_TRANS
         `ring_product (fraction_ring(adic_completion_ring (ring_of_integers
             (l:B ring)) (Q:B->bool))) (group_carrier(decomposition_group(k:A
                 ring,l:B ring) (h:A->B) (Q:B->bool)))
            (\f. ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
                (l:B ring)) (Q:B->bool)))
                  (adic_completion_field_hom (ring_of_integers
                      l,ring_of_integers l) f Q Q (x:(num->B->bool)#
                          (num->B->bool)->bool))
                  (adic_completion_field_hom (ring_of_integers
                      l,ring_of_integers l) f Q Q (y:(num->B->bool)#
                          (num->B->bool)->bool)))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC
             THEN BETA_TAC THEN
          USE_THEN "fh" (MP_TAC o C MATCH_MP (ASSUME
            `(f:B->B) IN group_carrier(decomposition_group(k:A ring,l:B ring)
                (h:A->B) (Q:B->bool))`)) THEN
          DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
          MATCH_MP_TAC RING_PRODUCT_MUL THEN CONJ_TAC THENL
           [ASM_REWRITE_TAC[];
            X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN BETA_TAC THEN CONJ_TAC THEN
            MATCH_MP_TAC(ISPECL [`fraction_ring(adic_completion_ring
                (ring_of_integers (l:B ring)) (Q:B->bool))`;
                    `fraction_ring(adic_completion_ring (ring_of_integers (l:B
                        ring)) (Q:B->bool))`] RING_HOMOMORPHISM_IN_CARRIER) THEN
                            ASM_SIMP_TAC[]]];
        MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN X_GEN_TAC `f:B->B` THEN BETA_TAC
            THEN STRIP_TAC THEN
        USE_THEN "fh" (MP_TAC o C MATCH_MP (ASSUME
          `(f:B->B) IN group_carrier(decomposition_group(k:A ring,l:B ring)
              (h:A->B) (Q:B->bool))`)) THEN
        DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
        MAP_EVERY X_GEN_TAC [`a:(num->A->bool)#(num->A->bool)->bool`;
            `b:(num->B->bool)#(num->B->bool)->bool`] THEN STRIP_TAC THEN
        MP_TAC(MATCH_MP (SPECL vl1_vs VL1_C2B) (ASSUME vl1_hy)) THEN
        DISCH_THEN(MP_TAC o SPEC `a:(num->A->bool)#(num->A->bool)->bool`) THEN
            ASM_REWRITE_TAC[] THEN
        DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `b:(num->B->bool)#
            (num->B->bool)->bool` THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`a:(num->A->bool)#(num->A->bool)->bool`;
            `b:(num->B->bool)#(num->B->bool)->bool`; `c:(num->A->bool)#
                (num->A->bool)->bool`] THEN STRIP_TAC THEN
        MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
            `Q:B->bool`;
                             `a:(num->A->bool)#(num->A->bool)->bool`;
                                 `c:(num->A->bool)#(num->A->bool)->bool`;
                                     `b:(num->B->bool)#(num->B->bool)->bool`]
                                        LOCAL_NORM_DECOMPOSITION_PRODUCT_UNIT)
                                        THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
        ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
            ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> X_GEN_TAC `a:(num->A->bool)#(num->A->bool)->bool`
          THEN REPEAT DISCH_TAC THEN MATCH_MP_TAC th THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)]) in
  let vl1_c2_tm = list_mk_forall (vl1_vs, mk_imp (vl1_hy, vl1_c2_cn)) in
  let VL1_C2 = prove (vl1_c2_tm,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    X_GEN_TAC `a:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN EQ_TAC
        THENL
     [MATCH_MP_TAC(SPEC `a:(num->A->bool)#(num->A->bool)->bool`
        (MATCH_MP (SPECL vl1_vs VL1_D5) (ASSUME vl1_hy))) THEN
            ASM_REWRITE_TAC[];
      MATCH_MP_TAC(SPEC `a:(num->A->bool)#(num->A->bool)->bool`
        (MATCH_MP (SPECL vl1_vs VL1_C2B) (ASSUME vl1_hy))) THEN
            ASM_REWRITE_TAC[]]) in
  prove
   (vl_v1_t1,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ACCEPT_TAC(end_itlist CONJ
     (map (fun th -> MATCH_MP (SPECL vl1_vs th) (ASSUME vl1_hy))
          [VL1_C1; VL1_C2; VL1_C3; VL1_C4; VL1_C5])));;

(* ------------------------------------------------------------------------- *)
(* DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE_ABELIAN: for an abelian  *)
(* extension l/k of number fields and art with the interface of              *)
(* IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN, the image of the local        *)
(* ideles jp c (c a unit of the completion K_P) is the decomposition group   *)
(* at Q and the image of those of valuation 0 is the inertia group at Q.     *)
(* This drops the decomposition-group antecedent of                          *)
(* IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN: art (jp c) is an inertia      *)
(* element times a power of an arithmetic Frobenius at Q                     *)
(* (IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN of FLT/cft_local.ml,              *)
(* NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS), so it lies in the              *)
(* decomposition group.                                                      *)
(* ------------------------------------------------------------------------- *)

let DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE_ABELIAN =
  let ad310_sub = prove
   (`!G (D:A->bool) x y.
        D subgroup_of G /\ x IN group_carrier G /\ y IN D /\
        group_div G x y IN D
        ==> x IN D`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `x:A = group_mul G (group_div G x y) y` SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]]) in
  prove
 ( `!(k:A ring) (l:B ring) (h:A->B)
   (art:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) P Q
   (jp:((num->A->bool)#(num->A->bool)->bool)->
       ((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
         art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
        (!x. x IN group_carrier(unit_group(adele_ring k))
             ==> (art x = group_id(galois_group(k,l) h) <=>
                  x IN group_setmul (unit_group(adele_ring k))
                        (principal_ideles k)
                        (IMAGE (idelic_norm (k,l) h)
                          (group_carrier(unit_group(adele_ring l)))))) /\
        IMAGE art (group_carrier(unit_group(adele_ring k))) =
        group_carrier(galois_group(k,l) h) /\
        (?S0 m0.
           FINITE S0 /\
           (!P. P IN S0
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S0) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S0) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S0 x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        (!c. jp c =
             (ring_1(infinite_adele_ring k),
              RESTRICTION {P' | prime_ideal (ring_of_integers k) P' /\
                                ~(P' = {ring_0 k})}
               (\P'. if P' = P then c
                     else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P')))))
        ==> IMAGE (\c. art (jp c))
             {c | ring_unit
                   (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                   c} =
            group_carrier(decomposition_group(k,l) h Q) /\
            IMAGE (\c. art (jp c))
             {c | ring_unit
                   (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                   c /\
                  finite_adele_valuation (ring_of_integers k) P (SND(jp c)) =
                  &0} =
            group_carrier(inertia_group(k,l) h (ring_of_integers l) Q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPEC_ALL IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(X_CHOOSE_THEN `ph:B->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(ph:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) h)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(ph:B->B) IN group_carrier(decomposition_group(k:A ring,l:B ring) h Q)`
      THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
      `P:A->bool`; `Q:B->bool`; `ph:B->B`;
      `c:(num->A->bool)#(num->A->bool)->bool`]
     IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o
      SPEC `c:(num->A->bool)#(num->A->bool)->bool`) THEN
    DISCH_THEN(LABEL_TAC "gi") THEN
    MATCH_MP_TAC ad310_sub THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN
    USE_THEN "gi" (fun th -> EXISTS_TAC (rand(lhand(concl th)))) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
      UNDISCH_TAC
       `group_homomorphism(unit_group(adele_ring k),
                           galois_group(k:A ring,l:B ring) h)
         (art:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LOCAL_IDELES_UNIT THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN CONJ_TAC THENL
       [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "gi" MP_TAC THEN
      MATCH_MP_TAC(SET_RULE
        `!s t (x:B->B). s SUBSET t ==> x IN s ==> x IN t`) THEN
      REWRITE_TAC[inertia_group; decomposition_group] THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN SET_TAC[]];
    SIMP_TAC[]]);;
