(* ========================================================================= *)
(* Local fields, the class field theory local side: the Brauer group of a    *)
(* finite extension K of Q_p inside an algebraically closed field c, through *)
(* the cohomology of the units of the finite Galois extensions L of K inside *)
(* c. Section 1 is the bridge from this form to the abstract complete-DVR    *)
(* form of FLT/localfield_unitcoh.ml: the integral closure O_K of Z_p in K   *)
(* is a complete DVR with finite residue field and characteristic 0 whose    *)
(* field of fractions is K (PADIC_FINITE_EXTENSION_COMPLETE_DVR), and a      *)
(* finite Galois L/K is an extension of fraction_ring O_K with the same      *)
(* Galois group and the same integral closure                                *)
(* (PADIC_FINITE_GALOIS_COMPLETE_DVR).                                       *)
(* Section 2 has the finite levels of the Brauer group: H^2(Gal(L/K), L^x)   *)
(* has [L:K] elements for cyclic Gal(L/K)                                    *)
(* (PADIC_GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_CYCLIC), and for n prime to p *)
(* and K_n = K(mu_n) inside c, H^2(Gal(K_n/K), K_n^x) is cyclic of order     *)
(* [K_n:K] (PADIC_ROOTS_OF_UNITY_GROUP_COHOMOLOGY_2). Section 3 bounds the   *)
(* units cohomology for solvable groups, in the complete-DVR form:           *)
(* H^2(Gal(l/K), l^x) is finite of order at most [l:K] when Gal(l/K) is      *)
(* solvable (GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_SOLVABLE), from a generic  *)
(* bound for finite solvable groups (GROUP_COHOMOLOGY_2_SOLVABLE_CARD_LE).   *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

needs "FLT/localfield_unitcoh.ml";;
needs "FLT/localfield_cyclo.ml";;

(* ------------------------------------------------------------------------- *)
(* From the integers of a local field to fraction_ring. Three generic facts  *)
(* on integral elements: an element integral over r through g o f is         *)
(* integral over s through g (INTEGRAL_ELEMENT_INTERMEDIATE), integrality    *)
(* over the integral closure of r in k is integrality over r                 *)
(* (INTEGRAL_ELEMENT_OVER_INTEGRAL_CLOSURE), and integrality over r depends  *)
(* only on the values of the map on r (INTEGRAL_ELEMENT_EQ). If a subring r  *)
(* of a field k has k as its field of fractions through I, a field extension *)
(* j of k gives, through the isomorphism fraction_field_map from             *)
(* fraction_ring r onto k, an extension g of fraction_ring r with g o        *)
(* fractionate = j on r, the same image, Galois group and degree, and the    *)
(* same finiteness and Galois property (FIELD_OF_FRACTIONS_BASE_EXTENSION).  *)
(* For K finite over Q_p, the integral closure O_K of Z_p in K is a complete *)
(* DVR with finite residue field and characteristic 0 and field of fractions *)
(* K (PADIC_FINITE_EXTENSION_COMPLETE_DVR, from                              *)
(* PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA and                           *)
(* INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS). So every finite Galois L/K meets    *)
(* the hypotheses of FLT/localfield_unitcoh.ml, with                         *)
(* galois_group(fraction_ring O_K,L) g = galois_group(K,L) j and with the    *)
(* integral closure of O_K in L equal to that of Z_p                         *)
(* (PADIC_FINITE_GALOIS_COMPLETE_DVR).                                       *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_EQ = prove
 (`!(r:A ring) (l:B ring) f g x.
        ring_homomorphism(r,l) f /\ ring_homomorphism(r,l) g /\
        (!a. a IN ring_carrier r ==> f a = g a)
        ==> (integral_element (r,l) f x <=> integral_element (r,l) g x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INTEGRAL_ELEMENT_EXPLICIT] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q ==> (r <=> s)) ==> (p /\ q /\ r <=> p /\ q /\ s)`) THEN
  STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

let PADIC_FINITE_EXTENSION_COMPLETE_DVR = prove
 (`!p (k:B ring) h.
        prime p /\ finite_extension(padic_number_field p,k) h
        ==> DVR(subring_generated k
                 {x | integral_element (padic_integer_ring p,k)
                       (h o padic_integer_inclusion p) x}) /\
            ring_char(subring_generated k
                       {x | integral_element (padic_integer_ring p,k)
                             (h o padic_integer_inclusion p) x}) = 0 /\
            field_of_fractions
             (subring_generated k
               {x | integral_element (padic_integer_ring p,k)
                     (h o padic_integer_inclusion p) x},k) I /\
            ?m. maximal_ideal
                 (subring_generated k
                   {x | integral_element (padic_integer_ring p,k)
                         (h o padic_integer_inclusion p) x}) m /\
                adically_complete
                 (subring_generated k
                   {x | integral_element (padic_integer_ring p,k)
                         (h o padic_integer_inclusion p) x}) m /\
                FINITE(ring_carrier
                 (quotient_ring
                   (subring_generated k
                     {x | integral_element (padic_integer_ring p,k)
                           (h o padic_integer_inclusion p) x}) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,k)
     (h:((num->int->bool)#(num->int->bool)->bool)->B)`
  ASSUME_TAC THENL [ASM_MESON_TAC[finite_extension]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b:num->B` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  MP_TAC(ISPECL
   [`p:num`; `k:B ring`; `h:((num->int->bool)#(num->int->bool)->bool)->B`;
    `extension_degree(padic_number_field p,k)
      (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
    `b:num->B`] PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `M:B->bool`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[RING_CHAR_SUBRING_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ring_char(padic_number_field p) = 0` MP_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
      REWRITE_TAC[GSYM INTEGER_RING_CHAR] THEN CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS `ring_char(padic_integer_ring p)` THEN
      CONJ_TAC THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THENL
       [EXISTS_TAC `padic_integer_map p`;
        EXISTS_TAC `padic_integer_inclusion p`] THEN
      ASM_REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                      RING_MONOMORPHISM_FRACTIONATE];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
    ASM_SMT_TAC[field_extension];
    MP_TAC(ISPECL [`padic_integer_ring p`; `k:B ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`]
      INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS) THEN
    REWRITE_TAC[GSYM padic_number_field; GSYM padic_integer_inclusion] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    EXISTS_TAC `M:B->bool` THEN ASM_REWRITE_TAC[]]);;

let PADIC_FINITE_GALOIS_COMPLETE_DVR = prove
 (`!p (k:B ring) (l:C ring) h j r.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        finite_extension(k,l) j /\ galois_extension(k,l) j /\
        r = subring_generated k
             {x | integral_element (padic_integer_ring p,k)
                   (h o padic_integer_inclusion p) x}
        ==> ?m g.
              DVR r /\ maximal_ideal r m /\ adically_complete r m /\
              FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
              finite_extension(fraction_ring r,l) g /\
              galois_extension(fraction_ring r,l) g /\
              galois_group(fraction_ring r,l) g = galois_group(k,l) j /\
              (!x. x IN ring_carrier r
                   ==> g(ring_fractionate r {a | ring_regular r a} x) = j x) /\
              (!x. integral_element (r,l)
                    (g o ring_fractionate r {a | ring_regular r a}) x <=>
                   integral_element (padic_integer_ring p,l)
                    ((j o h) o padic_integer_inclusion p) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `r:B ring`)) THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`]
    PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:B->bool`
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(k:B ring,l:C ring) j /\
    ring_homomorphism(padic_integer_ring p,k)
     ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[finite_extension; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN
      REWRITE_TAC[padic_integer_inclusion; padic_number_field] THEN
      SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               RING_MONOMORPHISM_FRACTIONATE] THEN
      REWRITE_TAC[GSYM padic_number_field] THEN
      ASM_SMT_TAC[finite_extension; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:B ring`; `k:B ring`; `l:C ring`; `j:B->C`]
    FIELD_OF_FRACTIONS_BASE_EXTENSION) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B#B->bool)->C` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`m:B->bool`; `g:(B#B->bool)->C`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `x:C` THEN
  TRANS_TAC EQ_TRANS `integral_element (r,l) (j:B->C) x` THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_ELEMENT_EQ THEN ASM_SIMP_TAC[o_THM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring(r:B ring)` THEN
      ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    RING_MONOMORPHISM_FRACTIONATE];
      FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `r:B ring`)) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]];
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `k:B ring`; `l:C ring`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->B) o
       padic_integer_inclusion p`;
      `j:B->C`; `x:C`] INTEGRAL_ELEMENT_OVER_INTEGRAL_CLOSURE) THEN
    ASM_REWRITE_TAC[o_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Finite levels of the Brauer group. For L/K finite Galois inside c with    *)
(* cyclic group, H^2(Gal(L/K), L^x) has [L:K] elements                       *)
(* (PADIC_GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_CYCLIC). For n prime to p,    *)
(* K_n = K(mu_n) inside c is unramified over K, with cyclic Galois group     *)
(* generated by a Frobenius (PADIC_ROOTS_OF_UNITY_UNRAMIFIED and             *)
(* PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR of FLT/localfield_cyclo.ml), so  *)
(* its inertia group is trivial (COMPLETE_DVR_UNRAMIFIED_INERTIA) and        *)
(* H^2(Gal(K_n/K), K_n^x) is cyclic of order [K_n:K]                         *)
(* (PADIC_ROOTS_OF_UNITY_GROUP_COHOMOLOGY_2).                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_ROOTS_OF_UNITY_GROUP_COHOMOLOGY_2 = prove
 (`!p (k:B ring) (l:C ring) h j n kn.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        ~(p divides n) /\
        kn = subfield_generated l
              (IMAGE j (ring_carrier k) UNION
               {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})
        ==> cyclic_group
             (FST(group_cohomology (galois_group(k,kn) j)
                   (unit_group kn,\i x. group_zpow (unit_group kn) x i)
                   (\f x. f x) 2)) /\
            group_carrier
             (FST(group_cohomology (galois_group(k,kn) j)
                   (unit_group kn,\i x. group_zpow (unit_group kn) x i)
                   (\f x. f x) 2))
            HAS_SIZE extension_degree(k,kn) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`; `l:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `n:num`] PADIC_ROOTS_OF_UNITY_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:B->bool` (X_CHOOSE_THEN `M2:C->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`; `l:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `M1:B->bool`; `n:num`]
    PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fr:C->C` (X_CHOOSE_THEN `a:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `field_extension(k:B ring,l:C ring) j /\ ring_char k = 0 /\ ~(n = 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension];
      FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP PADIC_NUMBER_FIELD_CHAR) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
      ASM_SMT_TAC[finite_extension; FIELD_EXTENSION_IMP_MONOMORPHISM];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `n:num`]
    ROOTS_OF_UNITY_GALOIS_EXTENSION_CHAR0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `kn:C ring`)) THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,k)
     ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field p` THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field] THEN
    SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
             RING_MONOMORPHISM_FRACTIONATE] THEN
    REWRITE_TAC[GSYM padic_number_field] THEN
    ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `k:B ring`; `kn:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
    `subring_generated k
      {x | integral_element (padic_integer_ring p,k)
            ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
             padic_integer_inclusion p) x}`]
   PADIC_FINITE_GALOIS_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `r = subring_generated k
         {x | integral_element (padic_integer_ring p,k)
               ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                padic_integer_inclusion p) x}` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->bool` (X_CHOOSE_THEN `g:(B#B->bool)->C`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `m:B->bool = M1` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `DVR(r:B ring)` THEN
    REWRITE_TAC[DVR; local_ring; EXISTS_UNIQUE_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:B. t IN ring_carrier r /\ ideal_generated r {t} = M1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(GEN_REWRITE_RULE I [DVR] (ASSUME `DVR(r:B ring)`)) THEN
    REWRITE_TAC[PID; principal_ideal] THEN
    ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element (padic_integer_ring p,kn)
          (((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
           padic_integer_inclusion p) x} =
    {x | integral_element (r,kn)
          ((g:(B#B->bool)->C) o ring_fractionate r {a | ring_regular r a})
          x}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `os = {x | integral_element (r,kn)
               ((g:(B#B->bool)->C) o ring_fractionate r {a | ring_regular r a})
               x}` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `{x | integral_element (padic_integer_ring p,kn)
          (((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
           padic_integer_inclusion p) x} = os`]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,subring_generated kn os) (j:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `r:B ring`)) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_SMT_TAC[finite_extension; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:B` THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `r:B ring`)) THEN
    SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; INTEGRAL_CLOSURE_SUBRING;
             ASSUME `ring_homomorphism(padic_integer_ring p,k)
               ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                padic_integer_inclusion p)`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `os:C->bool`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (subring_generated kn os)
     {(g:(B#B->bool)->C)(ring_fractionate r {a:B | ring_regular r a} t)} =
    M2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(g:(B#B->bool)->C)(ring_fractionate r {a:B | ring_regular r a} t) =
      j t`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
      (fun th -> is_eq(concl th) && rhs(concl th) = `M2:C->bool` &&
                 can (find_term ((=) `M1:B->bool`)) (lhs(concl th)))) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `M1:B->bool` &&
      can (find_term ((=) `t:B`)) (lhs(concl th)))) THEN
    MP_TAC(ISPECL [`r:B ring`; `subring_generated kn os:C ring`; `j:B->C`;
                   `{t:B}`] IDEAL_GENERATED_IMAGE_IDEAL_GENERATED) THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IMAGE_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:B ring`; `kn:C ring`; `g:(B#B->bool)->C`; `M1:B->bool`;
                 `t:B`; `os:C->bool`; `subring_generated kn os:C ring`;
                 `M2:C->bool`] COMPLETE_DVR_UNRAMIFIED_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `kn:C ring`; `g:(B#B->bool)->C`; `M1:B->bool`;
                 `fr:C->C`; `M2:C->bool`]
    GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(galois_group(k:B ring,kn:C ring) j)) =
    extension_degree(k,kn) j`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[GALOIS_EXTENSION_EQ_CARD]; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* H^2 of the units for solvable Galois groups. Let G be a finite solvable   *)
(* group and M a G-module with H^1(H,M) = 0 for every subgroup H.            *)
(* If H^2(H/N,M^N) is finite of order at most |H/N| whenever N is normal of  *)
(* prime index in a subgroup H, then H^2(G,M) is finite of order at most |G| *)
(* (GROUP_COHOMOLOGY_2_SOLVABLE_CARD_LE).                                    *)
(* The proof runs down a composition series with factors of prime order      *)
(* (SOLVABLE_GROUP_PRIME_ORDER_CHAIN). Each step uses inflation-restriction  *)
(* in degree 2 (GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2 of                  *)
(* FLT/contcohomology.ml) and the count CARD_GROUP_EXACTNESS_LE: an exact    *)
(* sequence X -> Y -> Z with X and Z finite has |Y| <= |X| |Z|. Both are in  *)
(* FLT/contcohomology.ml.                                                    *)
(*                                                                           *)
(* For the units of a finite Galois extension l/k: every subgroup H of       *)
(* Gal(l/k) is the Galois group of l over its fixed field, so Hilbert 90     *)
(* holds for H (GALOIS_SUBGROUP_COHOMOLOGY_1_UNIT_GROUP). For N normal in    *)
(* Gal(l/k), H^i(G/N,(l^x)^N) is isomorphic to H^i(Gal(F_N/k),F_N^x), where  *)
(* F_N is the fixed field of N (GALOIS_GROUP_QUOTIENT_COHOMOLOGY_UNIT_GROUP, *)
(* by GROUP_COMPATIBLE_COHOMOLOGY_MAP_ISOMORPHISM of                         *)
(* FLT/contcohomology.ml). In the complete-DVR form of                       *)
(* FLT/localfield_unitcoh.ml, the integral closure of r in a finite          *)
(* extension is again a complete DVR with finite residue field and           *)
(* characteristic 0 (COMPLETE_DVR_FINITE_EXTENSION_INTEGERS). So for N       *)
(* normal in H with H/N cyclic, H^2(H/N,(l^x)^N) has |H/N| elements          *)
(* (GALOIS_SUBQUOTIENT_COHOMOLOGY_2_UNIT_GROUP), by                          *)
(* GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_CYCLIC over the fixed field of H.    *)
(* Hence H^2(Gal(l/K),l^x) is finite of order at most [l:K] when Gal(l/K) is *)
(* solvable (GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_SOLVABLE, with solvability *)
(* a hypothesis).                                                            *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_SUBGROUP_FIXED_FIELD = prove
 (`!(h:A->B) k l H.
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        H subgroup_of galois_group(k,l) h
        ==> subgroup_generated (galois_group(k,l) h) H =
            galois_group(subfield_generated l (fixed_field l H),l) I /\
            finite_extension(subfield_generated l (fixed_field l H),l) I /\
            galois_extension(subfield_generated l (fixed_field l H),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `H:(B->B)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `fixed_field l H:B->bool`]
    FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUPS_EQ] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; GALOIS_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN
  MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN
  ASM_REWRITE_TAC[I_O_ID] THEN CONJ_TAC THEN
  ASM_SMT_TAC[finite_extension]);;

let GALOIS_SUBGROUP_COHOMOLOGY_1_UNIT_GROUP = prove
 (`!(h:A->B) k l H.
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        H subgroup_of galois_group(k,l) h
        ==> trivial_group
             (FST(group_cohomology (subgroup_generated (galois_group(k,l) h) H)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x) 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H:(B->B)->bool`]
    GALOIS_GROUP_SUBGROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP THEN
  ASM_REWRITE_TAC[]);;

let GALOIS_GROUP_QUOTIENT_COHOMOLOGY_UNIT_GROUP = prove
 (`!(h:A->B) k l N i.
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        N normal_subgroup_of galois_group(k,l) h
        ==> FST(group_cohomology (quotient_group (galois_group(k,l) h) N)
                 (subgroup_generated (unit_group l)
                   (group_invariants
                     (subgroup_generated (galois_group(k,l) h) N)
                     (unit_group l,\j x. group_zpow (unit_group l) x j)
                     (\f x. f x)),
                  \j x. group_zpow (unit_group l) x j)
                 (group_quotient_action (\f x. f x)) i)
            isomorphic_group
            FST(group_cohomology
                 (galois_group(k,subfield_generated l (fixed_field l N)) h)
                 (unit_group(subfield_generated l (fixed_field l N)),
                  \j x. group_zpow
                         (unit_group(subfield_generated l (fixed_field l N)))
                         x j)
                 (\f x. f x) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `N:(B->B)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `s = fixed_field (l:B ring) (N:(B->B)->bool)` THEN
  ABBREV_TAC `ff = subfield_generated (l:B ring) s` THEN
  ABBREV_TAC `gg = galois_group(k:A ring,l:B ring) (h:A->B)` THEN
  SUBGOAL_THEN
   `field(l:B ring) /\ field_extension(k:A ring,l) (h:A->B) /\
    ring_carrier ff = (s:B->bool) /\ field(ff:B ring) /\
    finite_extension(k,ff) h /\ galois_extension(k,ff) h /\
    FINITE(group_carrier(gg:(B->B)group))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `field_extension(k:A ring,l:B ring) (h:A->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    EXPAND_TAC "ff" THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[FIELD_SUBFIELD_GENERATED; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`]
        FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`]
        GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "gg" THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`]
    GALOIS_GROUP_RESTRICTION_NORMAL) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  ABBREV_TAC `rs = \f:B->B. \x:B. if x IN s then f x else x` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:B->B. f IN group_carrier gg ==> ((rs:(B->B)->B->B) f = I <=> f IN N)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:B->B) permutes ring_carrier l /\ ring_automorphism l f`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(f:B->B) IN group_carrier gg` THEN EXPAND_TAC "gg" THEN
      SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) &&
                       rhs(concl th) = `N:(B->B)->bool`)) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "rs" THEN REWRITE_TAC[FUN_EQ_THM; I_THM] THEN
    EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN
    POP_ASSUM(MP_TAC o SPEC `x:B`) THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B->B. x IN group_carrier gg /\ y IN group_carrier gg
               ==> ((rs:(B->B)->B->B) x = rs y <=> group_div gg x y IN N)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(rs:(B->B)->B->B) x IN group_carrier(galois_group(k,ff) (h:A->B)) /\
      rs y IN group_carrier(galois_group(k,ff) h) /\
      group_div gg (x:B->B) y IN group_carrier gg /\
      rs(group_div gg x y) =
      group_div (galois_group(k,ff) h) (rs x) (rs y)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_DIV] THEN
      FIRST_ASSUM((fun th ->
                    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th] THEN
                    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I
                      [group_homomorphism] th))) o
        check (fun th -> is_comb(concl th) &&
                         can (find_term ((=) `rs:(B->B)->B->B`)) (concl th) &&
                         fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_homomorphism")) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,ff:B ring) (h:A->B)`;
                   `(rs:(B->B)->B->B) x`; `(rs:(B->B)->B->B) y`]
      GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) = `rs:(B->B)->B->B`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gg:(B->B)group`; `galois_group(k:A ring,ff:B ring) (h:A->B)`;
                 `N:(B->B)->bool`; `rs:(B->B)->B->B`]
    QUOTIENT_GROUP_UNIVERSAL_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`gg:(B->B)group`; `N:(B->B)->bool`; `x:B->B`; `y:B->B`]
      RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `q:((B->B)->bool)->B->B` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `group_isomorphism
     (quotient_group gg N,galois_group(k:A ring,ff:B ring) (h:A->B))
     (q:((B->B)->bool)->B->B)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN CONJ_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `IMAGE (rs:(B->B)->B->B) (group_carrier gg)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `(!x:B->B. x IN s ==> (f:(B->B)->B->B) x = g x)
          ==> IMAGE f s = IMAGE g s`) THEN
        X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `q:((B->B)->bool)->B->B`)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        ASM_SMT_TAC[group_epimorphism]];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN
      X_GEN_TAC `y:B->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`gg:(B->B)group`; `N:(B->B)->bool`; `x:B->B`; `y:B->B`]
        RIGHT_COSET_EQ) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[group_isomorphism; group_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(B->B)->(B->B)->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `group_module integer_ring gg
     (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x:B. f x) /\
    group_module integer_ring (galois_group(k:A ring,ff) (h:A->B))
     (unit_group ff,\j x. group_zpow (unit_group ff) x j) (\f x:B. f x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC
   `iv = group_invariants (subgroup_generated gg N)
          (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x:B. f x)` THEN
  SUBGOAL_THEN `(iv:B->bool) = {x | ring_unit ff x}` ASSUME_TAC THENL
   [EXPAND_TAC "iv" THEN
    REWRITE_TAC[group_invariants; FST; UNIT_GROUP; EXTENSION; IN_ELIM_THM] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             ASSUME `(N:(B->B)->bool) subgroup_of gg`] THEN
    SIMP_TAC[FIELD_UNIT; ASSUME `field(l:B ring)`;
             ASSUME `field(ff:B ring)`] THEN
    X_GEN_TAC `x:B` THEN
    REWRITE_TAC[ASSUME `ring_carrier ff = (s:B->bool)`] THEN
    SUBGOAL_THEN `ring_0 ff:B = ring_0 l` SUBST1_TAC THENL
     [EXPAND_TAC "ff" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      concl th = `fixed_field l (N:(B->B)->bool) = s`)) THEN
    REWRITE_TAC[fixed_field; IN_ELIM_THM] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `(iv:B->bool) subgroup_of unit_group l` ASSUME_TAC THENL
   [EXPAND_TAC "iv" THEN
    MATCH_MP_TAC(ISPECL [`integer_ring`; `unit_group(l:B ring)`;
                          `\j x. group_zpow (unit_group l) (x:B) j`]
      SUBMODULE_IMP_SUBGROUP) THEN
    MP_TAC(ISPECL [`integer_ring`; `subgroup_generated gg (N:(B->B)->bool)`;
                   `(unit_group l,\j x. group_zpow (unit_group l) x j):
                    B group#(int->B->B)`;
                   `\f x. (f:B->B) x`] SUBMODULE_GROUP_INVARIANTS) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `quotient_group gg (N:(B->B)->bool)`;
    `galois_group(k:A ring,ff:B ring) (h:A->B)`;
    `(subgroup_generated (unit_group l) iv,\j x. group_zpow (unit_group l) x j):
     B group#(int->B->B)`;
    `group_quotient_action (\f x. (f:B->B) x)`;
    `(unit_group ff,\j x. group_zpow (unit_group ff) x j):B group#(int->B->B)`;
    `\f x. (f:B->B) x`;
    `p:(B->B)->(B->B)->bool`; `q:((B->B)->bool)->B->B`;
    `\x:B. x`; `\x:B. x`; `i:num`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `gg:(B->B)group`;
                     `(unit_group l,\j x. group_zpow (unit_group l) x j):
                      B group#(int->B->B)`;
                     `\f x. (f:B->B) x`; `N:(B->B)->bool`]
        GROUP_MODULE_QUOTIENT_GROUP) THEN
      ASM_REWRITE_TAC[FST; SND];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated (unit_group l)
                     {x | ring_unit (ff:B ring) x}) = {x | ring_unit ff x} /\
      group_mul(subgroup_generated (unit_group l) {x | ring_unit ff x}) =
      ring_mul l /\
      group_mul(unit_group ff) = ring_mul l /\
      (!x:B j. ring_unit ff x
               ==> group_zpow (unit_group ff) x j =
                   group_zpow (unit_group l) x j)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `iv:B->bool`)) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP];
        EXPAND_TAC "ff" THEN REWRITE_TAC[UNIT_GROUP; SUBFIELD_GENERATED];
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`ff:B ring`; `l:B ring`; `I:B->B`]
          GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
        ANTS_TAC THENL
         [EXPAND_TAC "ff" THEN
          ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
                        RING_MONOMORPHISM_IMP_HOMOMORPHISM];
          ALL_TAC] THEN
        DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
        DISCH_THEN(MP_TAC o SPECL [`x:B`; `j:int`]) THEN
        ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; I_THM] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; FST; SND] THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`t:B->B`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?f:B->B. f IN group_carrier gg /\
               (p:(B->B)->(B->B)->bool) t = right_coset gg N f`
    (X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THENL
     [SUBGOAL_THEN
       `(p:(B->B)->(B->B)->bool) t IN group_carrier(quotient_group gg N)`
      MP_TAC THENL
       [FIRST_ASSUM((fun th -> MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I
           [group_homomorphism] th))) o check (fun th ->
           is_comb(concl th) &&
           can (find_term ((=) `p:(B->B)->(B->B)->bool`)) (concl th) &&
           fst(dest_const(fst(strip_comb(concl th)))) =
           "group_homomorphism")) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(rs:(B->B)->B->B) f = t` ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> SUBST1_TAC(SYM(MATCH_MP th
        (ASSUME `(f:B->B) IN group_carrier gg`)))) o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `q:((B->B)->bool)->B->B`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
                                   fst(dest_const t) = "right_coset"))
              (concl th))) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `(p:(B->B)->(B->B)->bool) t`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`integer_ring`; `gg:(B->B)group`;
                   `(unit_group l,\j x. group_zpow (unit_group l) x j):
                    B group#(int->B->B)`;
                   `\f x. (f:B->B) x`; `N:(B->B)->bool`; `f:B->B`; `x:B`]
      GROUP_QUOTIENT_ACTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `t:B->B`)) THEN
    EXPAND_TAC "rs" THEN
    SUBGOAL_THEN `(x:B) IN s` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `ring_unit (ff:B ring) x` THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
    SMT_TAC[GROUP_ISOMORPHISM_IMP_ISOMORPHIC]]);;

let COMPLETE_DVR_FINITE_EXTENSION_INTEGERS = prove
 (`!r (l:B ring) h m.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h
        ==> DVR(subring_generated l
                 {x | integral_element (r,l)
                       (h o ring_fractionate r {a:A | ring_regular r a}) x}) /\
            ring_char(subring_generated l
                       {x | integral_element (r,l)
                             (h o ring_fractionate r {a | ring_regular r a})
                             x}) = 0 /\
            field_of_fractions
             (subring_generated l
               {x | integral_element (r,l)
                     (h o ring_fractionate r {a | ring_regular r a}) x},l) I /\
            ?m'. maximal_ideal
                  (subring_generated l
                    {x | integral_element (r,l)
                          (h o ring_fractionate r {a | ring_regular r a}) x})
                  m' /\
                 adically_complete
                  (subring_generated l
                    {x | integral_element (r,l)
                          (h o ring_fractionate r {a | ring_regular r a}) x})
                  m' /\
                 FINITE(ring_carrier
                  (quotient_ring
                    (subring_generated l
                      {x | integral_element (r,l)
                            (h o ring_fractionate r {a | ring_regular r a})
                            x}) m'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(fraction_ring(r:A ring),l) (h:(A#A->bool)->B) /\
    ring_char(fraction_ring r) = 0 /\ ring_char l = 0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[finite_extension]; ALL_TAC] THEN
    REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE;
                    RING_MONOMORPHISM_FRACTIONATE];
      DISCH_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `h:(A#A->bool)->B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:num->B` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  SUBGOAL_THEN
   `~(ring_of_num (fraction_ring r)
       (extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)) =
      ring_0(fraction_ring r))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char(fraction_ring(r:A ring)) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0; finite_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ ideal_generated r {t} = m`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(GEN_REWRITE_RULE I [DVR] (ASSUME `DVR(r:A ring)`)) THEN
    REWRITE_TAC[PID; principal_ideal] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`;
    `extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)`;
    `g:num->B`; `m:A->bool`; `t:A`]
   COMPLETE_DVR_INTEGRAL_CLOSURE_RAMIFICATION_INERTIA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:B->bool` (X_CHOOSE_THEN `ed:num`
    (X_CHOOSE_THEN `fd:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`;
    `extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)`;
    `g:num->B`; `m:A->bool`] COMPLETE_DVR_INTEGRAL_CLOSURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[RING_CHAR_SUBRING_GENERATED] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS THEN
    ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    EXISTS_TAC `M:B->bool` THEN ASM_REWRITE_TAC[]]);;

let GALOIS_SUBQUOTIENT_COHOMOLOGY_2_UNIT_GROUP = prove
 (`!(r:A ring) (l:B ring) h m H N.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        H subgroup_of galois_group(fraction_ring r,l) h /\
        N normal_subgroup_of
        subgroup_generated (galois_group(fraction_ring r,l) h) H /\
        cyclic_group
         (quotient_group
           (subgroup_generated (galois_group(fraction_ring r,l) h) H) N)
        ==> group_carrier
             (FST(group_cohomology
               (quotient_group
                 (subgroup_generated (galois_group(fraction_ring r,l) h) H) N)
               (subgroup_generated (unit_group l)
                 (group_invariants
                   (subgroup_generated
                     (subgroup_generated (galois_group(fraction_ring r,l) h) H)
                     N)
                   (unit_group l,\j x. group_zpow (unit_group l) x j)
                   (\f x. f x)),
                \j x. group_zpow (unit_group l) x j)
               (group_quotient_action (\f x. f x)) 2))
            HAS_SIZE
            CARD(group_carrier
                  (quotient_group
                    (subgroup_generated (galois_group(fraction_ring r,l) h) H)
                    N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring(r:A ring)`; `l:B ring`;
                 `H:(B->B)->bool`] GALOIS_GROUP_SUBGROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fh = subfield_generated (l:B ring) (fixed_field l H)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `fn = subfield_generated (l:B ring) (fixed_field l N)` THEN
  MP_TAC(ISPECL [`I:B->B`; `fh:B ring`; `l:B ring`; `N:(B->B)->bool`; `2`]
    GALOIS_GROUP_QUOTIENT_COHOMOLOGY_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG
    (MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th)]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`I:B->B`; `fh:B ring`; `l:B ring`] GALOIS_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `N:(B->B)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `fh:B ring`; `l:B ring`; `fixed_field l N:B->bool`]
    GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
  MP_TAC(ISPECL [`I:B->B`; `fh:B ring`; `l:B ring`; `fixed_field l N:B->bool`]
    FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(group_carrier(quotient_group (galois_group(fh,l) I)
                        (N:(B->B)->bool))) =
    CARD(group_carrier(galois_group(fh:B ring,fn:B ring) I))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    MATCH_MP_TAC ISOMORPHIC_GROUP_CARD_EQ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group(galois_group(fh:B ring,fn:B ring) I)` MP_TAC THENL
   [MP_TAC(MATCH_MP ISOMORPHIC_GROUP_CYCLICITY (ASSUME
     `quotient_group (galois_group(fh,l) I) (N:(B->B)->bool) isomorphic_group
      galois_group(fh:B ring,fn:B ring) I`)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[cyclic_group] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:B->B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring(r:A ring)`; `l:B ring`]
    GALOIS_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `H:(B->B)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring(r:A ring)`; `l:B ring`;
                 `fixed_field l H:B->bool`]
    FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `fh:B ring`; `h:(A#A->bool)->B`; `m:A->bool`]
    COMPLETE_DVR_FINITE_EXTENSION_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `oh = subring_generated fh
          {x | integral_element (r,fh)
                ((h:(A#A->bool)->B) o
                 ring_fractionate r {a:A | ring_regular r a}) x}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `mh:B->bool`
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`oh:B ring`; `fh:B ring`; `fn:B ring`; `I:B->B`]
    FIELD_OF_FRACTIONS_BASE_EXTENSION) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B#B->bool)->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`oh:B ring`; `fn:B ring`; `g:(B#B->bool)->B`; `mh:B->bool`;
                 `sg:B->B`] GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_CYCLIC) THEN
  ASM_SIMP_TAC[]);;

let GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_SOLVABLE = prove
 (`!(r:A ring) (l:B ring) h m.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        solvable_group(galois_group(fraction_ring r,l) h)
        ==> FINITE(group_carrier(FST(group_cohomology
                     (galois_group(fraction_ring r,l) h)
                     (unit_group l,\n x. group_zpow (unit_group l) x n)
                     (\f x. f x) 2))) /\
            CARD(group_carrier(FST(group_cohomology
                     (galois_group(fraction_ring r,l) h)
                     (unit_group l,\n x. group_zpow (unit_group l) x n)
                     (\f x. f x) 2))) <=
            CARD(group_carrier(galois_group(fraction_ring r,l) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_COHOMOLOGY_2_SOLVABLE_CARD_LE THEN
  EXISTS_TAC `integer_ring` THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  REWRITE_TAC[FST; SND] THEN CONJ_TAC THENL
   [X_GEN_TAC `H:(B->B)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_SUBGROUP_COHOMOLOGY_1_UNIT_GROUP THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`H:(B->B)->bool`; `N:(B->B)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `m:A->bool`;
                   `H:(B->B)->bool`; `N:(B->B)->bool`]
      GALOIS_SUBQUOTIENT_COHOMOLOGY_2_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
      ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP; FINITE_SUBGROUP_GENERATED;
                   FINITE_GALOIS_GROUP];
      SIMP_TAC[HAS_SIZE; LE_REFL]]]);;
