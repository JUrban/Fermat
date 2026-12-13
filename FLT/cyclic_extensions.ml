(* ========================================================================= *)
(* Cyclic extensions of number fields of any degree. For every number field  *)
(* k and every n >= 1 there is a cyclic Galois extension l of k of degree n  *)
(* (NUMBER_FIELD_CYCLIC_EXTENSION_EXISTS), at any infinite type at least as  *)
(* large as k, as for the Library's SPLITTING_EXTENSION_EXISTS. No analytic  *)
(* number theory is used.                                                    *)
(*                                                                           *)
(* Section 1. If a prime p divides the value at an integer a of the m-th     *)
(* cyclotomic polynomial over the integers and does not divide m, then p ==  *)
(* 1 (mod m) (CYCLOTOMIC_POLY_INTEGER_PRIME_FACTOR): modulo p, a is a root   *)
(* of Phi_m, so it has order m in the multiplicative group of Z/p            *)
(* (CYCLOTOMIC_POLY_ROOT_EQ), and a^(p-1) = 1                                *)
(* (FINITE_INTEGRAL_DOMAIN_POW_CARD_SUB_1). Hence for all m >= 1 and n there *)
(* is a prime p > n with p == 1 (mod m) (EUCLID_CONG_1, instead of           *)
(* Dirichlet's theorem): Phi_m - 1 and Phi_m + 1 are nonzero polynomials, so *)
(* they have finitely many integer roots (POLY_ROOT_BOUND), and some a = m   *)
(* n! j has Phi_m(a) different from 1 and -1. A prime factor of Phi_m(a)     *)
(* does not divide a, because Phi_m(0) = 1, so it does not divide m and is   *)
(* greater than n; if Phi_m(a) = 0, any prime greater than m + n will do.    *)
(*                                                                           *)
(* Section 2. Take a prime p == 1 (mod n [k:Q]), an element z of order p in  *)
(* an algebraic closure of k (ALGEBRAIC_CLOSURE_EXISTS,                      *)
(* ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) and L = k(z). Then    *)
(* L/k is finite and Galois (CYCLOTOMIC_EXTENSION_ABELIAN) and its Galois    *)
(* group embeds in (Z/p)^x (CYCLOTOMIC_GALOIS_GROUP_MODMUL), so it is cyclic *)
(* (CYCLIC_MODMUL_GROUP). As [Q(z):Q] = p - 1 (CYCLOTOMIC_FIELD_DEGREE), the *)
(* tower law over the prime subfields (PRIME_SUBFIELD_TOWER_LAW) gives that  *)
(* n divides [L:k]. The fixed field of the subgroup with [L:k]/n elements    *)
(* (COUNT_FINITE_CYCLIC_GROUP_SUBGROUPS) is then cyclic of degree n over k   *)
(* (GALOIS_GROUP_FIXED_FIELD, GALOIS_EXTENSION_NORMAL_SUBGROUP,              *)
(* GALOIS_CORRESPONDENCE_DEGREE). The primes of section 1 are also the       *)
(* auxiliary primes of Artin's crossing argument.                            *)
(*                                                                           *)
(* The file loads Library/cyclotomic.ml and ANT/cyclotomic_field.ml.         *)
(* ========================================================================= *)

needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_field.ml";;

(* ------------------------------------------------------------------------- *)
(* Primes congruent to 1 modulo m, from the prime factors of the values of   *)
(* the m-th cyclotomic polynomial (CYCLOTOMIC_POLY_INTEGER_PRIME_FACTOR,     *)
(* EUCLID_CONG_1).                                                           *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_POLY_INTEGER_PRIME_FACTOR = prove
 (`!m a p.
        ~(m = 0) /\ prime p /\ ~(p divides m) /\
        &p divides poly_eval integer_ring (cyclotomic_poly integer_ring m) a
        ==> (p == 1) (mod m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  ABBREV_TAC `x = ring_of_int (integer_mod_ring p) a` THEN
  SUBGOAL_THEN `(x:int) IN ring_carrier(integer_mod_ring p)` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval (integer_mod_ring p) (cyclotomic_poly (integer_mod_ring p) m)
      (x:int) = ring_0 (integer_mod_ring p)`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    REWRITE_TAC[CONJUNCT1(ISPECL [`integer_mod_ring p`; `m:num`]
      CYCLOTOMIC_POLY_RING_OF_INT)] THEN
    MP_TAC(ISPECL [`integer_ring`; `integer_mod_ring p`; `a:int`;
                   `ring_of_int (integer_mod_ring p)`;
                   `cyclotomic_poly integer_ring m`]
      POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; IN_UNIV;
                CYCLOTOMIC_POLY_IN_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INT_REM_EQ_0; INTEGER_MOD_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `x:int`; `m:num`]
    CYCLOTOMIC_POLY_ROOT_EQ) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGER_MOD_RING_OF_NUM;
               INTEGER_MOD_RING; INT_REM_EQ_0; GSYM num_divides] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(x = ring_0(integer_mod_ring p))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `x:int`] RING_POW_RING_ORDER) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `x:int`]
    FINITE_INTEGRAL_DOMAIN_POW_CARD_SUB_1) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FINITE_INTEGER_MOD_RING;
               CARD_INTEGER_MOD_RING; PRIME_IMP_NZ; RING_POW_EQ_1] THEN
  ASM_SIMP_TAC[DIVIDES_SUB_1; PRIME_IMP_NZ]);;

let EUCLID_CONG_1 = prove
 (`!m n. ~(m = 0) ==> ?p. prime p /\ n < p /\ (p == 1) (mod m)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m = 1` THENL
   [ASM_REWRITE_TAC[CONG_MOD_1] THEN MESON_TAC[EUCLID; GT]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `c = cyclotomic_poly integer_ring m` THEN
  SUBGOAL_THEN
   `c IN ring_carrier(poly_ring integer_ring (:1)) /\
    ring_polynomial integer_ring c /\ poly_deg integer_ring c = phi m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CYCLOTOMIC_POLY_IN_CARRIER] THEN
    MP_TAC(ISPECL [`integer_ring`; `m:num`] CYCLOTOMIC_POLY_IN_CARRIER) THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[CYCLOTOMIC_POLY_DEG; INTEGER_RING] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= phi m` ASSUME_TAC THENL
   [MATCH_MP_TAC PHI_LOWERBOUND_1_STRONG THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1(poly_ring integer_ring (:1)) IN
    ring_carrier(poly_ring integer_ring (:1))`
  ASSUME_TAC THENL [REWRITE_TAC[RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {x | x IN ring_carrier integer_ring /\
                poly_eval integer_ring
                 (poly_sub integer_ring (c:(1->num)->int)
                   (poly_1 integer_ring)) x =
                ring_0 integer_ring} /\
    FINITE {x | x IN ring_carrier integer_ring /\
                poly_eval integer_ring
                 (poly_add integer_ring (c:(1->num)->int)
                   (poly_1 integer_ring)) x =
                ring_0 integer_ring}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`;
                     `poly_sub integer_ring (c:(1->num)->int)
                        (poly_1 integer_ring)`]
        POLY_ROOT_BOUND) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_RING] THEN
      SUBGOAL_THEN
       `ring_sub (poly_ring integer_ring (:1)) (c:(1->num)->int)
          (ring_1(poly_ring integer_ring (:1))) IN
        ring_carrier (poly_ring integer_ring (:1)) /\
        ~(ring_sub (poly_ring integer_ring (:1)) c
            (ring_1(poly_ring integer_ring (:1))) =
          ring_0 (poly_ring integer_ring (:1)))`
      MP_TAC THENL
       [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
        DISCH_THEN(MP_TAC o
          AP_TERM `poly_deg integer_ring:((1->num)->int)->num`) THEN
        ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_1] THEN ASM_ARITH_TAC;
        REWRITE_TAC[POLY_RING_CLAUSES]];
      MP_TAC(ISPECL [`integer_ring`;
                     `poly_add integer_ring (c:(1->num)->int)
                        (poly_1 integer_ring)`]
        POLY_ROOT_BOUND) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_RING] THEN
      SUBGOAL_THEN
       `ring_add (poly_ring integer_ring (:1)) (c:(1->num)->int)
          (ring_1(poly_ring integer_ring (:1))) IN
        ring_carrier (poly_ring integer_ring (:1)) /\
        ~(ring_add (poly_ring integer_ring (:1)) c
            (ring_1(poly_ring integer_ring (:1))) =
          ring_0 (poly_ring integer_ring (:1)))`
      MP_TAC THENL
       [ASM_SIMP_TAC[RING_ADD; RING_ADD_EQ_0] THEN
        DISCH_THEN(MP_TAC o
          AP_TERM `poly_deg integer_ring:((1->num)->int)->num`) THEN
        ASM_SIMP_TAC[POLY_RING_CLAUSES; POLY_DEG_1; POLY_DEG_NEG] THEN
        ASM_ARITH_TAC;
        REWRITE_TAC[POLY_RING_CLAUSES]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j. ~(poly_eval integer_ring (c:(1->num)->int) (&(m * FACT n * j)) =
          &1) /\
        ~(poly_eval integer_ring c (&(m * FACT n * j)) = -- &1)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\j:num. &(m * FACT n * j):int`; `(:num)`]
      INFINITE_IMAGE) THEN
    REWRITE_TAC[num_INFINITE; IN_UNIV; INT_OF_NUM_EQ; EQ_MULT_LCANCEL] THEN
    ASM_REWRITE_TAC[MULT_EQ_0; FACT_NZ] THEN
    REWRITE_TAC[INFINITE] THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
    REWRITE_TAC[NOT_EXISTS_THM; DE_MORGAN_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{x | x IN ring_carrier integer_ring /\
           poly_eval integer_ring
            (poly_sub integer_ring (c:(1->num)->int)
              (poly_1 integer_ring)) x =
           ring_0 integer_ring} UNION
      {x | x IN ring_carrier integer_ring /\
           poly_eval integer_ring
            (poly_add integer_ring c (poly_1 integer_ring)) x =
           ring_0 integer_ring}` THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_UNION; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_ADD; POLY_EVAL_1;
                 RING_POLYNOMIAL_1] THEN
    REWRITE_TAC[ring_sub; INTEGER_RING; IN_UNIV] THEN
    X_GEN_TAC `j:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `v = poly_eval integer_ring (c:(1->num)->int) (&(m * FACT n * j))` THEN
  ASM_CASES_TAC `v:int = &0` THENL
   [MP_TAC(SPEC `m + n:num` EUCLID) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN
    REWRITE_TAC[GT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CYCLOTOMIC_POLY_INTEGER_PRIME_FACTOR THEN
    EXISTS_TAC `&(m * FACT n * j):int` THEN ASM_REWRITE_TAC[INT_DIVIDES_0] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?N. abs(v:int) = &N /\ ~(N = 1)` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `num_of_int(abs(v:int))` THEN
    ONCE_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  SUBGOAL_THEN `&p divides (v:int)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(CONJUNCT2 INT_DIVIDES_ABS)] THEN
    ASM_REWRITE_TAC[GSYM num_divides];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&p divides &(m * FACT n * j):int)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `integer_mod_ring p`;
                   `&(m * FACT n * j):int`;
                   `ring_of_int (integer_mod_ring p)`; `c:(1->num)->int`]
      POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
                    IN_UNIV] THEN
    EXPAND_TAC "c" THEN
    REWRITE_TAC[GSYM(CONJUNCT1(ISPECL [`integer_mod_ring p`; `m:num`]
      CYCLOTOMIC_POLY_RING_OF_INT))] THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
    SUBGOAL_THEN `&(m * FACT n * j) rem &p = ring_0(integer_mod_ring p)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_REM_EQ_0; INTEGER_MOD_RING]; ALL_TAC] THEN
    ASM_SIMP_TAC[CYCLOTOMIC_POLY_EVAL_0] THEN
    SUBGOAL_THEN `(v:int) rem &p = ring_0(integer_mod_ring p)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_REM_EQ_0; INTEGER_MOD_RING]; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[] `~(a:int = b) ==> ~(b = a)`) THEN
    MATCH_MP_TAC FIELD_NONTRIVIAL THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(&p divides &(m * FACT n * j):int)` THEN
    REWRITE_TAC[GSYM num_divides] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `p divides f ==> p divides m * f * j:num`) THEN
    ASM_SIMP_TAC[DIVIDES_FACT_PRIME];
    ALL_TAC] THEN
  MATCH_MP_TAC CYCLOTOMIC_POLY_INTEGER_PRIME_FACTOR THEN
  EXISTS_TAC `&(m * FACT n * j):int` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~(&p divides &(m * FACT n * j):int)` THEN
  REWRITE_TAC[GSYM num_divides] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `p divides m ==> p divides m * f * j:num`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Cyclic extensions of number fields of any degree, inside cyclotomic       *)
(* extensions of prime conductor (NUMBER_FIELD_CYCLIC_EXTENSION_EXISTS).     *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_CYCLIC_EXTENSION_EXISTS = prove
 (`!(k:A ring) n.
        number_field k /\ ~(n = 0) /\
        INFINITE(:B) /\ ring_carrier k <=_c (:B)
        ==> ?(l:B ring) h. number_field l /\ ring_homomorphism(k,l) h /\
                           galois_extension(k,l) h /\
                           cyclic_group(galois_group(k,l) h) /\
                           extension_degree(k,l) h = n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  ABBREV_TAC
   `d = extension_degree (subfield_generated k {},k) (I:A->A)` THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] EXTENSION_DEGREE_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_MESON_TAC[number_field];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n * d:num`; `0`] EUCLID_CONG_1) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k:A ring` ALGEBRAIC_CLOSURE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:B ring` (X_CHOOSE_THEN `f:A->B`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `field_extension(k,C) (f:A->B) /\ field(C:B ring) /\
    ring_homomorphism(k,C) f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(C:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A->B`; `k:A ring`; `C:B ring`]
      PRIME_SUBFIELD_TOWER_LAW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    ASM_MESON_TAC[number_field];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`C:B ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `field_extension(k,subfield_generated C
      (z INSERT IMAGE (f:A->B) (ring_carrier k))) f /\
    field(subfield_generated C (z INSERT IMAGE f (ring_carrier k))) /\
    (z:B) IN ring_carrier(subfield_generated C
                           (z INSERT IMAGE f (ring_carrier k))) /\
    ring_order (subfield_generated C (z INSERT IMAGE f (ring_carrier k)))
      z = p /\
    subfield_generated
     (subfield_generated C (z INSERT IMAGE f (ring_carrier k)))
     (z INSERT IMAGE f (ring_carrier k)) =
    subfield_generated C (z INSERT IMAGE f (ring_carrier k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT;
                 SUBFIELD_GENERATED_INC_GEN; IN_INSERT;
                 RING_ORDER_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `L = subfield_generated C (z INSERT IMAGE (f:A->B) (ring_carrier k))` THEN
  MP_TAC(ISPECL [`f:A->B`; `k:A ring`; `L:B ring`; `z:B`; `p:num`]
    CYCLOTOMIC_EXTENSION_ABELIAN) THEN
  ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL; PRIME_IMP_NZ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `number_field(L:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_FINITE_EXTENSION]; ALL_TAC] THEN
  ABBREV_TAC `G = galois_group(k,L) (f:A->B)` THEN
  SUBGOAL_THEN `cyclic_group(G:(B->B)group)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A->B`; `k:A ring`; `L:B ring`; `z:B`; `p:num`]
      CYCLOTOMIC_GALOIS_GROUP_MODMUL) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(B->B)->num` (MP_TAC o CONJUNCT1)) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(G:(B->B)group) isomorphic_group
      subgroup_generated (modmul_group p)
        (group_image (G,modmul_group p) (e:(B->B)->num))`
    ASSUME_TAC THENL
     [REWRITE_TAC[isomorphic_group] THEN EXISTS_TAC `e:(B->B)->num` THEN
      ASM_REWRITE_TAC[GROUP_ISOMORPHISM_ONTO_IMAGE];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY) THEN
    MATCH_MP_TAC SUBGROUP_OF_CYCLIC_GROUP THEN CONJ_TAC THENL
     [REWRITE_TAC[CYCLIC_MODMUL_GROUP] THEN
      ASM_CASES_TAC `p = 2` THEN ASM_REWRITE_TAC[] THEN
      REPEAT DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN
      ASM_REWRITE_TAC[EXP_1] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
      MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN
      ASM_SIMP_TAC[GROUP_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(G:(B->B)group)) /\
    CARD(group_carrier G) = extension_degree(k,L) (f:A->B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    ASM_MESON_TAC[GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  SUBGOAL_THEN `n divides extension_degree(k,L) (f:A->B)` ASSUME_TAC THENL
   [ABBREV_TAC `K = subfield_generated L {z:B}` THEN
    SUBGOAL_THEN
     `number_field(K:B ring) /\ field K /\ (z:B) IN ring_carrier K /\
      ring_order K z = p /\ subfield_generated K {z} = K /\
      ring_homomorphism(K,L) (I:B->B)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN
      ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED;
                   SUBFIELD_GENERATED_IDEMPOT; SUBFIELD_GENERATED_INC_GEN;
                   IN_SING; NOT_IN_EMPTY; RING_ORDER_SUBFIELD_GENERATED;
                   RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:B ring`; `z:B`; `p:num`] CYCLOTOMIC_FIELD_DEGREE) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; PHI_PRIME] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `K:B ring`; `L:B ring`]
      PRIME_SUBFIELD_TOWER_LAW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o last o CONJUNCTS)] THEN
    MP_TAC(ISPECL [`f:A->B`; `k:A ring`; `L:B ring`]
      PRIME_SUBFIELD_TOWER_LAW) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN(MP_TAC o last o CONJUNCTS)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP CONG_1_DIVIDES) THEN
    UNDISCH_TAC `~(d = 0)` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?q. CARD(group_carrier(G:(B->B)group)) = n * q /\ ~(q = 0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `n divides extension_degree(k,L) (f:A->B)` THEN
    REWRITE_TAC[divides] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `extension_degree(k,L) (f:A->B) = n * q` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `?N. N subgroup_of (G:(B->B)group) /\ CARD N = q`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `q divides CARD(group_carrier(G:(B->B)group))` MP_TAC THENL
     [UNDISCH_TAC `CARD(group_carrier(G:(B->B)group)) = n * q` THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(ISPECL [`G:(B->B)group`; `q:num`]
        COUNT_FINITE_CYCLIC_GROUP_SUBGROUPS) THEN
      REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (MESON[CARD_CLAUSES; ARITH_RULE `~(1 = 0)`]
      `CARD(s:((B->B)->bool)->bool) = 1 ==> ~(s = {})`)) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:(B->B)->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->B`; `k:A ring`; `L:B ring`; `N:(B->B)->bool`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `l = subfield_generated L (fixed_field L (N:(B->B)->bool))` THEN
  MP_TAC(ISPECL [`f:A->B`; `k:A ring`; `L:B ring`;
                 `fixed_field L (N:(B->B)->bool)`]
    GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `k:A ring`; `L:B ring`;
                 `fixed_field L (N:(B->B)->bool)`]
    GALOIS_CORRESPONDENCE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `f:A->B`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "l" THEN MATCH_MP_TAC NUMBER_FIELD_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:A->B`; `k:A ring`; `L:B ring`;
                   `fixed_field L (N:(B->B)->bool)`]
      FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN
    MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY o
      check (fun th -> can (term_match []
        `(a:((B->B)->bool)group) isomorphic_group (b:(B->B)group)`)
        (concl th))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CYCLIC_GROUP_QUOTIENT_GROUP THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `extension_degree(k,l) (f:A->B) * q = n * q` MP_TAC THENL
     [ASM_SMT_TAC[]; ASM_SIMP_TAC[EQ_MULT_RCANCEL]]]);;
