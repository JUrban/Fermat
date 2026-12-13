(* ========================================================================= *)
(* The idele class character of an abelian Artin character, with its         *)
(* conductor at the tame primes.                                             *)
(*                                                                           *)
(* Let l / k be an extension of number fields, Galois through h with abelian *)
(* Galois group, and psi a homomorphism from galois_group(k,l) h to C^x.     *)
(* Then om = psi o art, for the Artin map art of the ideles of k onto the    *)
(* Galois group, is a Hecke character of k of finite order with              *)
(*                                                                           *)
(*   om trivial on the ideles  <=>  psi trivial on the Galois group,         *)
(*   hecke_unramified_at k om P <=> artin_unramified_at (k,l) h psi P,       *)
(*   artin_unramified_at (k,l) h psi P                                       *)
(*   ==> om(uniformizer_idele k P) = artin_local_value (k,l) h psi P,        *)
(*   local_character_conductor (ring_of_integers k) P                        *)
(*     (hecke_local_character k om P) <= 1                                   *)
(*                                                                           *)
(* at every nonzero prime P of O_k, the last line when the order of the      *)
(* inertia group at the chosen prime of O_l over P is prime to the residue   *)
(* characteristic p of P (ARTIN_HECKE_CHARACTER; ARTIN_HECKE_CHARACTERS is   *)
(* the form with one map art for all psi). The Artin map sends a uniformizer *)
(* to the Frobenius element itself (x |-> x^q modulo the prime above), so    *)
(* the character of psi has the local values of psi, and the character of    *)
(* cnj o psi is the inverse 1 / om of the character of psi                   *)
(* (ARTIN_HECKE_CHARACTER_CNJ; ARTIN_HECKE_CHARACTER_PAIR states both        *)
(* characters at once, with equal conductor exponents, and om = 1 on the     *)
(* ideles with finite part 1 that are positive at the real embeddings).      *)
(*                                                                           *)
(* Everything but the conductor bound is HCA_ARTIN_MAP_CHARACTERS of         *)
(* FLT/heckecharartin.ml. The bound: let e be the order of the inertia       *)
(* group I at P, prime to p. The character psi^e is trivial on I, so psi^e o *)
(* art is unramified at P: the local character om_P of om satisfies          *)
(* om_P(t)^e = 1 on the units of K_P                                         *)
(* (ARTIN_UNRAMIFIED_AT_POW_INERTIA_ORDER). On the other hand om admits a    *)
(* modulus m, so om_P is 1 on U_P^(N), N the exponent of P in m              *)
(* (HECKE_ADMITS_MODULUS_CONDUCTOR, FLT/heckechar.ml), and the p-th power    *)
(* maps U_P^(j) into U_P^(j+1) for j >= 1 (HIGHER_UNITS_AT_PRIME_POW, from   *)
(* PRINCIPAL_UNITS_PRIME_POW_GEN of ANT/dvr_unit_levels.ml): om_P(t)^(p^N)   *)
(* = 1 on U_P^(1) (HECKE_LOCAL_CHARACTER_HIGHER_UNITS_PRIME_POW). As e and   *)
(* p^N are coprime, om_P is 1 on U_P^(1)                                     *)
(* (HECKE_LOCAL_CHARACTER_TAME_CONDUCTOR). For every Hecke character the     *)
(* conductor exponent at P is 0 exactly when the character is unramified at  *)
(* P (HECKE_LOCAL_CHARACTER_CONDUCTOR_EQ_0); so the exponent of om at P is 0 *)
(* where psi is unramified, and 1 where psi is ramified with inertia order   *)
(* prime to p.                                                               *)
(*                                                                           *)
(* General lemmas: COMPLEX_POW_COPRIME_EQ_1, GROUP_HOMOMORPHISM_COMPLEX_POW, *)
(* COMPLEX_CHARACTER_POW_SUBGROUP_ORDER,                                     *)
(* HECKE_LOCAL_CHARACTER_CONDUCTOR_EQ_0, HECKE_LOCAL_CHARACTER_INV,          *)
(* HECKE_UNRAMIFIED_AT_INV, LOCAL_CHARACTER_CONDUCTOR_HECKE_INV,             *)
(* FINITE_ORDER_HECKE_CHARACTER_INV, UNITARY_HECKE_CHARACTER_INV_CNJ,        *)
(* HIGHER_UNITS_AT_PRIME_POW, _EXP,                                          *)
(* HECKE_LOCAL_CHARACTER_HIGHER_UNITS_PRIME_POW and                          *)
(* HECKE_LOCAL_CHARACTER_TAME_CONDUCTOR. ARTIN_UNRAMIFIED_AT_CNJ and         *)
(* ARTIN_LOCAL_VALUE_CNJ have the names, statements and proofs that they     *)
(* have in FLT/artinltwist.ml, which this file does not load.                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

let artinidele_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "ANT/dvr_unit_levels.ml";;
type_invention_error := true;;

let artinidele_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The p-th power on the higher unit groups of the completion at P, for a    *)
(* prime number p in P: U^(j) goes into U^(j+1) for j >= 1, so the p^n-th    *)
(* power maps U^(1) into U^(n+1).                                            *)
(* ------------------------------------------------------------------------- *)

let HIGHER_UNITS_AT_PRIME_POW = prove
 (`!(r:A ring) (P:A->bool) (p:num) (j:num)
    (c:(num->A->bool)#(num->A->bool)->bool).
        ring_ideal r P /\ prime p /\ ring_of_num r p IN P /\ 1 <= j /\
        c IN higher_units_at r P j
        ==> ring_pow (fraction_ring(adic_completion_ring r P)) c p IN
            higher_units_at r P (j + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[higher_units_at; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:num->A->bool` STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `ring_pow (adic_completion_ring r P) (u:num->A->bool) p` THEN
  SUBGOAL_THEN `(u:num->A->bool) IN ring_carrier(adic_completion_ring r P)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `u IN principal_units (adic_completion_ring r P)
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) (P:A->bool))) j` THEN
    REWRITE_TAC[principal_units; IN_ELIM_THM] THEN MESON_TAC[ring_unit];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[fraction_ring] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
    REWRITE_TAC[RING_MULTSYS_REGULAR];
    ALL_TAC] THEN
  MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_POW_GEN THEN
  MAP_EVERY EXISTS_TAC [`1`; `j:num`] THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_1; LE_REFL] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN REWRITE_TAC[RING_OF_NUM] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    TRANS_TAC LE_TRANS `2 * j` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `1 <= j` THEN ARITH_TAC;
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_SIMP_TAC[PRIME_GE_2]]]);;

let HIGHER_UNITS_AT_PRIME_POW_EXP = prove
 (`!(r:A ring) (P:A->bool) (p:num) (n:num)
    (c:(num->A->bool)#(num->A->bool)->bool).
        ring_ideal r P /\ prime p /\ ring_of_num r p IN P /\
        c IN higher_units_at r P 1
        ==> ring_pow (fraction_ring(adic_completion_ring r P)) c (p EXP n) IN
            higher_units_at r P (n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(fraction_ring(adic_completion_ring r P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `1`] HIGHER_UNITS_AT_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `c:(num->A->bool)#(num->A->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[EXP; ADD_CLAUSES; RING_POW_1]; ALL_TAC] THEN
  REWRITE_TAC[EXP; ARITH_RULE `SUC n + 1 = (n + 1) + 1`] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
  MATCH_MP_TAC HIGHER_UNITS_AT_PRIME_POW THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= n + 1`]);;

(* ------------------------------------------------------------------------- *)
(* Complex roots of unity: a number whose m-th and n-th powers are 1, m and  *)
(* n coprime, is 1; powers of a character; a character of a finite group is  *)
(* killed, on a subgroup, by the order of the subgroup.                      *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POW_COPRIME_EQ_1 = prove
 (`!z m n. z pow m = Cx(&1) /\ z pow n = Cx(&1) /\ coprime(m,n)
           ==> z = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `z IN group_carrier(unit_group complex_ring)` ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC `coprime(m:num,n)` THEN
    UNDISCH_TAC `z pow n = Cx(&1)` THEN UNDISCH_TAC `z pow m = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO] THEN
    ASM_CASES_TAC `m = 0` THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_CASES_TAC `n = 0` THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; COPRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group complex_ring`; `z:complex`]
    GROUP_ELEMENT_ORDER_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP_COMPLEX_RING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`unit_group complex_ring`; `z:complex`] GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[UNIT_GROUP_POW; COMPLEX_RING_POW; UNIT_GROUP_COMPLEX_RING] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `m:num` th) THEN MP_TAC(SPEC `n:num` th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[GSYM COPRIME_REFL] THEN MATCH_MP_TAC COPRIME_DIVISORS THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `n:num`] THEN ASM_REWRITE_TAC[]);;

let GROUP_HOMOMORPHISM_COMPLEX_POW = prove
 (`!(G:A group) (psi:A->complex) e.
        group_homomorphism(G,unit_group complex_ring) psi
        ==> group_homomorphism(G,unit_group complex_ring)
              (\x. psi x pow e)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_POW_EQ_0; COMPLEX_POW_ONE; COMPLEX_POW_MUL;
               COMPLEX_POW_INV]);;

let COMPLEX_CHARACTER_POW_SUBGROUP_ORDER = prove
 (`!(G:A group) (u:A->bool) (psi:A->complex) s.
        FINITE(group_carrier G) /\
        group_homomorphism(G,unit_group complex_ring) psi /\
        s IN group_carrier(subgroup_generated G u)
        ==> psi s pow CARD(group_carrier(subgroup_generated G u)) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(s:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`s:A`; `CARD(group_carrier(subgroup_generated G (u:A->bool)))`] o
   MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[UNIT_GROUP_POW; COMPLEX_RING_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`subgroup_generated G (u:A->bool)`; `s:A`]
    GROUP_POW_GROUP_ORDER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(G:A group)` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
    REWRITE_TAC[UNIT_GROUP_COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Local characters of Hecke characters on the higher units. On U_P^(1) the  *)
(* local character of a Hecke character has p-power order (p the prime       *)
(* number in P): its p^N-th power is 1 there, N the exponent of P in a       *)
(* modulus. So a local character whose e-th power is 1 on U_P^(1), e prime   *)
(* to p, is 1 on U_P^(1): its conductor exponent is at most 1. The conductor *)
(* exponent is 0 exactly when the character is unramified at P.              *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_CHARACTER_HIGHER_UNITS_PRIME_POW = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (m:A->bool) P p t.
        number_field k /\ hecke_character k chi /\
        ring_ideal (ring_of_integers k) m /\ ~(m = {ring_0 k}) /\
        hecke_admits_modulus k chi m /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime p /\ ring_of_num (ring_of_integers k) p IN P /\
        t IN higher_units_at (ring_of_integers k) P 1
        ==> hecke_local_character k chi P t pow
              (p EXP (ideal_valuation (ring_of_integers k) P m)) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `N = ideal_valuation (ring_of_integers k) P (m:A->bool)` THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `P:A->bool`] HECKE_LOCAL_CHARACTER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`t:(num->A->bool)#(num->A->bool)->bool`; `p EXP N`] o
   MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  REWRITE_TAC[UNIT_GROUP_POW; COMPLEX_RING_POW] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `1`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `m:A->bool`; `P:A->bool`] HECKE_ADMITS_MODULUS_CONDUCTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `N:num`; `N + 1`]
    HIGHER_UNITS_AT_ANTIMONO) THEN
  REWRITE_TAC[ARITH_RULE `N <= N + 1`; SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC HIGHER_UNITS_AT_PRIME_POW_EXP THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]);;

let HECKE_LOCAL_CHARACTER_TAME_CONDUCTOR = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    P p e.
        number_field k /\ hecke_character k chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime p /\ ring_of_num (ring_of_integers k) p IN P /\
        coprime(e,p) /\
        (!t. t IN higher_units_at (ring_of_integers k) P 1
             ==> hecke_local_character k chi P t pow e = Cx(&1))
        ==> local_character_conductor (ring_of_integers k) P
              (hecke_local_character k chi P) <= 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
   HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `hecke_character (k:A ring)
       (chi:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)` THEN
    ASM_SIMP_TAC[hecke_character];
    DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC)] THEN
  REWRITE_TAC[local_character_conductor] THEN
  MATCH_MP_TAC MINIMAL_UBOUND THEN REWRITE_TAC[] THEN
  X_GEN_TAC `t:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC COMPLEX_POW_COPRIME_EQ_1 THEN
  MAP_EVERY EXISTS_TAC
   [`e:num`; `p EXP (ideal_valuation (ring_of_integers k) P (m:A->bool))`] THEN
  ASM_SIMP_TAC[COPRIME_REXP] THEN
  MATCH_MP_TAC HECKE_LOCAL_CHARACTER_HIGHER_UNITS_PRIME_POW THEN
  ASM_REWRITE_TAC[]);;

let HECKE_LOCAL_CHARACTER_CONDUCTOR_EQ_0 = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    P.
        number_field k /\ hecke_character k chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> (local_character_conductor (ring_of_integers k) P
               (hecke_local_character k chi P) = 0 <=>
             hecke_unramified_at k chi P)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  REWRITE_TAC[LOCAL_CHARACTER_CONDUCTOR_EQ_ZERO_OF_HECKE_UNRAMIFIED] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
   HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `hecke_character (k:A ring)
       (chi:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)` THEN
    ASM_SIMP_TAC[hecke_character];
    DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `m:A->bool`; `P:A->bool`] HECKE_ADMITS_MODULUS_CONDUCTOR) THEN
  ASM_REWRITE_TAC[hecke_unramified_at] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of a Hecke character: its local characters are the inverses,  *)
(* it is unramified at the same primes, has the same conductor exponents,    *)
(* and has finite order if the character has. On the unit ideles the inverse *)
(* of a unitary character is its complex conjugate.                          *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_CHARACTER_INV = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    P t.
        hecke_local_character k (\x. inv(chi x)) P t =
        inv(hecke_local_character k chi P t)`,
  REWRITE_TAC[hecke_local_character]);;

let HECKE_UNRAMIFIED_AT_INV = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    P.
        hecke_unramified_at k (\x. inv(chi x)) P <=>
        hecke_unramified_at k chi P`,
  REWRITE_TAC[hecke_unramified_at; HECKE_LOCAL_CHARACTER_INV;
              COMPLEX_INV_EQ_1]);;

let LOCAL_CHARACTER_CONDUCTOR_HECKE_INV = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    P.
        local_character_conductor (ring_of_integers k) P
          (hecke_local_character k (\x. inv(chi x)) P) =
        local_character_conductor (ring_of_integers k) P
          (hecke_local_character k chi P)`,
  REWRITE_TAC[local_character_conductor; HECKE_LOCAL_CHARACTER_INV;
              COMPLEX_INV_EQ_1]);;

let FINITE_ORDER_HECKE_CHARACTER_INV = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        number_field k /\ finite_order_hecke_character k chi
        ==> finite_order_hecke_character k (\x. inv(chi x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_order_hecke_character] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[HECKE_CHARACTER_INV] THEN EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[COMPLEX_POW_INV; COMPLEX_INV_1]);;

let UNITARY_HECKE_CHARACTER_INV_CNJ = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    x.
        unitary_hecke_character k chi /\ ring_unit (adele_ring k) x
        ==> inv(chi x) = cnj(chi x)`,
  REWRITE_TAC[unitary_hecke_character; UNIT_GROUP; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[COMPLEX_INV_CNJ] THEN
  ASM_SIMP_TAC[COMPLEX_POW_ONE; COMPLEX_DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* Characters of the Galois group at a prime: the conjugate character (the   *)
(* two lemmas are those of FLT/artinltwist.ml, word for word), and the       *)
(* power of a character by the order of the inertia group, which is          *)
(* unramified.                                                               *)
(* ------------------------------------------------------------------------- *)

let ARTIN_UNRAMIFIED_AT_CNJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
      artin_unramified_at (k,l) h (cnj o psi) P <=>
      artin_unramified_at (k,l) h psi P`,
  REWRITE_TAC[artin_unramified_at; o_THM] THEN
  MESON_TAC[CNJ_CNJ; CNJ_CX]);;

let ARTIN_LOCAL_VALUE_CNJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
      artin_local_value (k,l) h (cnj o psi) P =
      cnj(artin_local_value (k,l) h psi P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[artin_local_value; ARTIN_UNRAMIFIED_AT_CNJ]
    THEN
  COND_CASES_TAC THEN REWRITE_TAC[o_THM; CNJ_CX]);;

let ARTIN_UNRAMIFIED_AT_POW_INERTIA_ORDER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi
        ==> artin_unramified_at (k,l) h
             (\x. psi x pow
                  CARD(group_carrier(inertia_group(k,l) h
                         (ring_of_integers l)
                         (@Q. prime_ideal (ring_of_integers l) Q /\
                              IMAGE h P SUBSET Q))))
             P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[artin_unramified_at] THEN
  REWRITE_TAC[inertia_group] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COMPLEX_CHARACTER_POW_SUBGROUP_ORDER THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
  MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
   `!k:A ring l:B ring h.
      field k /\ number_field l /\ ring_homomorphism(k,l) h
      ==> finite_extension(k,l) h`) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Artin map art of an abelian extension with the characters psi o art:  *)
(* HCA_ARTIN_MAP_CHARACTERS with the conductor exponent at the tame primes.  *)
(* ------------------------------------------------------------------------- *)

let ARTIN_HECKE_CHARACTERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> ?art.
        group_epimorphism
          (unit_group(adele_ring k),galois_group(k,l) h) art /\
        (!x. ring_unit (adele_ring k) x /\
             SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
             (!f. f IN real_embeddings k ==> &0 < Re(FST x f))
             ==> art x = group_id(galois_group(k,l) h)) /\
        !psi.
          group_homomorphism
            (galois_group(k,l) h,unit_group complex_ring) psi
          ==>
              finite_order_hecke_character k (psi o art) /\
              ((!x. ring_unit (adele_ring k) x ==> (psi o art) x = Cx(&1)) <=>
               (!s. s IN group_carrier(galois_group(k,l) h)
                    ==> psi s = Cx(&1))) /\
              (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                   ==> (hecke_unramified_at k (psi o art) P <=>
                        artin_unramified_at (k,l) h psi P) /\
                       (artin_unramified_at (k,l) h psi P
                        ==> (psi o art)(uniformizer_idele k P) =
                            artin_local_value (k,l) h psi P) /\
                       (!p. prime p /\
                            ring_of_num (ring_of_integers k) p IN P /\
                            coprime
                             (CARD(group_carrier(inertia_group(k,l) h
                                (ring_of_integers l)
                                (@Q. prime_ideal (ring_of_integers l) Q /\
                                     IMAGE h P SUBSET Q))),p)
                            ==> local_character_conductor
                                 (ring_of_integers k) P
                                 (hecke_local_character k (psi o art) P)
                                <= 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    HCA_ARTIN_MAP_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `art:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`
   (X_CHOOSE_THEN `s0:(A->bool)->bool`
     (X_CHOOSE_THEN `m0:A->bool`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  EXISTS_TAC
   `art:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `psi:(B->B)->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `psi:(B->B)->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM; o_THM];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "hecke_unramified_at")) (concl th))) THEN
  ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ABBREV_TAC
   `e = CARD(group_carrier(inertia_group(k:A ring,l:B ring) (h:A->B)
               (ring_of_integers l)
               (@Q. prime_ideal (ring_of_integers l) Q /\
                    IMAGE h (P:A->bool) SUBSET Q)))` THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(psi:(B->B)->complex) o
     (art:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)`;
    `P:A->bool`; `p:num`; `e:num`]
   HECKE_LOCAL_CHARACTER_TAME_CONDUCTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [finite_order_hecke_character]);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\x:B->B. (psi:(B->B)->complex) x pow e`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPLEX_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `artin_unramified_at (k:A ring,l:B ring) (h:A->B)
      (\x. (psi:(B->B)->complex) x pow e) (P:A->bool)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [EXPAND_TAC "e" THEN
    MATCH_MP_TAC ARTIN_UNRAMIFIED_AT_POW_INERTIA_ORDER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[hecke_unramified_at; hecke_local_character; o_THM] THEN
  DISCH_TAC THEN
  X_GEN_TAC `t:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`; `1`]
    HIGHER_UNITS_AT_ANTIMONO) THEN
  REWRITE_TAC[LE_0; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If om is the character of psi, in the sense of the clauses above, then    *)
(* its inverse is the character of cnj o psi: the values of om on the unit   *)
(* ideles have absolute value 1, so 1 / om = cnj o om there                  *)
(* (UNITARY_HECKE_CHARACTER_INV_CNJ).                                        *)
(* ------------------------------------------------------------------------- *)

let ARTIN_HECKE_CHARACTER_CNJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex)
    (om:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        number_field k /\
        finite_order_hecke_character k om /\
        ((!x. ring_unit (adele_ring k) x ==> om x = Cx(&1)) <=>
         (!s. s IN group_carrier(galois_group(k,l) h)
              ==> psi s = Cx(&1))) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> (hecke_unramified_at k om P <=>
                  artin_unramified_at (k,l) h psi P) /\
                 (artin_unramified_at (k,l) h psi P
                  ==> om(uniformizer_idele k P) =
                      artin_local_value (k,l) h psi P) /\
                 (!p. prime p /\
                      ring_of_num (ring_of_integers k) p IN P /\
                      coprime
                       (CARD(group_carrier(inertia_group(k,l) h
                          (ring_of_integers l)
                          (@Q. prime_ideal (ring_of_integers l) Q /\
                               IMAGE h P SUBSET Q))),p)
                      ==> local_character_conductor
                           (ring_of_integers k) P
                           (hecke_local_character k om P)
                          <= 1))
        ==>
            finite_order_hecke_character k (\x. inv(om x)) /\
            ((!x. ring_unit (adele_ring k) x ==> inv(om x) = Cx(&1)) <=>
             (!s. s IN group_carrier(galois_group(k,l) h)
                  ==> (cnj o psi) s = Cx(&1))) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> (hecke_unramified_at k (\x. inv(om x)) P <=>
                      artin_unramified_at (k,l) h (cnj o psi) P) /\
                     (artin_unramified_at (k,l) h (cnj o psi) P
                      ==> inv(om(uniformizer_idele k P)) =
                          artin_local_value (k,l) h (cnj o psi) P) /\
                     (!p. prime p /\
                          ring_of_num (ring_of_integers k) p IN P /\
                          coprime
                           (CARD(group_carrier(inertia_group(k,l) h
                              (ring_of_integers l)
                              (@Q. prime_ideal (ring_of_integers l) Q /\
                                   IMAGE h P SUBSET Q))),p)
                          ==> local_character_conductor
                               (ring_of_integers k) P
                               (hecke_local_character k (\x. inv(om x)) P)
                              <= 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_ORDER_HECKE_CHARACTER_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_INV_EQ_1; o_THM; CNJ_EQ_CX]; ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[HECKE_UNRAMIFIED_AT_INV; ARTIN_UNRAMIFIED_AT_CNJ;
              ARTIN_LOCAL_VALUE_CNJ; LOCAL_CHARACTER_CONDUCTOR_HECKE_INV] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(SUBST1_TAC o SYM o C MP th)) THEN
  MATCH_MP_TAC UNITARY_HECKE_CHARACTER_INV_CNJ THEN
  EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[FINITE_ORDER_HECKE_CHARACTER_UNITARY;
               HCA_UNIFORMIZER_IDELE_VALUATION]);;

(* ------------------------------------------------------------------------- *)
(* The character om of psi together with its inverse, the character of       *)
(* cnj o psi: both have the clauses of ARTIN_HECKE_CHARACTER, their          *)
(* conductor exponents agree, and om is 1 on the ideles with finite part 1   *)
(* that are positive at the real embeddings.                                 *)
(* ------------------------------------------------------------------------- *)

let ARTIN_HECKE_CHARACTER_PAIR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi
        ==> ?om:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex.
        finite_order_hecke_character k om /\
        ((!x. ring_unit (adele_ring k) x ==> om x = Cx(&1)) <=>
         (!s. s IN group_carrier(galois_group(k,l) h)
              ==> psi s = Cx(&1))) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> (hecke_unramified_at k om P <=>
                  artin_unramified_at (k,l) h psi P) /\
                 (artin_unramified_at (k,l) h psi P
                  ==> om(uniformizer_idele k P) =
                      artin_local_value (k,l) h psi P) /\
                 (!p. prime p /\
                      ring_of_num (ring_of_integers k) p IN P /\
                      coprime
                       (CARD(group_carrier(inertia_group(k,l) h
                          (ring_of_integers l)
                          (@Q. prime_ideal (ring_of_integers l) Q /\
                               IMAGE h P SUBSET Q))),p)
                      ==> local_character_conductor
                           (ring_of_integers k) P
                           (hecke_local_character k om P)
                          <= 1)) /\
        finite_order_hecke_character k (\x. inv(om x)) /\
        ((!x. ring_unit (adele_ring k) x ==> inv(om x) = Cx(&1)) <=>
         (!s. s IN group_carrier(galois_group(k,l) h)
              ==> (cnj o psi) s = Cx(&1))) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> (hecke_unramified_at k (\x. inv(om x)) P <=>
                  artin_unramified_at (k,l) h (cnj o psi) P) /\
                 (artin_unramified_at (k,l) h (cnj o psi) P
                  ==> inv(om(uniformizer_idele k P)) =
                      artin_local_value (k,l) h (cnj o psi) P) /\
                 (!p. prime p /\
                      ring_of_num (ring_of_integers k) p IN P /\
                      coprime
                       (CARD(group_carrier(inertia_group(k,l) h
                          (ring_of_integers l)
                          (@Q. prime_ideal (ring_of_integers l) Q /\
                               IMAGE h P SUBSET Q))),p)
                      ==> local_character_conductor
                           (ring_of_integers k) P
                           (hecke_local_character k (\x. inv(om x)) P)
                          <= 1)) /\
        (!P. local_character_conductor (ring_of_integers k) P
               (hecke_local_character k (\x. inv(om x)) P) =
             local_character_conductor (ring_of_integers k) P
               (hecke_local_character k om P)) /\
        (!x. ring_unit (adele_ring k) x /\
             SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
             (!f. f IN real_embeddings k ==> &0 < Re(FST x f))
             ==> om x = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    ARTIN_HECKE_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `art:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `psi:(B->B)->complex`)))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x. ring_unit (adele_ring k) x /\
        SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
        (!f. f IN real_embeddings k ==> &0 < Re(FST x f))
        ==> ((psi:(B->B)->complex) o
             (art:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B))
            x = Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x =
      group_id(galois_group(k:A ring,l:B ring) (h:A->B))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
    REWRITE_TAC[UNIT_GROUP_COMPLEX_RING];
    ALL_TAC] THEN
  ABBREV_TAC
   `om = (psi:(B->B)->complex) o
         (art:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `om:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `psi:(B->B)->complex`;
    `om:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
   ARTIN_HECKE_CHARACTER_CNJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[LOCAL_CHARACTER_CONDUCTOR_HECKE_INV]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem: the idele class character of an abelian Artin           *)
(* character.                                                                *)
(* ------------------------------------------------------------------------- *)

the_interface := artinidele_saved_interface;;
type_invention_error := artinidele_saved_tie;;
