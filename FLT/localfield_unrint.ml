(* ========================================================================= *)
(* Rings of integers of finite extensions of Q_p inside an algebraic         *)
(* closure. The setting is that of FLT/hopfkummer.ml: c an algebraically     *)
(* closed field, algebraic over Q_p via h, with a nonarchimedean absolute    *)
(* value g whose unit ball is the integral closure of Z_p in c. For a        *)
(* subfield K of c finite over Q_p, O = {x | x IN K /\ g x <= &1} is a       *)
(* subring of c and a PID, and every element of c fixed by the automorphisms *)
(* of c over O is a fraction of O                                            *)
(* (PADIC_ALGEBRAIC_CLOSURE_SUBFIELD_INTEGERS). If K is moreover Galois over *)
(* Q_p and fixed by inertia (by every t in Gal(c/Q_p) that moves each        *)
(* element of the unit ball by less than 1), then O is free over Z_p on a    *)
(* basis b with a trace-dual basis d in O, the traces written as sums over   *)
(* any set R of representatives in Gal(c/Q_p) of Gal(K/Q_p)                  *)
(* (PADIC_ALGEBRAIC_CLOSURE_UNRAMIFIED_TRACE_DUAL): there e = 1, so O/(p) is *)
(* reduced and the discriminant of b is a unit.                              *)
(*                                                                           *)
(* Needs: FLT/hopfkummer.ml (GALOIS_GROUP_FIELD_OF_FRACTIONS and             *)
(* PADIC_INERTIA_FIXED_POWER_UNIT are cited, not copied).                    *)
(* ========================================================================= *)

needs "FLT/hopfkummer.ml";;

(* ------------------------------------------------------------------------- *)
(* The valuation ring O of a finite extension K of Q_p inside c: a subring   *)
(* and a PID, and the elements of c fixed by the automorphisms of c over O   *)
(* are fractions of O.                                                       *)
(* ------------------------------------------------------------------------- *)

let PADIC_ALGEBRAIC_CLOSURE_SUBFIELD_INTEGERS = prove
 (`!p (c:C ring) h g K O.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        K subfield_of c /\
        IMAGE h (ring_carrier(padic_number_field p)) SUBSET K /\
        finite_extension(padic_number_field p,subfield_generated c K) h /\
        O = {x | x IN K /\ g x <= &1}
        ==> O subring_of c /\
            PID(subring_generated c O) /\
            ring_monomorphism(subring_generated c O,c) I /\
            (!y. y IN ring_carrier c /\
                 (!t. t IN group_carrier
                            (galois_group(subring_generated c O,c) I)
                      ==> t y = y)
                 ==> ?a b. a IN ring_carrier(subring_generated c O) /\
                           b IN ring_carrier(subring_generated c O) /\
                           ~(b = ring_0(subring_generated c O)) /\
                           ring_mul c (I b) y = I a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
      SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  (* the unit ball and O *)
  SUBGOAL_THEN
   `{x | x IN ring_carrier c /\ (g:C->real) x <= &1} subring_of c`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `g:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `(K:C->bool) subring_of c` ASSUME_TAC THENL
   [ASM_MESON_TAC[subfield_of]; ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN K /\ (g:C->real) x <= &1} subring_of c`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{x | x IN K /\ (g:C->real) x <= &1} =
      K INTER {x | x IN ring_carrier c /\ g x <= &1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      ASM_SMT_TAC[subring_of; SUBSET];
      ASM_SIMP_TAC[SUBRING_OF_INTER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) /\
    IMAGE (h o padic_integer_inclusion p)
          (ring_carrier(padic_integer_ring p)) SUBSET K`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                        (ring_carrier(padic_number_field p))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
      ASM_SMT_TAC[ring_homomorphism]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* PID: O is the integral closure of Z_p in K, a DVR *)
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `subfield_generated c (K:C->bool)`]
      FINITE_EXTENSION_FREE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `bq:num->C`) THEN
    MP_TAC(ISPECL [`p:num`; `subfield_generated c (K:C->bool)`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `extension_degree(padic_number_field p,
                                     subfield_generated c (K:C->bool)) h`;
                   `bq:num->C`]
      PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      (* field_extension(Q_p,subfield_generated c K) h *)
      ASM_SMT_TAC[finite_extension];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    MATCH_MP_TAC(MESON[DVR] `(r:C ring) = s ==> DVR r ==> PID s`) THEN
    (* subfield_generated c K = subring_generated c K, carrier K *)
    SUBGOAL_THEN
     `subfield_generated c (K:C->bool) = subring_generated c K`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV
       [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | integral_element (padic_integer_ring p,subring_generated c K)
             ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
              padic_integer_inclusion p) x} =
      {x | x IN K /\ (g:C->real) x <= &1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
      W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_ELEMENT_SUBRING_GENERATED o
        lhand o snd) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SMT_TAC[subring_of; SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN SET_TAC[];
    ALL_TAC] THEN
  (* the inclusion is a monomorphism *)
  CONJ_TAC THENL
   [REWRITE_TAC[I_DEF; RING_MONOMORPHISM_INCLUSION]; ALL_TAC] THEN
  (* the fixed-field clause *)
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; I_THM] THEN
  SUBGOAL_THEN `(y:C) IN K` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `galois_extension(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `K:C->bool`]
      FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[fixed_field; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC
     `(t:C->C) IN group_carrier(galois_group(subfield_generated c K,c) I)` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    SET_TAC[];
    ALL_TAC] THEN
  (* y = a / p^m *)
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`]
    PADIC_INERTIA_FIXED_POWER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num c p IN (K:C->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o SPEC `p:num`) THEN
    MATCH_MP_TAC(SET_RULE
     `!s. IMAGE (f:A->B) s SUBSET t /\ x IN s ==> f x IN t`) THEN
    EXISTS_TAC `ring_carrier(padic_number_field p)` THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ASM_CASES_TAC `y = ring_0(c:C ring)` THENL
   [MAP_EVERY EXISTS_TAC [`ring_0(c:C ring)`; `ring_1(c:C ring)`] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value] o
      MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
      check (fun th -> concl th = `(K:C->bool) subring_of c`)) THEN
    SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0 /\ g(ring_1 c) = &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN
      ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; REAL_POS; REAL_LE_REFL] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_1; RING_0; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (g:C->real) y` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `y:C` o CONJUNCT1 o
      GEN_REWRITE_RULE I [absolute_value] o
      MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(g:C->real)(ring_of_num c p)`; `inv((g:C->real) y)`]
    REAL_ARCH_POW_INV) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul c (ring_pow c (ring_of_num c p) m) (y:C)`;
    `ring_pow c (ring_of_num c p) m:C`] THEN
  (* memberships in K, absolute values, nonzero *)
  REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value] o
    MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    check (fun th -> concl th = `(K:C->bool) subring_of c`)) THEN
  SUBGOAL_THEN `ring_pow c (ring_of_num c p) m IN (K:C->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_pow c (ring_of_num c p) m) = g(ring_of_num c p) pow m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; FIELD_NONTRIVIAL;
                 RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (g:C->real)(ring_of_num c p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `inv((g:C->real) y) * g y` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_LE_REFL]];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* K Galois and unramified over Q_p: a Z_p-basis of O with a trace-dual      *)
(* basis in O, the traces as sums over representatives of Gal(K/Q_p).        *)
(* ------------------------------------------------------------------------- *)

let PADIC_ALGEBRAIC_CLOSURE_UNRAMIFIED_TRACE_DUAL = prove
 (`!p (c:C ring) h g K O.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        K IN finite_galois_subfields(padic_number_field p,c) h /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p)) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> !x. x IN K ==> t x = x) /\
        O = {x | x IN K /\ g x <= &1}
        ==> ?n b d.
              n = extension_degree(padic_number_field p,
                                   subfield_generated c K) h /\
              free_basis (padic_integer_ring p,subring_generated c O)
                         (h o padic_integer_inclusion p) n b /\
              (!i. i < n ==> d i IN O) /\
              (?R. FINITE R /\
                   R SUBSET group_carrier
                             (galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p)) /\
                   !t. t IN group_carrier
                             (galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p))
                       ==> ?!s. s IN R /\ !x. x IN K ==> t x = s x) /\
              !R. FINITE R /\
                  R SUBSET group_carrier
                            (galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
                  (!t. t IN group_carrier
                             (galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p))
                       ==> ?!s. s IN R /\ !x. x IN K ==> t x = s x)
                  ==> !i j. i < n /\ j < n
                            ==> ring_sum c R
                                  (\s. s(ring_mul c (b i) (d j))) =
                                if i = j then ring_1 c else ring_0 c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  (* (1): O is a subring, a PID, ... *)
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `K:C->bool`; `O:C->bool`]
    PADIC_ALGEBRAIC_CLOSURE_SUBFIELD_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* fields, Galois *)
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h /\
    galois_extension(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
      SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  (* Gc is the Galois group *)
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  (* e = 1: every nonzero x in O is p^e w with g w = 1 *)
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`]
    PADIC_INERTIA_FIXED_POWER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pu"))) THEN
  (* Z_p: a PID, local, maximal ideal (p), finite residue field *)
  SUBGOAL_THEN
   `PID(padic_integer_ring p) /\ local_ring(padic_integer_ring p) /\
    maximal_ideal (padic_integer_ring p)
     (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}) /\
    padic_integer_map p (&p) IN ring_carrier(padic_integer_ring p) /\
    FINITE(ring_carrier(quotient_ring (padic_integer_ring p)
     (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_RING_PRIME_IDEAL_GENERATED) THEN
    MP_TAC(SPEC `p:num` INTEGER_RING_PRIME_NOT_IN_IDEAL_POW_2) THEN
    ASM_REWRITE_TAC[padic_integer_ring; padic_integer_map] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`]
      DEDEKIND_ADIC_COMPLETION) THEN
    MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`;
                   `&p:int`] DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
    MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`]
      DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
    ASM_REWRITE_TAC[DEDEKIND_INTEGER_RING; INTEGER_RING; IN_UNIV] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o check (fun th -> is_conj(concl th) &&
        (try fst(dest_const(rator(lhand(concl th)))) = "DVR"
         with Failure _ -> false))) THEN SIMP_TAC[DVR];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o check (fun th -> is_conj(concl th) &&
        (try fst(dest_const(rator(lhand(concl th)))) = "DVR"
         with Failure _ -> false))) THEN SIMP_TAC[DVR];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `integer_ring` THEN REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      FIRST_ASSUM(ACCEPT_TAC o last o CONJUNCTS o
        check (fun th -> is_conj(concl th) &&
        (try fst(dest_const(rator(lhand(concl th)))) = "DVR"
         with Failure _ -> false)));
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP ISOMORPHIC_RING_FINITENESS th]) THEN
      REWRITE_TAC[MATCH_MP ISOMORPHIC_RING_FINITENESS
       (INST [`p:num`,`n:num`] INTEGER_QUOTIENT_RING_ISOMORPHIC_MOD)] THEN
      ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN ASM_SMT_TAC[PRIME_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) /\
    IMAGE (h o padic_integer_inclusion p)
          (ring_carrier(padic_integer_ring p)) SUBSET K /\
    ring_homomorphism(padic_integer_ring p,padic_number_field p)
      (padic_integer_inclusion p)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                        (ring_carrier(padic_number_field p))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
      ASM_SMT_TAC[ring_homomorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(K:C->bool) subring_of c /\
    field_extension(padic_number_field p,subfield_generated c K)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subfield_of; finite_extension]; ALL_TAC] THEN
  (* a Z_p-basis of O that is also a Q_p-basis of K *)
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `subfield_generated c (K:C->bool)`]
    FINITE_EXTENSION_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `bq:num->C`) THEN
  ABBREV_TAC
   `n = extension_degree(padic_number_field p,subfield_generated c (K:C->bool))
          (h:((num->int->bool)#(num->int->bool)->bool)->C)` THEN
  SUBGOAL_THEN
   `~(ring_of_num (padic_number_field p) n = ring_0(padic_number_field p))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "n" THEN ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `subfield_generated c (K:C->bool)`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`; `n:num`;
                 `bq:num->C`] INTEGRAL_CLOSURE_FREE_BASIS) THEN
  REWRITE_TAC[GSYM padic_number_field; GSYM padic_integer_inclusion] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `subring_generated (subfield_generated c (K:C->bool))
      {x | integral_element (padic_integer_ring p,subfield_generated c K)
           ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
            padic_integer_inclusion p) x} =
    subring_generated c {x | x IN K /\ (g:C->real) x <= &1}`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `subfield_generated c (K:C->bool) = subring_generated c K`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV
       [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | integral_element (padic_integer_ring p,subring_generated c K)
             ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
              padic_integer_inclusion p) x} =
      {x | x IN K /\ (g:C->real) x <= &1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
      W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_ELEMENT_SUBRING_GENERATED o
        lhand o snd) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SMT_TAC[subring_of; SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN SET_TAC[];
    ALL_TAC] THEN
  (* p in Z_p, and its image ring_of_num c p *)
  SUBGOAL_THEN `padic_integer_map p (&p) = ring_of_num (padic_integer_ring p) p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`]
      DEDEKIND_ADIC_COMPLETION) THEN
    MP_TAC(SPEC `p:num` INTEGER_RING_PRIME_IDEAL_GENERATED) THEN
    ASM_REWRITE_TAC[DEDEKIND_INTEGER_RING] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[GSYM padic_integer_ring; GSYM padic_integer_map] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      last o CONJUNCTS) THEN
    DISCH_THEN(MP_TAC o SPEC `&p:int` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    REWRITE_TAC[INTEGER_RING_OF_INT; I_THM; RING_OF_INT_OF_NUM] THEN
    REWRITE_TAC[INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p)
      (padic_integer_map p (&p)) = ring_of_num c p`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (check (fun th -> concl th =
        `ring_homomorphism(padic_integer_ring p,c)
           ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
            padic_integer_inclusion p)`) th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num c p IN {x | x IN K /\ (g:C->real) x <= &1}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o SPEC `p:num`) THEN
    MATCH_MP_TAC(SET_RULE
     `!s. IMAGE (f:A->B) s SUBSET t /\ x IN s ==> f x IN t`) THEN
    EXISTS_TAC `ring_carrier(padic_number_field p)` THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  (* O/(p) is reduced: x^m IN (p) ==> x IN (p), from e = 1 *)
  SUBGOAL_THEN
   `!x m. x IN ring_carrier
                (subring_generated c {x | x IN K /\ (g:C->real) x <= &1}) /\
          ring_pow (subring_generated c {x | x IN K /\ g x <= &1}) x m IN
          ideal_generated (subring_generated c {x | x IN K /\ g x <= &1})
            {((h:((num->int->bool)#(num->int->bool)->bool)->C) o
              padic_integer_inclusion p) (padic_integer_map p (&p))}
          ==> x IN
              ideal_generated (subring_generated c {x | x IN K /\ g x <= &1})
                {(h o padic_integer_inclusion p) (padic_integer_map p (&p))}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_POW_SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:C`; `m:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value] o
      MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
      check (fun th -> concl th = `(K:C->bool) subring_of c`)) THEN
    SUBGOAL_THEN
     `(x:C) IN ring_carrier c /\ (z:C) IN ring_carrier c /\
      ring_of_num c p IN (K:C->bool) /\ (g:C->real)(ring_of_num c p) <= &1`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `x = ring_0(c:C ring)` THENL
     [EXISTS_TAC `ring_0(c:C ring)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM] THEN
      SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_0]; REWRITE_TAC[REAL_POS]];
      ALL_TAC] THEN
    USE_THEN "pu" (MP_TAC o SPEC `x:C`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `t:C->C` o
        check (fun th -> is_forall(concl th) &&
        (let v,b = dest_forall(concl th) in
         fst(dest_var v) = "t" && is_imp b && is_forall(rand b)))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num`
     (X_CHOOSE_THEN `u:C` STRIP_ASSUME_TAC)) THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
     (SPEC `e:num` num_CASES) THENL
     [SUBGOAL_THEN `(g:C->real) x = &1` ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          try rand(concl th) = `x:C` && is_comb(lhand(concl th))
          with Failure _ -> false)) THEN
        REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_LID];
        ALL_TAC] THEN
      SUBGOAL_THEN `(g:C->real)(ring_pow c x m) = &1` ASSUME_TAC THENL
       [ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
                     FIELD_NONTRIVIAL; REAL_POW_ONE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(g:C->real)(ring_mul c (ring_of_num c p) z) <= g(ring_of_num c p)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_OF_NUM] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RING_OF_NUM];
        ALL_TAC] THEN
      UNDISCH_TAC
       `(g:C->real)(ring_mul c (ring_of_num c p) z) <= g(ring_of_num c p)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
        `ring_pow c (x:C) m = ring_mul c (ring_of_num c p) z`)) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul c (ring_pow c (ring_of_num c p) k) (u:C)` THEN
    SUBGOAL_THEN
     `x = ring_mul c (ring_of_num c p)
            (ring_mul c (ring_pow c (ring_of_num c p) k) (u:C))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        try rand(concl th) = `x:C` && is_comb(lhand(concl th))
        with Failure _ -> false)) THEN
      REWRITE_TAC[ring_pow] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul c (ring_pow c (ring_of_num c p) k) (u:C) IN K`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul c (ring_pow c (ring_of_num c p) k) (u:C) =
        ring_mul c (ring_inv c (ring_of_num c p)) x`
      SUBST1_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
          try is_eq(concl th) && lhand(concl th) = `x:C`
          with Failure _ -> false)) THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_POW; RING_OF_NUM;
                     RING_MUL; FIELD_MUL_LINV; RING_MUL_LID];
        ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (term_match []
          `!x y. x IN K /\ y IN K ==> ring_mul c x y IN (K:C->bool)`)
        (concl th))) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBFIELD_INV THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM CONJ_ASSOC] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    SUBGOAL_THEN
     `(g:C->real)(ring_mul c (ring_pow c (ring_of_num c p) k) u) =
      g(ring_of_num c p) pow k`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_OF_NUM; ABSOLUTE_VALUE_POW;
                   NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; FIELD_NONTRIVIAL;
                   REAL_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_OF_NUM]; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* Z_p maps into O *)
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,
      subring_generated c {x | x IN K /\ (g:C->real) x <= &1})
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!s. IMAGE (f:A->B) s SUBSET t /\ x IN s ==> f x IN t`) THEN
      EXISTS_TAC `ring_carrier(padic_integer_ring p)` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) a IN ring_carrier c`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!s. s SUBSET t /\ x IN s ==> (x:A) IN t`) THEN
      EXISTS_TAC `K:C->bool` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (check (fun th ->
      can (term_match []
        `!x. x IN ring_carrier c ==> ((g:C->real) x <= &1 <=> P x)`)
      (concl th)) th) (ASSUME
      `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p) a IN ring_carrier c`)]) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the discriminant is a unit and the trace form has a dual basis *)
  MP_TAC(ISPECL
   [`padic_integer_ring p`;
    `subring_generated c {x | x IN K /\ (g:C->real) x <= &1}`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `n:num`; `w:num->C`; `padic_integer_map p (&p)`]
   BASIS_DISCRIMINANT_UNIT_REDUCED_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`;
    `subring_generated c {x | x IN K /\ (g:C->real) x <= &1}`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `n:num`; `w:num->C`] FREE_BASIS_TRACE_DUAL) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->C` (LABEL_TAC "dual")) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `w:num->C`; `d:num->C`] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "dual" (fun th ->
      MP_TAC(CONJUNCT1(MATCH_MP th (ASSUME `(i:num) < n`)))) THEN
    MP_TAC(ISPECL [`c:C ring`; `{x | x IN K /\ (g:C->real) x <= &1}`]
      CARRIER_SUBRING_GENERATED_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* restriction to K maps Gal(C/Q_p) onto Gal(K/Q_p) *)
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`; `K:C->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(LABEL_TAC "img" o CONJUNCT2 o CONJUNCT1) THEN
  CONJ_TAC THENL
   [(* representatives: a section of the restriction map *)
    USE_THEN "img" (MP_TAC o MATCH_MP (SET_RULE
      `IMAGE (f:A->B) s = t ==> !y. y IN t ==> ?x. x IN s /\ f x = y`)) THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `sec:(C->C)->(C->C)` (LABEL_TAC "sec")) THEN
    EXISTS_TAC
     `IMAGE (sec:(C->C)->(C->C))
        (group_carrier(galois_group(padic_number_field p,subfield_generated c K)
           (h:((num->int->bool)#(num->int->bool)->bool)->C)))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
      USE_THEN "sec" (MP_TAC o SPEC `s:C->C`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                  FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `(\x. if x IN K then (t:C->C) x else x)` THEN
        MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [USE_THEN "img" (fun th -> REWRITE_TAC[GSYM th]) THEN
          REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `t:C->C` THEN
          ASM_REWRITE_TAC[];
          DISCH_TAC] THEN
        USE_THEN "sec"
         (MP_TAC o SPEC `(\x. if x IN K then (t:C->C) x else x)`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[FUN_EQ_THM] THEN
        DISCH_TAC THEN X_GEN_TAC `z:C` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `z:C`) THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[];
        X_GEN_TAC `s1:C->C` THEN DISCH_TAC THEN DISCH_TAC THEN
        X_GEN_TAC `s2:C->C` THEN DISCH_TAC THEN DISCH_TAC THEN
        AP_TERM_TAC THEN
        USE_THEN "sec" (MP_TAC o SPEC `s1:C->C`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
        USE_THEN "sec" (MP_TAC o SPEC `s2:C->C`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:C` THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `z:C`) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `z:C`) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]];
    ALL_TAC] THEN
  (* the trace identities, summed over any set R of representatives *)
  X_GEN_TAC `R:(C->C)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep"))) THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(w:num->C) i IN {x | x IN K /\ (g:C->real) x <= &1} /\
    (d:num->C) j IN {x | x IN K /\ g x <= &1}`
  MP_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `{x | x IN K /\ (g:C->real) x <= &1}`]
      CARRIER_SUBRING_GENERATED_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p`;
        `padic_integer_ring p`;
        `subring_generated c {x | x IN K /\ (g:C->real) x <= &1}`;
        `n:num`; `w:num->C`] FREE_BASIS_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "dual" (fun th ->
        REWRITE_TAC[CONJUNCT1(MATCH_MP th (ASSUME `(j:num) < n`))])];
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `(w:num->C) i IN ring_carrier c /\ (d:num->C) j IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `K:C->bool`] SUBRING_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c ((w:num->C) i) ((d:num->C) j) = ring_mul c (d j) (w i)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul c ((d:num->C) j) ((w:num->C) i) IN K` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the sum over R is the sum over Gal(K/Q_p) *)
  SUBGOAL_THEN
   `ring_sum c R (\s. s(ring_mul c ((d:num->C) j) ((w:num->C) i))) =
    ring_sum c
     (group_carrier(galois_group(padic_number_field p,subfield_generated c K)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
     (\s. s(ring_mul c (d j) (w i)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `group_carrier(galois_group(padic_number_field p,subfield_generated c K)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)) =
      IMAGE (\f x. if x IN K then f x else x) (R:(C->C)->bool)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `sg:C->C` THEN
      EQ_TAC THENL
       [USE_THEN "img" (fun th ->
          GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `t:C->C`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        USE_THEN "rep" (MP_TAC o SPEC `t:C->C`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[EXISTS_UNIQUE_THM]] THEN
        DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC o CONJUNCT1) THEN
        EXISTS_TAC `s:C->C` THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
        X_GEN_TAC `z:C` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `z:C`) THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `s:C->C`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        USE_THEN "img" (fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `s:C->C` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(SET_RULE `!s. s SUBSET t /\ x IN s ==> (x:A) IN t`) THEN
        EXISTS_TAC `R:(C->C)->bool` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`s1:C->C`; `s2:C->C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(s1:C->C) IN group_carrier(galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC(SET_RULE `!s. s SUBSET t /\ x IN s ==> (x:A) IN t`) THEN
        EXISTS_TAC `R:(C->C)->bool` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "rep" (MP_TAC o SPEC `s1:C->C`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[EXISTS_UNIQUE_THM]] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:C`) THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  (* ... which is the trace from K to Q_p *)
  SUBGOAL_THEN `ring_carrier(subfield_generated c (K:C->bool)) = K`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum c
     (group_carrier(galois_group(padic_number_field p,subfield_generated c K)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
     (\s. s(ring_mul c ((d:num->C) j) ((w:num->C) i))) =
    h(algebra_trace(padic_number_field p,subfield_generated c K) h
        (ring_mul c (d j) (w i)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `subfield_generated c (K:C->bool)`;
                   `ring_mul c ((d:num->C) j) ((w:num->C) i)`]
      ALGEBRA_TRACE_NORM_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `subfield_generated c (K:C->bool) = subring_generated c K`
    (fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o LAND_CONV) [th]) THENL
     [GEN_REWRITE_TAC LAND_CONV
       [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `sg:C->C` THEN
    MATCH_MP_TAC(TAUT `(p ==> q) ==> (p <=> p /\ q)`) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  (* ... which is the image of the trace from O to Z_p *)
  MP_TAC(ISPECL
   [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `padic_integer_inclusion p`; `I:C->C`;
    `padic_integer_ring p`;
    `subring_generated c {x | x IN K /\ (g:C->real) x <= &1}`;
    `padic_number_field p`; `subfield_generated c (K:C->bool)`;
    `n:num`; `w:num->C`; `ring_mul c ((d:num->C) j) ((w:num->C) i)`]
   ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_O_ID; I_THM; o_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC FIELD_EXTENSION_IMP_MONOMORPHISM THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `subfield_generated c (K:C->bool) = subring_generated c K`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV
         [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ;
                   CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_I] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
      MP_TAC(ISPECL [`c:C ring`; `{x | x IN K /\ (g:C->real) x <= &1}`]
        CARRIER_SUBRING_GENERATED_SUBRING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
    REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `algebra_trace
     (padic_integer_ring p,
      subring_generated c {x | x IN K /\ (g:C->real) x <= &1})
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)
     (ring_mul c ((d:num->C) j) ((w:num->C) i)) =
    if j = i then ring_1 (padic_integer_ring p)
    else ring_0 (padic_integer_ring p)`
  SUBST1_TAC THENL
   [USE_THEN "dual" (fun th -> MP_TAC(SPEC `i:num`
      (CONJUNCT2(MATCH_MP th (ASSUME `(j:num) < n`))))) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
    `ring_homomorphism(padic_integer_ring p,padic_number_field p)
       (padic_integer_inclusion p)`);
              MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
    `ring_homomorphism(padic_integer_ring p,padic_number_field p)
       (padic_integer_inclusion p)`)] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
    `ring_homomorphism(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`);
              MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
    `ring_homomorphism(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`)]);;
