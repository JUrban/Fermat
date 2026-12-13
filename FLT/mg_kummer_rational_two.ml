(* ========================================================================= *)
(* Kummer theory of the rational field in cocycle form at the prime 2: the   *)
(* unit statement for a group of order 2.                                    *)
(*                                                                           *)
(* k is an algebraic closure of the rational field, G its Galois group and   *)
(* U a group of order 2 with an action of G (necessarily trivial,            *)
(* GROUP_ACTION_ORDER_TWO_TRIVIAL). The cocycles of G in U whose extension   *)
(* module U x Z/2^m is a flat Galois module over Z_(2) and that are trivial  *)
(* on the inertia groups of all places over all odd primes are at most two   *)
(* (KUMMER_RATIONAL_UNIT_TWO): such a cocycle is the Kummer cocycle of some  *)
(* b with b^2 = u rational (KUMMER_RATIONAL_COCYCLE), u is a unit of Z_(r)   *)
(* times a square for every odd prime r (the valuation criterion             *)
(* KUMMER_RATIONAL_INERTIA_FIXED_CLASS) and for r = 2 (the theorem           *)
(* FLAT_GALOIS_MODULE_UNIT_CLASS_TWO of FLT/mg_flat_unit_two_b.ml, at        *)
(* the extension module mod 2), so                                           *)
(* u is plus or minus a square (PRIME_SUBFIELD_POWER_CLASS_GLOBAL): the      *)
(* cocycle is trivial or the cocycle of a square root of -1                  *)
(* (KUMMER_RATIONAL_TWO_CLASS).                                              *)
(* ========================================================================= *)

needs "FLT/mg_kummer_rational_cocycle.ml";;
needs "FLT/mg_flat_unit_two_b.ml";;

let mg_kummer_rational_two_saved_interface = !the_interface;;
let mg_kummer_rational_two_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* A variant of prove that rejects a premise that is not closed; the         *)
(* theorems proved with it have no premise.                                  *)

let mg_kummer_rational_prove (tm,tac) =
  let th = TAC_PROOF(([],tm),tac) in
  if exists (fun h -> not(frees h = [])) (hyp th)
  then failwith "mg_kummer_rational_prove: a premise that is not closed" else
  let t' = concl th in
  if t' = tm then th else
  try EQ_MP (ALPHA t' tm) th
  with Failure _ -> failwith "mg_kummer_rational_prove: wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* An action by automorphisms on a group of order 2 is trivial.              *)
(* ------------------------------------------------------------------------- *)

let GROUP_ORDER_TWO_ELEMENTS = prove
 (`!(U:B group).
        FINITE(group_carrier U) /\ CARD(group_carrier U) = 2
        ==> ?y. y IN group_carrier U /\ ~(y = group_id U) /\
                !x. x IN group_carrier U ==> x = group_id U \/ x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(group_carrier (U:B group) = {group_id U})` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `CARD(group_carrier(U:B group)) = 2` THEN
    ASM_REWRITE_TAC[CARD_SING] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?y:B. y IN group_carrier U /\ ~(y = group_id U)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `U:B group` GROUP_ID) THEN ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`U:B group`; `2`; `y:B`; `x:B`]
    PRIME_ORDER_GROUP_ELEMENT_POWERS) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[ARITH_RULE `j < 2 <=> j = 0 \/ j = 1`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[group_pow; GROUP_POW_1]);;

let GROUP_ACTION_ORDER_TWO_TRIVIAL = prove
 (`!(G:K group) (U:B group) act.
        abelian_group_action G U act /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = 2
        ==> !a x. a IN group_carrier G /\ x IN group_carrier U
                  ==> act a x = x`,
  REWRITE_TAC[abelian_group_action; group_action; group_homomorphism;
              GSYM CONJ_ASSOC] THEN
  INTRO_TAC "!G U act; ab cl aid amul hom fin card; !a x; aG xU" THEN
  MP_TAC(ISPEC `U:B group` GROUP_ORDER_TWO_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "two")))) THEN
  USE_THEN "two" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "two" (MP_TAC o SPEC `(act:K->B->B) a y`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ACCEPT_TAC) THEN
  REMOVE_THEN "amul" (MP_TAC o SPECL [`group_inv G (a:K)`; `a:K`; `y:B`]) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV]);;

let GROUP_ACTION_ORDER_TWO_CYCLOTOMIC = prove
 (`!(k:D ring) (U:B group) act.
        algebraically_closed_field k /\ ring_char k = 0 /\
        abelian_group_action
          (galois_group(subfield_generated k {},k) I) U act /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = 2
        ==> !a x. a IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                  x IN group_carrier U
                  ==> act a x = group_zpow U x (cyclotomic_character k 2 a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`galois_group(subfield_generated (k:D ring) {},k) I`;
                 `U:B group`; `act:(D->D)->B->B`]
    GROUP_ACTION_ORDER_TWO_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a:D->D`; `x:B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:D ring`; `2`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:D` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:D ring`; `2`; `z:D`; `a:D->D`] CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN
    ASM_SMT_TAC[IN_GALOIS_GROUP; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; ARITH_EQ] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0; ARITH_EQ]; ALL_TAC] THEN
  STRIP_TAC THEN SUBGOAL_THEN `n = 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_1]);;

(* ------------------------------------------------------------------------- *)
(* A set whose elements are a or lie in a class of at most one element has   *)
(* at most two elements.                                                     *)
(* ------------------------------------------------------------------------- *)

let FINITE_CARD_LE_2_CLASS = prove
 (`!(s:A->bool) a P.
        (!x. x IN s ==> x = a \/ P x) /\
        (!x y. x IN s /\ y IN s /\ P x /\ P y ==> x = y)
        ==> FINITE s /\ CARD s <= 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?b:A. s SUBSET {a,b}` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `?x:A. x IN s /\ P x` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `b:A` THEN ASM SET_TAC[];
      EXISTS_TAC `a:A` THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INSERT; FINITE_EMPTY];
    TRANS_TAC LE_TRANS `CARD {a:A,b}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
      REPEAT COND_CASES_TAC THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A cocycle in U of order 2 that is flat at 2 and trivial on the inertia at *)
(* the odd primes is the Kummer cocycle of some b with b^2 plus or minus the *)
(* square of a rational.                                                     *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_TWO_CLASS = mg_kummer_rational_prove
 (`!(k:D ring) (U:B group) act m c.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        abelian_group_action (galois_group (subfield_generated k {},k) I)
                             U act /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = 2 /\
        ~(m = 0) /\
        c IN group_action_cocycles
               (galois_group (subfield_generated k {},k) I) U act /\
        c IN selmer_flat_cocycles
               (subring_generated k (rat_localized_at k 2),k)
               (\y. y) U act (2 EXP m) /\
        (!r v mm a.
             prime r /\ ~(r = 2) /\
             valuation_lies_over k (v,mm) r /\
             a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> c a = group_id U)
        ==> ?b t. b IN ring_carrier k /\ ~(b = ring_0 k) /\
                  t IN ring_carrier(subfield_generated k {}) /\
                  (ring_pow k b 2 = ring_pow k t 2 \/
                   ring_pow k b 2 = ring_neg k (ring_pow k t 2)) /\
                  !a. a IN group_carrier
                            (galois_group (subfield_generated k {},k) I)
                      ==> (c a = group_id U <=> a b = b)`,
  INTRO_TAC "!k U act m c; acf ch gal act fin card m0 coc flat odd" THEN
  SUBGOAL_THEN `field(k:D ring) /\ integral_domain k` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPEC `U:B group` GROUP_ORDER_TWO_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "two")))) THEN
  MP_TAC(ISPECL [`k:D ring`; `2`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:D` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) o
    CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME; PRIME_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:D ring`; `U:B group`; `act:(D->D)->B->B`]
    GROUP_ACTION_ORDER_TWO_CYCLOTOMIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cyc") THEN
  MP_TAC(ISPECL [`galois_group(subfield_generated (k:D ring) {},k) I`;
                 `U:B group`; `act:(D->D)->B->B`]
    GROUP_ACTION_ORDER_TWO_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "triv") THEN
  MP_TAC(ISPECL [`k:D ring`; `2`; `U:B group`; `act:(D->D)->B->B`;
                 `2 EXP m`; `c:(D->D)->B`]
    KUMMER_RATIONAL_FLAT_COCYCLE_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(x = 0) /\ ~(x = 1) ==> 2 <= x`) THEN
    ASM_REWRITE_TAC[EXP_EQ_0; EXP_EQ_1; ARITH_EQ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:D->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:D ring`; `2`; `U:B group`; `act:(D->D)->B->B`;
                 `c:(D->D)->B`; `s:D->bool`; `y:B`; `z:D`]
    KUMMER_RATIONAL_COCYCLE) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:D` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "kum"))))) THEN
  MP_TAC(ISPECL [`k:D ring`; `2`; `U:B group`; `c:(D->D)->B`; `y:B`; `z:D`;
                 `b:D`] KUMMER_RATIONAL_COCYCLE_TRIVIAL_FIXES) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN DISCH_THEN(LABEL_TAC "tf") THEN
  SUBGOAL_THEN `~(ring_pow k (b:D) 2 = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `2`; `ring_pow k b 2:D`]
    PRIME_SUBFIELD_POWER_CLASS_GLOBAL) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `t:D`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`b:D`; `t:D`] THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN ASM_CASES_TAC `r = 2` THENL
   [UNDISCH_THEN `r = 2` SUBST_ALL_TAC;
    MP_TAC(ISPECL [`k:D ring`; `r:num`] VALUATION_SUBRING_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:D->bool` (X_CHOOSE_THEN `mm:D->bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `valuation_lies_over (k:D ring) (v,mm) r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
    MATCH_MP_TAC KUMMER_RATIONAL_INERTIA_FIXED_CLASS THEN
    MAP_EVERY EXISTS_TAC [`v:D->bool`; `mm:D->bool`; `b:D`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a:D->D) IN
      group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[INERTIA_GROUP_IN_GALOIS_GROUP]; ALL_TAC] THEN
    USE_THEN "tf" (MP_TAC o SPEC `a:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "odd" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`r:num`; `v:D->bool`; `mm:D->bool`] THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:D ring`; `2`; `U:B group`; `act:(D->D)->B->B`; `m:num`;
                 `c:(D->D)->B`] KUMMER_RATIONAL_FLAT_COCYCLES_MODULUS) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  REWRITE_TAC[selmer_flat_cocycles; IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `abelian_group (U:B group) /\ group_mul U (y:B) y = group_id U /\
    !a. a IN group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)
        ==> (c:(D->D)->B) a IN group_carrier U`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "act" MP_TAC THEN SIMP_TAC[abelian_group_action];
      MP_TAC(ISPECL [`U:B group`; `y:B`] GROUP_POW_GROUP_ORDER) THEN
      ASM_SIMP_TAC[GROUP_POW_2];
      USE_THEN "coc" MP_TAC THEN
      REWRITE_TAC[group_action_cocycles; IN_ELIM_THM; PRODUCT_GROUP;
                  IN_CARTESIAN_PRODUCT] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(prod_group (U:B group) (integer_mod_group 2)) =
    {group_id(prod_group U (integer_mod_group 2)), (y,&0), (group_id U,&1),
     group_mul (prod_group U (integer_mod_group 2)) (group_id U,&1) (y,&0)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; IN_INSERT;
                NOT_IN_EMPTY; PAIR_EQ] THEN
    SIMP_TAC[INTEGER_MOD_GROUP; ARITH; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID] THEN CONV_TAC INT_REDUCE_CONV THEN
    MAP_EVERY X_GEN_TAC [`x1:B`; `j:int`] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o MATCH_MP (INT_ARITH
       `&0 <= (j:int) /\ j < &2 ==> j = &0 \/ j = &1`))) THEN
      USE_THEN "two" (MP_TAC o SPEC `x1:B`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
      CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((y:B,&0:int) = group_id(prod_group U (integer_mod_group 2))) /\
    group_mul (prod_group U (integer_mod_group 2)) (y:B,&0) (y,&0) =
    group_id(prod_group U (integer_mod_group 2)) /\
    ~((group_id U:B,&1:int) = group_id(prod_group U (integer_mod_group 2))) /\
    ~((group_id U:B,&1:int) = (y,&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PROD_GROUP; INTEGER_MOD_GROUP; PAIR_EQ] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)
        ==> cocycle_extension_action (U:B group) (act:(D->D)->B->B) c t
              (y,&0) = (y,&0) /\
            cocycle_extension_action U act c t (group_id U,&1) =
            if t b = b then (group_id U,&1)
            else group_mul (prod_group U (integer_mod_group 2))
                           (group_id U,&1) (y,&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:D->D` THEN DISCH_TAC THEN REMOVE_THEN "cyc" (K ALL_TAC) THEN
    REWRITE_TAC[cocycle_extension_action; PROD_GROUP; INTEGER_MOD_GROUP;
                PAIR_EQ] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_1; GROUP_MUL_LID; GROUP_MUL_RID;
                 GROUP_ID] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    USE_THEN "tf" (MP_TAC o SPEC `t:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "two" (MP_TAC o SPEC `(c:(D->D)->B) t`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:D ring`; `prod_group (U:B group) (integer_mod_group 2)`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c`;
    `(group_id U:B,&1:int)`; `(y:B,&0:int)`; `ring_pow k b 2:D`; `b:D`]
   FLAT_GALOIS_MODULE_UNIT_CLASS_TWO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; ABELIAN_PROD_GROUP;
                 ABELIAN_INTEGER_MOD_GROUP; RING_POW_2];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_POW_2 THEN
  ASM_SMT_TAC[SUBFIELD_SUBFIELD_GENERATED; SUBFIELD_IMP_SUBRING_OF;
                subring_of; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Two square roots of negatives of rational squares differ by a rational    *)
(* factor.                                                                   *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_TWO_RATIO = prove
 (`!(k:D ring) b b' t t'.
        field k /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        b' IN ring_carrier k /\ ~(b' = ring_0 k) /\
        t IN ring_carrier(subfield_generated k {}) /\
        t' IN ring_carrier(subfield_generated k {}) /\
        ring_pow k b 2 = ring_neg k (ring_pow k t 2) /\
        ring_pow k b' 2 = ring_neg k (ring_pow k t' 2)
        ==> ?e. e IN ring_carrier(subfield_generated k {}) /\
                b = ring_mul k e b'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:D ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (k:D ring) {}) subfield_of k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:D) IN ring_carrier k /\ t' IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_IMP_SUBRING_OF; subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(t':D = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_pow k (b':D) 2 = ring_neg k (ring_pow k (ring_0 k) 2)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_NEG_0;
                 INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k b (ring_inv k b'):D = ring_mul k t (ring_inv k t') \/
    ring_mul k b (ring_inv k b'):D =
    ring_neg k (ring_mul k t (ring_inv k t'))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:D ring`; `ring_mul k b (ring_inv k b'):D`;
                   `ring_mul k t (ring_inv k t'):D`]
      INTEGRAL_DOMAIN_SQUARE_EQ) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW_2] THEN
    MATCH_MP_TAC(RING_RULE
     `!k b b' ib t t' it:D.
        b IN ring_carrier k /\ b' IN ring_carrier k /\
        ib IN ring_carrier k /\ t IN ring_carrier k /\
        t' IN ring_carrier k /\ it IN ring_carrier k /\
        ring_mul k b b = ring_neg k (ring_mul k t t) /\
        ring_mul k b' b' = ring_neg k (ring_mul k t' t') /\
        ring_mul k b' ib = ring_1 k /\ ring_mul k t' it = ring_1 k
        ==> ring_mul k (ring_mul k b ib) (ring_mul k b ib) =
            ring_mul k (ring_mul k t it) (ring_mul k t it)`) THEN
    MAP_EVERY EXISTS_TAC [`b':D`; `t':D`] THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; GSYM RING_POW_2];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul k b (ring_inv k b'):D` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_INV];
      MATCH_MP_TAC IN_SUBFIELD_NEG THEN
      ASM_SIMP_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_INV]];
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The unit statement at 2: at most two cocycles.                            *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_UNIT_TWO = mg_kummer_rational_prove
 (`!(k:D ring) (U:B group) act m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        abelian_group_action (galois_group (subfield_generated k {},k) I)
                             U act /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = 2 /\
        ~(m = 0)
        ==> FINITE
             {c | c IN group_action_cocycles
                         (galois_group (subfield_generated k {},k) I) U act /\
                  c IN selmer_flat_cocycles
                         (subring_generated k (rat_localized_at k 2),k)
                         (\y. y) U act (2 EXP m) /\
                  !r v mm a.
                      prime r /\ ~(r = 2) /\
                      valuation_lies_over k (v,mm) r /\
                      a IN group_carrier
                            (inertia_group (subfield_generated k {},k) I
                               (subring_generated k v) mm)
                      ==> c a = group_id U} /\
            CARD
             {c | c IN group_action_cocycles
                         (galois_group (subfield_generated k {},k) I) U act /\
                  c IN selmer_flat_cocycles
                         (subring_generated k (rat_localized_at k 2),k)
                         (\y. y) U act (2 EXP m) /\
                  !r v mm a.
                      prime r /\ ~(r = 2) /\
                      valuation_lies_over k (v,mm) r /\
                      a IN group_carrier
                            (inertia_group (subfield_generated k {},k) I
                               (subring_generated k v) mm)
                      ==> c a = group_id U} <= 2`,
  INTRO_TAC "!k U act m; acf ch gal act fin card m0" THEN
  SUBGOAL_THEN `field(k:D ring) /\ integral_domain k` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (k:D ring) {}) subfield_of k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:D. x IN ring_carrier(subfield_generated k {}) ==> x IN ring_carrier k`
  (LABEL_TAC "Qk") THENL
   [ASM_SMT_TAC[SUBFIELD_IMP_SUBRING_OF; subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x:D. a IN group_carrier(galois_group(subfield_generated k {},k) I) /\
            x IN ring_carrier(subfield_generated k {})
            ==> a x = x`
  (LABEL_TAC "fixQ") THENL
   [REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `U:B group` GROUP_ORDER_TWO_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "two")))) THEN
  MATCH_MP_TAC FINITE_CARD_LE_2_CLASS THEN
  MAP_EVERY EXISTS_TAC
   [`RESTRICTION
      (group_carrier(galois_group(subfield_generated (k:D ring) {},k) I))
      (\a:D->D. group_id (U:B group))`;
    `\c:(D->D)->B.
        ?b t. b IN ring_carrier k /\ ~(b = ring_0 k) /\
              t IN ring_carrier(subfield_generated (k:D ring) {}) /\
              ring_pow k b 2 = ring_neg k (ring_pow k t 2) /\
              !a. a IN group_carrier
                        (galois_group(subfield_generated k {},k) I)
                  ==> (c a = group_id (U:B group) <=> a b = b)`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `c:(D->D)->B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:D ring`; `U:B group`; `act:(D->D)->B->B`; `m:num`;
                   `c:(D->D)->B`] KUMMER_RATIONAL_TWO_CLASS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:D` (X_CHOOSE_THEN `t:D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
         (LABEL_TAC "tf"))))))) THEN
    STRIP_TAC THENL
     [DISJ1_TAC;
      DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`b:D`; `t:D`] THEN
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(b:D) IN ring_carrier(subfield_generated k {})`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:D ring`; `b:D`; `t:D`] INTEGRAL_DOMAIN_SQUARE_EQ) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBFIELD_NEG THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(c:(D->D)->B) IN
        group_action_cocycles
         (galois_group (subfield_generated (k:D ring) {},k) I) U act` THEN
      REWRITE_TAC[group_action_cocycles; IN_ELIM_THM; PRODUCT_GROUP;
                  IN_CARTESIAN_PRODUCT] THEN
      SIMP_TAC[];
      X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
      USE_THEN "tf" (MP_TAC o SPEC `a:D->D`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "fixQ" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:(D->D)->B`; `c':(D->D)->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (K ALL_TAC)) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "c2") (K ALL_TAC)) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:D` (X_CHOOSE_THEN `t:D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "tf1")))))))
   (X_CHOOSE_THEN `b':D` (X_CHOOSE_THEN `t':D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "tf2")))))))) THEN
  SUBGOAL_THEN
   `(c:(D->D)->B) IN
    EXTENSIONAL
     (group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)) /\
    (c':(D->D)->B) IN
    EXTENSIONAL
     (group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)) /\
    (!a. a IN group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)
         ==> c a IN group_carrier (U:B group)) /\
    (!a. a IN group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)
         ==> c' a IN group_carrier (U:B group))`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "c1" MP_TAC THEN REMOVE_THEN "c2" MP_TAC THEN
    REWRITE_TAC[group_action_cocycles; IN_ELIM_THM; PRODUCT_GROUP;
                IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[IN] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `b:D`; `b':D`; `t:D`; `t':D`]
    KUMMER_RATIONAL_TWO_RATIO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:D`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `(e:D) IN ring_carrier k /\ ~(e = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_mul k (ring_0 k) (b':D) = ring_0 k)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC
   `group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((c:(D->D)->B) a = group_id U <=> (c':(D->D)->B) a = group_id U)`
  MP_TAC THENL
   [USE_THEN "tf1" (MP_TAC o SPEC `a:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "tf2" (MP_TAC o SPEC `a:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,k) (a:D->D) /\ a (b':D) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(a:D->D) IN
        group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)` THEN
      REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
      ASM_SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; PERMUTES_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:D->D) (ring_mul k e b') = ring_mul k e (a b')`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN USE_THEN "fixQ" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:D ring`; `e:D`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  USE_THEN "two" (MP_TAC o SPEC `(c:(D->D)->B) a`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "two" (MP_TAC o SPEC `(c':(D->D)->B) a`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MESON_TAC[]);;

the_interface := mg_kummer_rational_two_saved_interface;;
type_invention_error := mg_kummer_rational_two_saved_tie;;
