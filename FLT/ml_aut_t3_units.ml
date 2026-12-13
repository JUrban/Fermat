(* ========================================================================= *)
(* The units modulo a Taylor-Wiles level: coordinates on the units modulo    *)
(* the subgroup of the classes of order prime to p at the primes of Q.       *)
(*                                                                           *)
(* Let p be an odd prime, N a nonzero level, Q a finite set of primes not    *)
(* dividing N, L = cohcarrier_tw_level N Q = N * prod Q, U the group of the  *)
(* units modulo L and H = cohcarrier_tw_units p L Q the subgroup of the      *)
(* units u such that for every q in Q some power u^c, c prime to p, is 1     *)
(* modulo q. Then U / H is the product over the q of Q of the cyclic groups  *)
(* of order p^k, k = index p (q - 1), and the file proves:                   *)
(*                                                                           *)
(*   MLT3_UNITS: let en enumerate Q by the indices j < CARD Q and let gn q   *)
(*   generate the units modulo q. If for every j the class c j is d or       *)
(*   d * un modulo L, where un is 1 modulo L DIV en j and gn (en j) modulo   *)
(*   en j, and d d un lies in H (so c j is a square root, modulo H, of the   *)
(*   class of un or of its inverse), then (U1) every c j is a unit and       *)
(*   c j ^ (p ^ k_j) lies in H, k_j = index p (en j - 1); (U2) every unit x  *)
(*   is, modulo H, a product of powers c j ^ a j with a j < p ^ k_j; (U3)    *)
(*   the exponents a j are unique.                                           *)
(*                                                                           *)
(* The proof. For a prime q dividing L write q - 1 = p^k m with m prime to   *)
(* p. The map u |-> (u rem q)^m is a homomorphism of U into the units        *)
(* modulo q, and u satisfies the condition of H at q iff it lies in the      *)
(* kernel (MLT3E_GROUP_POW_PRIME_TO: in a finite group of order p^k m an     *)
(* element has a trivial power with exponent prime to p iff its m-th power   *)
(* is trivial). In the cyclic group of the units modulo q with generator g   *)
(* an element w with w w g, or with (w / g) (w / g) g, of order prime to p   *)
(* is g^s with s prime to p^k, so w^m has order p^k and every m-th power is  *)
(* a power of w^m with a unique exponent below p^k                           *)
(* (MLT3E_CYCLIC_SQRT_CLASS). At the other primes of Q the class c j lies    *)
(* in the kernel because p is odd (MLT3E_POW_SQUARE_TRIVIAL). The three      *)
(* statements then follow for any abelian group with homomorphisms that      *)
(* have these properties (MLT3E_PRODUCT_COORDINATES).                        *)
(*                                                                           *)
(* The first section holds the general lemmas on groups. No new constant.    *)
(*                                                                           *)
(* The needs line: FLT/cohlevel.ml (cohcarrier_tw_level,                     *)
(* cohcarrier_tw_units); it brings Library/grouptheory.ml,                   *)
(* Library/ringtheory.ml, Library/ring_groups.ml, Library/prime.ml and       *)
(* Library/pocklington.ml, whose theorems the proofs cite.                   *)
(* ========================================================================= *)

let ml_aut_t3_units_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohlevel.ml";;

let ml_aut_t3_units_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Finite groups of order p^k m, cyclic groups.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In a finite group of order p^k m, m prime to p, an element has a trivial  *)
(* power with exponent prime to p iff its m-th power is trivial.             *)
(* ------------------------------------------------------------------------- *)

let MLT3E_GROUP_POW_PRIME_TO = prove
 (`!(G:A group) x p k m.
        FINITE(group_carrier G) /\
        CARD(group_carrier G) = p EXP k * m /\ coprime(p,m) /\
        x IN group_carrier G
        ==> ((?c. coprime(c,p) /\ group_pow G x c = group_id G) <=>
             group_pow G x m = group_id G)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`] GROUP_POW_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_pow G (x:A) c = group_id G` THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    SUBGOAL_THEN `coprime(c,p EXP k)` MP_TAC THENL
     [MATCH_MP_TAC COPRIME_EXP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`group_element_order G (x:A)`,`d:num`) THEN
    SPEC_TAC(`p EXP k`,`pk:num`) THEN CONV_TAC NUMBER_RULE;
    DISCH_TAC THEN EXISTS_TAC `m:num` THEN
    ASM_MESON_TAC[COPRIME_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* An element whose natural powers exhaust a finite group has the order of   *)
(* the group.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLT3E_GENERATOR_ORDER = prove
 (`!(G:A group) ga.
        FINITE(group_carrier G) /\ ga IN group_carrier G /\
        (!z. z IN group_carrier G ==> ?a. z = group_pow G ga a)
        ==> group_element_order G ga = CARD(group_carrier G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `ga:A`] SUBGROUP_GENERATED_ELEMENT_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GROUPS_EQ; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN
  X_GEN_TAC `z:A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `i:int` SUBST1_TAC) THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
    EXISTS_TAC `&a:int` THEN ASM_REWRITE_TAC[GROUP_NPOW]]);;

(* ------------------------------------------------------------------------- *)
(* In a cyclic group of order p^k m with generator ga the m-th power of      *)
(* ga^i is trivial iff p^k divides i.                                        *)
(* ------------------------------------------------------------------------- *)

let MLT3E_CYCLIC_POW_COFACTOR = prove
 (`!(G:A group) ga p k m i.
        FINITE(group_carrier G) /\
        CARD(group_carrier G) = p EXP k * m /\ ~(m = 0) /\
        ga IN group_carrier G /\
        (!z. z IN group_carrier G ==> ?a. z = group_pow G ga a)
        ==> (group_pow G (group_pow G ga i) m = group_id G <=>
             p EXP k divides i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `ga:A`] MLT3E_GENERATOR_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_POW; GROUP_POW_EQ_ID; DIVIDES_RMUL2_EQ]);;

(* ------------------------------------------------------------------------- *)
(* In a finite group of order p^k m every m-th power has order dividing p^k, *)
(* and for p odd an element whose square has trivial m-th power has trivial  *)
(* m-th power.                                                               *)
(* ------------------------------------------------------------------------- *)

let MLT3E_POW_COFACTOR_POW = prove
 (`!(G:A group) x p k m.
        FINITE(group_carrier G) /\
        CARD(group_carrier G) = p EXP k * m /\ x IN group_carrier G
        ==> group_pow G (group_pow G x m) (p EXP k) = group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] GROUP_POW_GROUP_ORDER) THEN
  ASM_SIMP_TAC[GROUP_POW_POW] THEN MESON_TAC[MULT_SYM]);;

let MLT3E_POW_SQUARE_TRIVIAL = prove
 (`!(G:A group) y p k m.
        prime p /\ ~(p = 2) /\ FINITE(group_carrier G) /\
        CARD(group_carrier G) = p EXP k * m /\ y IN group_carrier G /\
        group_pow G (group_mul G y y) m = group_id G
        ==> group_pow G y m = group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `group_pow G (y:A) m`; `2`; `p EXP k`]
    GROUP_POW_COPRIME_EQ_ID) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW] THEN MATCH_MP_TAC COPRIME_EXP THEN
    ASM_MESON_TAC[COPRIME_PRIME_PRIME; PRIME_2];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `group_pow G (group_mul G y y) m = group_id (G:A group)` THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_2; GROUP_POW_POW] THEN MESON_TAC[MULT_SYM];
    MATCH_MP_TAC MLT3E_POW_COFACTOR_POW THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A square root of the class of a generator. Let ga generate a group of     *)
(* order p^k m and let de be an element with (de de ga)^m = 1. Then w = de   *)
(* and w = de ga are powers ga^s with s prime to p^k: the powers of w^m      *)
(* with exponents below p^k are distinct, and every m-th power is one of     *)
(* them.                                                                     *)
(* ------------------------------------------------------------------------- *)

let MLT3E_CYCLIC_SQRT_CLASS = prove
 (`!(G:A group) ga p k m de w.
        ~(p = 0) /\ FINITE(group_carrier G) /\
        CARD(group_carrier G) = p EXP k * m /\ ~(m = 0) /\
        ga IN group_carrier G /\
        (!z. z IN group_carrier G ==> ?a. z = group_pow G ga a) /\
        de IN group_carrier G /\
        group_pow G (group_mul G (group_mul G de de) ga) m = group_id G /\
        (w = de \/ w = group_mul G de ga)
        ==> (!a a'. a < p EXP k /\ a' < p EXP k /\
                    group_pow G (group_pow G w m) a =
                    group_pow G (group_pow G w m) a'
                    ==> a = a') /\
            (!z. z IN group_carrier G
                 ==> ?a. a < p EXP k /\
                         group_pow G z m =
                         group_pow G (group_pow G w m) a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `ga:A`] MLT3E_GENERATOR_ORDER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o ONCE_REWRITE_RULE[MULT_SYM]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `de:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
  SUBGOAL_THEN `p EXP k divides 2 * t + 1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `ga:A`; `p:num`; `k:num`; `m:num`;
                   `2 * t + 1`] MLT3E_CYCLIC_POW_COFACTOR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_pow G ga (2 * t + 1) = group_mul G (group_mul G de de) (ga:A)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; MULT_2];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `?s. (w:A) = group_pow G ga s /\ coprime(s,p EXP k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `t:num` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC];
      EXISTS_TAC `t + 1` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1]; ALL_TAC]] THEN
    UNDISCH_TAC `p EXP k divides 2 * t + 1` THEN
    SPEC_TAC(`p EXP k`,`pk:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. group_pow G (group_pow G (w:A) m) a = group_pow G ga (m * s * a)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GROUP_POW_POW; GROUP_POW] THEN
    AP_TERM_TAC THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:num`; `a':num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    REWRITE_TAC[CONG_MULT_LCANCEL_ALL] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CONG_MULT_LCANCEL_EQ] THEN DISCH_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p EXP k` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST1_TAC) THEN
  MP_TAC(SPECL [`s:num`; `i:num`; `p EXP k`] CONG_SOLVE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `a0:num`) THEN
  EXISTS_TAC `a0 MOD p EXP k` THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0] THEN
  SUBGOAL_THEN
   `group_pow G (group_pow G (ga:A) i) m = group_pow G ga (m * i)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_POW] THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC MULT_SYM;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_EQ] THEN REWRITE_TAC[CONG_MULT_LCANCEL_ALL] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `(a0 MOD p EXP k == a0) (mod (p EXP k))` MP_TAC THENL
   [REWRITE_TAC[CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
  UNDISCH_TAC `(s * a0 == i) (mod (p EXP k))` THEN
  SPEC_TAC(`a0 MOD p EXP k`,`a1:num`) THEN
  SPEC_TAC(`p EXP k`,`pk:num`) THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* A tactic: the assumption with the label lab, specialized to the terms     *)
(* tms, with its antecedent discharged by assumptions, as an antecedent of   *)
(* the goal. (An instance of an assumption must not be rewritten with the    *)
(* assumptions: it would become true.)                                       *)
(* ------------------------------------------------------------------------- *)

let MLT3E_USE_AT (lab:string) (tms:term list) : tactic =
  USE_THEN lab (MP_TAC o SPECL tms) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Coordinates on an abelian group. A homomorphism f that kills all the c j  *)
(* but c i maps a product of powers of the c j to the power of f (c i).      *)
(* ------------------------------------------------------------------------- *)

let MLT3E_SUM_COORDINATE = prove
 (`!(G:A group) (G':B group) (f:A->B) (c:num->A) (a:num->num) n i.
        abelian_group G /\ group_homomorphism (G,G') f /\ i < n /\
        (!j. j < n ==> c j IN group_carrier G) /\
        (!j. j < n /\ ~(j = i) ==> f (c j) = group_id G')
        ==> f (group_sum G {j | j < n} (\j. group_pow G (c j) (a j))) =
            group_pow G' (f (c i)) (a i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G ==> (f:A->B) x IN group_carrier G'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (f:A->B) (group_carrier G) SUBSET group_carrier G'` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->A) i IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x d. x IN group_carrier G
          ==> (f:A->B) (group_pow G x d) = group_pow G' (f x) d`
  ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `{j:num | j < n} = i INSERT ({j | j < n} DELETE i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_DELETE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G (i INSERT ({j | j < n} DELETE i))
      (\j. group_pow G ((c:num->A) j) (a j)) =
    group_mul G (group_pow G (c i) (a i))
      (group_sum G ({j | j < n} DELETE i) (\j. group_pow G (c j) (a j)))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
      lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_DELETE; FINITE_NUMSEG_LT;
                 IN_DELETE; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->B) (group_sum G ({j | j < n} DELETE i)
        (\j. group_pow G ((c:num->A) j) (a j))) = group_id G'`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[]
     (ISPEC `\y:A. (f:A->B) y = group_id G'` GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN
    REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->B) (group_mul G (group_pow G ((c:num->A) i) (a i))
       (group_sum G ({j | j < n} DELETE i) (\j. group_pow G (c j) (a j)))) =
    group_mul G' (f (group_pow G (c i) (a i)))
       (f (group_sum G ({j | j < n} DELETE i)
             (\j. group_pow G (c j) (a j))))`
  SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW; GROUP_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_MUL_RID THEN
  MATCH_MP_TAC GROUP_POW THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Let ph i (i < n) be homomorphisms of an abelian group G and c i elements  *)
(* of G such that ph i kills c j for j different from i, ph i (c i) has      *)
(* order e i, and every ph i x is a power of ph i (c i). Then, modulo the    *)
(* common kernel of the ph i, every c j ^ e j is trivial, every x is a       *)
(* product of powers c j ^ a j with a j < e j, and the exponents are unique. *)
(* ------------------------------------------------------------------------- *)

let MLT3E_PRODUCT_COORDINATES = prove
 (`!(G:A group) (G':num->B group) (ph:num->A->B) (c:num->A) (e:num->num) n.
        abelian_group G /\
        (!i. i < n ==> group_homomorphism (G,G' i) (ph i)) /\
        (!i. i < n ==> c i IN group_carrier G) /\
        (!i j. i < n /\ j < n /\ ~(j = i) ==> ph i (c j) = group_id (G' i)) /\
        (!i. i < n
             ==> group_pow (G' i) (ph i (c i)) (e i) = group_id (G' i)) /\
        (!i a a'. i < n /\ a < e i /\ a' < e i /\
                  group_pow (G' i) (ph i (c i)) a =
                  group_pow (G' i) (ph i (c i)) a'
                  ==> a = a') /\
        (!i x. i < n /\ x IN group_carrier G
               ==> ?a. a < e i /\
                       ph i x = group_pow (G' i) (ph i (c i)) a)
        ==> (!i j. i < n /\ j < n
                   ==> ph i (group_pow G (c j) (e j)) = group_id (G' i)) /\
            (!x. x IN group_carrier G
                 ==> ?a. (!j. j < n ==> a j < e j) /\
                         !i. i < n
                             ==> ph i (group_mul G x (group_inv G
                                   (group_sum G {j | j < n}
                                      (\j. group_pow G (c j) (a j))))) =
                                 group_id (G' i)) /\
            (!a a'. (!j. j < n ==> a j < e j /\ a' j < e j) /\
                    (!i. i < n
                         ==> ph i (group_mul G
                                (group_sum G {j | j < n}
                                   (\j. group_pow G (c j) (a j)))
                                (group_inv G
                                  (group_sum G {j | j < n}
                                     (\j. group_pow G (c j) (a' j))))) =
                             group_id (G' i))
                    ==> !j. j < n ==> a j = a' j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["ab"; "hom"; "cin"; "triv"; "pw"; "inj"; "sur"] (CONJUNCTS th)))
  THEN
  SUBGOAL_THEN
   `!i x. i < n /\ x IN group_carrier G
          ==> (ph:num->A->B) i x IN group_carrier (G' i)`
  (LABEL_TAC "phc") THENL
   [REPEAT STRIP_TAC THEN MLT3E_USE_AT "hom" [`i:num`] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x y. i < n /\ x IN group_carrier G /\ y IN group_carrier G
            ==> (ph:num->A->B) i (group_mul G x y) =
                group_mul (G' i) (ph i x) (ph i y)`
  (LABEL_TAC "phm") THENL
   [REPEAT STRIP_TAC THEN MLT3E_USE_AT "hom" [`i:num`] THEN
    REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i < n /\ x IN group_carrier G
          ==> (ph:num->A->B) i (group_inv G x) = group_inv (G' i) (ph i x)`
  (LABEL_TAC "phi") THENL
   [REPEAT STRIP_TAC THEN MLT3E_USE_AT "hom" [`i:num`] THEN
    REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x d. i < n /\ x IN group_carrier G
            ==> (ph:num->A->B) i (group_pow G x d) =
                group_pow (G' i) (ph i x) d`
  (LABEL_TAC "php") THENL
   [REPEAT STRIP_TAC THEN MLT3E_USE_AT "hom" [`i:num`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i (a:num->num). i < n
        ==> (ph:num->A->B) i
             (group_sum G {j | j < n} (\j. group_pow G (c j) (a j))) =
            group_pow (G' i) (ph i (c i)) (a i)`
  (LABEL_TAC "co") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLT3E_SUM_COORDINATE THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MLT3E_USE_AT "hom" [`i:num`] THEN DISCH_THEN ACCEPT_TAC;
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      MLT3E_USE_AT "triv" [`i:num`; `j:num`] THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:num->A) j IN group_carrier G` ASSUME_TAC THENL
     [MLT3E_USE_AT "cin" [`j:num`] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
    MLT3E_USE_AT "php" [`i:num`; `(c:num->A) j`; `(e:num->num) j`] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `j:num = i` THENL
     [UNDISCH_THEN `j:num = i` SUBST_ALL_TAC THEN
      MLT3E_USE_AT "pw" [`i:num`] THEN DISCH_THEN ACCEPT_TAC;
      MLT3E_USE_AT "triv" [`i:num`; `j:num`] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_POW_ID]];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. ?y. i < n
              ==> y < e i /\
                  (ph:num->A->B) i x = group_pow (G' i) (ph i (c i)) y`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      DISCH_TAC THEN MLT3E_USE_AT "sur" [`i:num`; `x:A`] THEN
      DISCH_THEN ACCEPT_TAC;
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->num` (LABEL_TAC "ch"))] THEN
    EXISTS_TAC `a:num->num` THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN MLT3E_USE_AT "ch" [`j:num`] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MLT3E_USE_AT "ch" [`i:num`] THEN STRIP_TAC THEN
    MLT3E_USE_AT "co" [`i:num`; `a:num->num`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:num->A) i IN group_carrier G` ASSUME_TAC THENL
     [MLT3E_USE_AT "cin" [`i:num`] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `sm = group_sum G {j | j < n} (\j. group_pow G ((c:num->A) j) (a j))` THEN
    SUBGOAL_THEN `group_inv G (sm:A) IN group_carrier G` ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN EXPAND_TAC "sm" THEN
      REWRITE_TAC[GROUP_SUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(sm:A) IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "sm" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
    MLT3E_USE_AT "phm" [`i:num`; `x:A`; `group_inv G (sm:A)`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MLT3E_USE_AT "phi" [`i:num`; `sm:A`] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL_RINV THEN
    MATCH_MP_TAC GROUP_POW THEN
    MLT3E_USE_AT "phc" [`i:num`; `(c:num->A) i`] THEN DISCH_THEN ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`a:num->num`; `a':num->num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bd") (LABEL_TAC "eq")) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MLT3E_USE_AT "bd" [`i:num`] THEN STRIP_TAC THEN
    USE_THEN "inj" (MP_TAC o SPECL
     [`i:num`; `(a:num->num) i`; `(a':num->num) i`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c:num->A) i IN group_carrier G` ASSUME_TAC THENL
     [MLT3E_USE_AT "cin" [`i:num`] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
    MLT3E_USE_AT "co" [`i:num`; `a:num->num`] THEN DISCH_TAC THEN
    MLT3E_USE_AT "co" [`i:num`; `a':num->num`] THEN DISCH_TAC THEN
    USE_THEN "eq" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `sm = group_sum G {j | j < n} (\j. group_pow G ((c:num->A) j) (a j))` THEN
    ABBREV_TAC
     `sm' = group_sum G {j | j < n}
              (\j. group_pow G ((c:num->A) j) (a' j))` THEN
    SUBGOAL_THEN
     `(sm:A) IN group_carrier G /\ (sm':A) IN group_carrier G /\
      group_inv G sm' IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC GROUP_INV) THEN
      MAP_EVERY EXPAND_TAC ["sm"; "sm'"] THEN REWRITE_TAC[GROUP_SUM];
      ALL_TAC] THEN
    MLT3E_USE_AT "phm" [`i:num`; `sm:A`; `group_inv G (sm':A)`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MLT3E_USE_AT "phi" [`i:num`; `sm':A`] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    MATCH_MP_TAC(REWRITE_RULE[group_div] GROUP_DIV_EQ_ID) THEN
    CONJ_TAC THEN MATCH_MP_TAC GROUP_POW THEN
    MLT3E_USE_AT "phc" [`i:num`; `(c:num->A) i`] THEN
    DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE UNITS MODULO THE LEVEL AND THEIR RESIDUES MODULO A PRIME OF THE       *)
(* LEVEL.                                                                    *)
(* ========================================================================= *)

let MLT3E_RING_MUL_UNIT_GROUP = prove
 (`!r:A ring. ring_mul r = group_mul (unit_group r)`,
  REWRITE_TAC[UNIT_GROUP]);;

(* Reduction modulo a divisor of the level is a homomorphism of the units. *)

let MLT3E_REM_HOMOMORPHISM = prove
 (`!L v. v divides L
         ==> group_homomorphism
              (unit_group(integer_mod_ring L),unit_group(integer_mod_ring v))
              (\u. u rem &v)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RINGS]);;

(* The group cohcarrier_tw_units in terms of the powers of the residues. *)

let MLT3E_TW_UNITS_POW = prove
 (`!p L (Q:num->bool) u.
        u IN cohcarrier_tw_units p L Q <=>
        u IN group_carrier(unit_group(integer_mod_ring L)) /\
        !v. v IN Q
            ==> ?c. coprime(c,p) /\
                    group_pow (unit_group(integer_mod_ring v)) (u rem &v) c =
                    group_id (unit_group(integer_mod_ring v))`,
  REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM; UNIT_GROUP_POW; UNIT_GROUP;
              INTEGER_MOD_RING_CLAUSES; INT_POW_REM; INT_REM_EQ]);;

(* The residue modulo q of the class modulo L of a number. *)

let MLT3E_CLASS_REM = prove
 (`!L q un x.
        q divides L /\ (&un == x) (mod &q) /\
        x IN ring_carrier(integer_mod_ring q)
        ==> (&un rem &L) rem &q = x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    GEN_REWRITE_RULE I [INTEGER_MOD_RING_CARRIER_REM_EQ]) THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  MP_TAC(ISPECL [`&q:int`; `&L:int`; `&un rem &L:int`; `&un:int`; `x:int`]
   (INTEGER_RULE
     `!q l y u x:int. q divides l /\ (y == u) (mod l) /\ (u == x) (mod q)
                      ==> (y == x) (mod q)`)) THEN
  ASM_REWRITE_TAC[GSYM num_divides; INT_REM_MOD_SELF]);;

(* ------------------------------------------------------------------------- *)
(* At a prime q of the level with q - 1 = p^k m, m prime to p: the units     *)
(* modulo q are a group of order p^k m, the reduction is multiplicative,     *)
(* and a class d d un of H gives (d d un)^m = 1 modulo q.                    *)
(* ------------------------------------------------------------------------- *)

let MLT3E_UNITS_PREP = prove
 (`!p L q k m un d.
        prime q /\ q divides L /\ q - 1 = p EXP k * m /\ coprime(p,m) /\
        d IN group_carrier(unit_group(integer_mod_ring L)) /\
        &un rem &L IN group_carrier(unit_group(integer_mod_ring L)) /\
        (?c. coprime(c,p) /\
             group_pow (unit_group(integer_mod_ring q))
               (group_mul (unit_group(integer_mod_ring L))
                  (group_mul (unit_group(integer_mod_ring L)) d d)
                  (&un rem &L) rem &q) c =
             group_id (unit_group(integer_mod_ring q)))
        ==> FINITE(group_carrier(unit_group(integer_mod_ring q))) /\
            CARD(group_carrier(unit_group(integer_mod_ring q))) =
            p EXP k * m /\
            ~(m = 0) /\
            (!x. x IN group_carrier(unit_group(integer_mod_ring L))
                 ==> x rem &q IN
                     group_carrier(unit_group(integer_mod_ring q))) /\
            (!x y. x IN group_carrier(unit_group(integer_mod_ring L)) /\
                   y IN group_carrier(unit_group(integer_mod_ring L))
                   ==> group_mul (unit_group(integer_mod_ring L)) x y rem &q =
                       group_mul (unit_group(integer_mod_ring q))
                         (x rem &q) (y rem &q)) /\
            group_pow (unit_group(integer_mod_ring q))
              (group_mul (unit_group(integer_mod_ring q))
                 (group_mul (unit_group(integer_mod_ring q))
                    (d rem &q) (d rem &q))
                 ((&un rem &L) rem &q)) m =
            group_id (unit_group(integer_mod_ring q))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `Gq = unit_group(integer_mod_ring q)` THEN
  ABBREV_TAC `UL = unit_group(integer_mod_ring L)` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `q:num` UNIT_GROUP_INTEGER_MOD_RING_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPEC `q:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `q - 1 = p EXP k * 0` THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `q:num`] MLT3E_REM_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul UL (group_mul UL d d) (&un rem &L) rem &q =
    group_mul Gq (group_mul Gq (d rem &q) (d rem &q)) ((&un rem &L) rem &q)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Gq:int group`;
    `group_mul Gq (group_mul Gq (d rem &q) (d rem &q)) ((&un rem &L) rem &q)`;
    `p:num`; `k:num`; `m:num`] MLT3E_GROUP_POW_PRIME_TO) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `c:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At the prime q of the class un: if un is gq modulo q, gq a generator of   *)
(* the units modulo q, and d d un lies in H at q, then for w = d and for     *)
(* w = d un the powers of (w rem q)^m with exponents below p^k are distinct  *)
(* and every (x rem q)^m is one of them.                                     *)
(* ------------------------------------------------------------------------- *)

let MLT3E_UNITS_AT_PRIME = prove
 (`!p L q k m gq un d w.
        prime p /\ prime q /\ q divides L /\
        q - 1 = p EXP k * m /\ coprime(p,m) /\
        gq IN group_carrier(unit_group(integer_mod_ring q)) /\
        (!z. z IN group_carrier(unit_group(integer_mod_ring q))
             ==> ?a. z = group_pow (unit_group(integer_mod_ring q)) gq a) /\
        (&un == gq) (mod &q) /\
        d IN group_carrier(unit_group(integer_mod_ring L)) /\
        &un rem &L IN group_carrier(unit_group(integer_mod_ring L)) /\
        (?c. coprime(c,p) /\
             group_pow (unit_group(integer_mod_ring q))
               (group_mul (unit_group(integer_mod_ring L))
                  (group_mul (unit_group(integer_mod_ring L)) d d)
                  (&un rem &L) rem &q) c =
             group_id (unit_group(integer_mod_ring q))) /\
        (w = d \/
         w = group_mul (unit_group(integer_mod_ring L)) d (&un rem &L))
        ==> (!a a'. a < p EXP k /\ a' < p EXP k /\
                    group_pow (unit_group(integer_mod_ring q))
                      (group_pow (unit_group(integer_mod_ring q))
                         (w rem &q) m) a =
                    group_pow (unit_group(integer_mod_ring q))
                      (group_pow (unit_group(integer_mod_ring q))
                         (w rem &q) m) a'
                    ==> a = a') /\
            (!x. x IN group_carrier(unit_group(integer_mod_ring L))
                 ==> ?a. a < p EXP k /\
                         group_pow (unit_group(integer_mod_ring q))
                           (x rem &q) m =
                         group_pow (unit_group(integer_mod_ring q))
                           (group_pow (unit_group(integer_mod_ring q))
                              (w rem &q) m) a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `L:num`; `q:num`; `k:num`; `m:num`; `un:num`;
                `d:int`] MLT3E_UNITS_PREP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&un rem &L) rem &q = gq`
  (fun th -> SUBST1_TAC th THEN ASSUME_TAC th) THENL
   [MATCH_MP_TAC MLT3E_CLASS_REM THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `gq IN group_carrier(unit_group(integer_mod_ring q))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `Gq = unit_group(integer_mod_ring q)` THEN
  ABBREV_TAC `UL = unit_group(integer_mod_ring L)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`Gq:int group`; `gq:int`; `p:num`; `k:num`; `m:num`;
                 `d rem &q:int`; `w rem &q:int`] MLT3E_CYCLIC_SQRT_CLASS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
   [REWRITE_TAC[];
    DISCH_THEN(fun th -> X_GEN_TAC `x:int` THEN DISCH_TAC THEN
                         MP_TAC(SPEC `x rem &q:int` th)) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At a prime q of the level at which un is 1: if d d un lies in H at q,     *)
(* then w = d and w = d un lie in the kernel of x |-> (x rem q)^m (p odd).   *)
(* ------------------------------------------------------------------------- *)

let MLT3E_UNITS_AWAY = prove
 (`!p L q k m un d w.
        prime p /\ ~(p = 2) /\ prime q /\ q divides L /\
        q - 1 = p EXP k * m /\ coprime(p,m) /\
        (&un:int == &1) (mod &q) /\
        d IN group_carrier(unit_group(integer_mod_ring L)) /\
        &un rem &L IN group_carrier(unit_group(integer_mod_ring L)) /\
        (?c. coprime(c,p) /\
             group_pow (unit_group(integer_mod_ring q))
               (group_mul (unit_group(integer_mod_ring L))
                  (group_mul (unit_group(integer_mod_ring L)) d d)
                  (&un rem &L) rem &q) c =
             group_id (unit_group(integer_mod_ring q))) /\
        (w = d \/
         w = group_mul (unit_group(integer_mod_ring L)) d (&un rem &L))
        ==> group_pow (unit_group(integer_mod_ring q)) (w rem &q) m =
            group_id (unit_group(integer_mod_ring q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `L:num`; `q:num`; `k:num`; `m:num`; `un:num`;
                `d:int`] MLT3E_UNITS_PREP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&un rem &L) rem &q = group_id(unit_group(integer_mod_ring q))`
  (fun th -> SUBST1_TAC th THEN ASSUME_TAC th) THENL
   [REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING_CLAUSES] THEN
    MATCH_MP_TAC MLT3E_CLASS_REM THEN
    ASM_REWRITE_TAC[INT_CONG_RREM; INTEGER_MOD_RING_CARRIER_REM];
    ALL_TAC] THEN
  ABBREV_TAC `Gq = unit_group(integer_mod_ring q)` THEN
  ABBREV_TAC `UL = unit_group(integer_mod_ring L)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `d rem &q IN group_carrier Gq` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow Gq (group_mul Gq (d rem &q) (d rem &q)) m = group_id Gq`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_pow Gq
        (group_mul Gq (group_mul Gq (d rem &q) (d rem &q)) (group_id Gq)) m =
      group_id Gq` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Gq:int group`; `d rem &q:int`; `p:num`; `k:num`; `m:num`]
    MLT3E_POW_SQUARE_TRIVIAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[GROUP_MUL_RID]);;

(* ========================================================================= *)
(* THE COORDINATES ON THE UNITS MODULO THE LEVEL.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two tactics of the proof of MLT3_UNITS (its labels and letters). For an   *)
(* index i with i < n among the assumptions, MLT3E_INDEX_TAC i assumes the   *)
(* facts on the prime en i: it lies in Q, is prime, divides L, en i - 1 =    *)
(* p^k mm i with mm i prime to p, and the units modulo en i are a finite     *)
(* group of order p^k mm i. MLT3E_AT_PRIME_TAC puts the conclusion of        *)
(* MLT3E_UNITS_AT_PRIME at the index i in front of the goal.                 *)
(* ------------------------------------------------------------------------- *)

let MLT3E_INDEX_TAC (i:term) : tactic =
  let q = mk_comb(`en:num->num`,i) in
  MLT3E_USE_AT "enq" [i] THEN DISCH_TAC THEN
  MLT3E_USE_AT "prq" [q] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MLT3E_USE_AT "ldv" [q] THEN DISCH_TAC THEN
  MLT3E_USE_AT "mm" [i] THEN STRIP_TAC THEN
  MP_TAC(SPEC q UNIT_GROUP_INTEGER_MOD_RING_PRIME) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THEN
  STRIP_TAC;;

let MLT3E_AT_PRIME_TAC : tactic =
  MLT3E_INDEX_TAC `i:num` THEN
  MLT3E_USE_AT "ein" [`i:num`] THEN DISCH_TAC THEN
  MLT3E_USE_AT "gen" [`(en:num->num) i`] THEN STRIP_TAC THEN
  MLT3E_USE_AT "sh" [`i:num`] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC ths THEN
    MP_TAC(SPEC `(en:num->num) i` (el 4 ths))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `L:num`; `(en:num->num) i`; `index p ((en:num->num) i - 1)`;
    `(mm:num->num) i`; `(gn:num->int) ((en:num->num) i)`; `(un:num->num) i`;
    `(dv:num->int) i`; `(c:num->int) i`] MLT3E_UNITS_AT_PRIME) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let MLT3_UNITS = prove
 (`!p N (Q:num->bool) (en:num->num) (gn:num->int) (c:num->int).
        prime p /\ ~(p = 2) /\ ~(N = 0) /\ FINITE Q /\
        (!q. q IN Q ==> prime q /\ ~(q divides N)) /\
        (!j. j < CARD Q ==> en j IN Q) /\
        (!v. v IN Q ==> ?j. j < CARD Q /\ en j = v) /\
        (!q. q IN Q
             ==> gn q IN group_carrier(unit_group(integer_mod_ring q)) /\
                 (!z. z IN group_carrier(unit_group(integer_mod_ring q))
                      ==> ?a. z = group_pow (unit_group(integer_mod_ring q))
                                    (gn q) a)) /\
        (!j. j < CARD Q
             ==> ?un d.
                   (un == 1) (mod (cohcarrier_tw_level N Q DIV en j)) /\
                   (&un == gn (en j)) (mod &(en j)) /\
                   d IN group_carrier
                         (unit_group(integer_mod_ring
                            (cohcarrier_tw_level N Q))) /\
                   ring_mul (integer_mod_ring (cohcarrier_tw_level N Q))
                     (ring_mul (integer_mod_ring (cohcarrier_tw_level N Q))
                        d d)
                     (&un rem &(cohcarrier_tw_level N Q)) IN
                   cohcarrier_tw_units p (cohcarrier_tw_level N Q) Q /\
                   (c j = d \/
                    c j =
                    ring_mul (integer_mod_ring (cohcarrier_tw_level N Q)) d
                      (&un rem &(cohcarrier_tw_level N Q))))
        ==> (!j. j < CARD Q
                 ==> c j IN
                     group_carrier
                      (unit_group(integer_mod_ring
                         (cohcarrier_tw_level N Q))) /\
                     group_pow
                      (unit_group(integer_mod_ring
                         (cohcarrier_tw_level N Q)))
                      (c j) (p EXP index p (en j - 1)) IN
                     cohcarrier_tw_units p (cohcarrier_tw_level N Q) Q) /\
            (!x. x IN
                 group_carrier
                  (unit_group(integer_mod_ring (cohcarrier_tw_level N Q)))
                 ==> ?a. (!j. j < CARD Q
                              ==> a j < p EXP index p (en j - 1)) /\
                         group_mul
                          (unit_group(integer_mod_ring
                             (cohcarrier_tw_level N Q))) x
                          (group_inv
                            (unit_group(integer_mod_ring
                               (cohcarrier_tw_level N Q)))
                            (group_sum
                              (unit_group(integer_mod_ring
                                 (cohcarrier_tw_level N Q)))
                              {j | j < CARD Q}
                              (\j. group_pow
                                    (unit_group(integer_mod_ring
                                       (cohcarrier_tw_level N Q)))
                                    (c j) (a j)))) IN
                         cohcarrier_tw_units p (cohcarrier_tw_level N Q) Q) /\
            (!a a'. (!j. j < CARD Q
                         ==> a j < p EXP index p (en j - 1) /\
                             a' j < p EXP index p (en j - 1)) /\
                    group_mul
                     (unit_group(integer_mod_ring
                        (cohcarrier_tw_level N Q)))
                     (group_sum
                       (unit_group(integer_mod_ring
                          (cohcarrier_tw_level N Q)))
                       {j | j < CARD Q}
                       (\j. group_pow
                             (unit_group(integer_mod_ring
                                (cohcarrier_tw_level N Q)))
                             (c j) (a j)))
                     (group_inv
                       (unit_group(integer_mod_ring
                          (cohcarrier_tw_level N Q)))
                       (group_sum
                         (unit_group(integer_mod_ring
                            (cohcarrier_tw_level N Q)))
                         {j | j < CARD Q}
                         (\j. group_pow
                               (unit_group(integer_mod_ring
                                  (cohcarrier_tw_level N Q)))
                               (c j) (a' j)))) IN
                    cohcarrier_tw_units p (cohcarrier_tw_level N Q) Q
                    ==> !j. j < CARD Q ==> a j = a' j)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `L = cohcarrier_tw_level N Q` THEN
  ABBREV_TAC `n = CARD(Q:num->bool)` THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["pp"; "p2"; "n0"; "fin"; "prq"; "enq"; "sur"; "gen"; "shape"]
          (CONJUNCTS th))) THEN
  (* the level: nonzero, divisible by the primes of Q *)
  SUBGOAL_THEN `~(L = 0) /\ (!q. q IN Q ==> q divides L)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ldv")) THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[cohcarrier_tw_level; MULT_EQ_0] THEN
    ASM_SIMP_TAC[NPRODUCT_EQ_0; I_THM] THEN CONJ_TAC THENL
     [USE_THEN "prq" (fun th -> MESON_TAC[th; PRIME_0]);
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN MATCH_MP_TAC DIVIDES_LMUL THEN
      MP_TAC(ISPECL [`I:num->num`; `Q:num->bool`; `q:num`]
        NPRODUCT_DELETE) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q q'. q IN Q /\ q' IN Q /\ ~(q = q') ==> q divides L DIV q'`
  (LABEL_TAC "ldiv") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COPRIME_DIVPROD THEN
    EXISTS_TAC `q':num` THEN
    MLT3E_USE_AT "ldv" [`q:num`] THEN DISCH_TAC THEN
    MLT3E_USE_AT "ldv" [`q':num`] THEN DISCH_TAC THEN
    MLT3E_USE_AT "prq" [`q:num`] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MLT3E_USE_AT "prq" [`q':num`] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `q' * L DIV q' = L` SUBST1_TAC THENL
       [MP_TAC(SPECL [`q':num`; `L:num`] DIVIDES_DIV_MULT) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[MULT_SYM];
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the enumeration is injective *)
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ ~(j = i) ==> ~((en:num->num) i = en j)`
  (LABEL_TAC "einj") THENL
   [MP_TAC(ISPECL [`{j:num | j < n}`; `Q:num->bool`; `en:num->num`]
      SURJECTIVE_IFF_INJECTIVE_GEN) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; SUBSET;
                    FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* the cofactors: en i - 1 = p^k mm i with mm i prime to p *)
  SUBGOAL_THEN
   `!i. ?m. i < n
            ==> (en:num->num) i - 1 = p EXP index p (en i - 1) * m /\
                coprime(p,m)`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN
    MLT3E_USE_AT "enq" [`i:num`] THEN DISCH_TAC THEN
    MLT3E_USE_AT "prq" [`(en:num->num) i`] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`(en:num->num) i - 1`; `p:num`]
      INDEX_DECOMPOSITION_PRIME) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
    SUBGOAL_THEN `~((en:num->num) i - 1 = 0)` (fun th -> REWRITE_TAC[th])
    THENL
     [MP_TAC(SPEC `(en:num->num) i` PRIME_GE_2) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm:num->num` (LABEL_TAC "mm"))] THEN
  (* the numbers un j and the classes dv j of the hypothesis, as functions *)
  USE_THEN "shape"
   (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `un:num->num` (X_CHOOSE_THEN `dv:num->int`
   (LABEL_TAC "sh" o
    REWRITE_RULE[MLT3E_RING_MUL_UNIT_GROUP; MLT3E_TW_UNITS_POW]))) THEN
  (* the classes of the un j and the c j are units *)
  SUBGOAL_THEN
   `!j. j < n
        ==> &((un:num->num) j) rem &L IN
            group_carrier(unit_group(integer_mod_ring L))`
  (LABEL_TAC "ein") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MLT3E_USE_AT "enq" [`j:num`] THEN DISCH_TAC THEN
    MLT3E_USE_AT "ldv" [`(en:num->num) j`] THEN DISCH_TAC THEN
    MLT3E_USE_AT "sh" [`j:num`] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    MLT3E_USE_AT "gen" [`(en:num->num) j`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                INTEGER_MOD_RING_CARRIER_REM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`&((un:num->num) j):int`; `&((un:num->num) j) rem &L:int`; `&L:int`;
      `&((en:num->num) j):int`; `&(L DIV (en:num->num) j):int`;
      `(gn:num->int) ((en:num->num) j)`]
     (INTEGER_RULE
       `!u r l q l' w:int.
            (r == u) (mod l) /\ l = q * l' /\ (u == &1) (mod l') /\
            (u == w) (mod q) /\ coprime(w,q)
            ==> coprime(r,l)`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[INT_REM_MOD_SELF; INT_OF_NUM_MUL; INT_OF_NUM_EQ;
                    GSYM num_congruent] THEN
    MP_TAC(SPECL [`(en:num->num) j`; `L:num`] DIVIDES_DIV_MULT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> (c:num->int) j IN group_carrier(unit_group(integer_mod_ring L))`
  (LABEL_TAC "cin") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MLT3E_USE_AT "ein" [`j:num`] THEN DISCH_TAC THEN
    MLT3E_USE_AT "sh" [`j:num`] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  (* the residues modulo the primes of Q; the group H as a common kernel *)
  SUBGOAL_THEN
   `!i x. i < n /\ x IN group_carrier(unit_group(integer_mod_ring L))
          ==> x rem &((en:num->num) i) IN
              group_carrier(unit_group(integer_mod_ring (en i)))`
  (LABEL_TAC "remc") THENL
   [REPEAT STRIP_TAC THEN MLT3E_INDEX_TAC `i:num` THEN
    MP_TAC(SPECL [`L:num`; `(en:num->num) i`] MLT3E_REM_HOMOMORPHISM) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(unit_group(integer_mod_ring L))
        ==> (x IN cohcarrier_tw_units p L Q <=>
             !i. i < n
                 ==> group_pow
                      (unit_group(integer_mod_ring ((en:num->num) i)))
                      (x rem &(en i)) ((mm:num->num) i) =
                     group_id (unit_group(integer_mod_ring (en i))))`
  (LABEL_TAC "inh") THENL
   [X_GEN_TAC `x:int` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[MLT3E_TW_UNITS_POW] THEN EQ_TAC THENL
     [DISCH_THEN(LABEL_TAC "hv") THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MLT3E_INDEX_TAC `i:num` THEN
      MLT3E_USE_AT "hv" [`(en:num->num) i`];
      DISCH_THEN(LABEL_TAC "hi") THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      MLT3E_USE_AT "sur" [`v:num`] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      MLT3E_INDEX_TAC `i:num` THEN
      MLT3E_USE_AT "hi" [`i:num`]] THEN
    MP_TAC(ISPECL
     [`unit_group(integer_mod_ring ((en:num->num) i))`;
      `x rem &((en:num->num) i)`; `p:num`;
      `index p ((en:num->num) i - 1)`; `(mm:num->num) i`]
     MLT3E_GROUP_POW_PRIME_TO) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN MLT3E_USE_AT "remc" [`i:num`; `x:int`] THEN
       DISCH_THEN ACCEPT_TAC;
       ALL_TAC]) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* the coordinates: the homomorphisms u |-> (u rem en i)^(mm i) *)
  MP_TAC(ISPECL
   [`unit_group(integer_mod_ring L)`;
    `\i:num. unit_group(integer_mod_ring ((en:num->num) i))`;
    `\(i:num) (u:int).
        group_pow (unit_group(integer_mod_ring ((en:num->num) i)))
          (u rem &(en i)) ((mm:num->num) i)`;
    `c:num->int`;
    `\i:num. p EXP index p ((en:num->num) i - 1)`;
    `n:num`] MLT3E_PRODUCT_COORDINATES) THEN
  BETA_TAC THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ABELIAN_UNIT_GROUP];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN MLT3E_INDEX_TAC `i:num` THEN
      MP_TAC(ISPECL
       [`unit_group(integer_mod_ring L)`;
        `unit_group(integer_mod_ring ((en:num->num) i))`;
        `unit_group(integer_mod_ring ((en:num->num) i))`;
        `\u:int. u rem &((en:num->num) i)`;
        `\x:int. group_pow (unit_group(integer_mod_ring ((en:num->num) i)))
                   x ((mm:num->num) i)`]
       GROUP_HOMOMORPHISM_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_UNIT_GROUP] THEN
      MATCH_MP_TAC MLT3E_REM_HOMOMORPHISM THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cin" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      MLT3E_INDEX_TAC `i:num` THEN
      MLT3E_USE_AT "enq" [`j:num`] THEN DISCH_TAC THEN
      MLT3E_USE_AT "ein" [`j:num`] THEN DISCH_TAC THEN
      MLT3E_USE_AT "einj" [`i:num`; `j:num`] THEN DISCH_TAC THEN
      MLT3E_USE_AT "ldiv" [`(en:num->num) i`; `(en:num->num) j`] THEN
      DISCH_TAC THEN
      MLT3E_USE_AT "sh" [`j:num`] THEN
      DISCH_THEN(fun th ->
        let ths = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC ths THEN
        MP_TAC(SPEC `(en:num->num) i` (el 4 ths))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      SUBGOAL_THEN `(&((un:num->num) j):int == &1) (mod &((en:num->num) i))`
      ASSUME_TAC THENL
       [REWRITE_TAC[GSYM num_congruent] THEN
        MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
        EXISTS_TAC `L DIV (en:num->num) j` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`p:num`; `L:num`; `(en:num->num) i`; `index p ((en:num->num) i - 1)`;
        `(mm:num->num) i`; `(un:num->num) j`; `(dv:num->int) j`;
        `(c:num->int) j`] MLT3E_UNITS_AWAY) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN MLT3E_INDEX_TAC `i:num` THEN
      MLT3E_USE_AT "cin" [`i:num`] THEN DISCH_TAC THEN
      MATCH_MP_TAC MLT3E_POW_COFACTOR_POW THEN ASM_REWRITE_TAC[] THEN
      MLT3E_USE_AT "remc" [`i:num`; `(c:num->int) i`] THEN
      DISCH_THEN ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < n` THEN ASM_REWRITE_TAC[] THEN
      MLT3E_AT_PRIME_TAC THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < n` THEN ASM_REWRITE_TAC[] THEN
      MLT3E_AT_PRIME_TAC THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let r1 = CONJUNCT1 th and r2 = CONJUNCT1(CONJUNCT2 th)
    and r3 = CONJUNCT2(CONJUNCT2 th) in
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MLT3E_USE_AT "cin" [`j:num`] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_POW] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`i:num`; `j:num`] r1) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:int` THEN DISCH_TAC THEN
      MP_TAC(SPEC `x:int` r2) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:num->num` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_SUM];
      MAP_EVERY X_GEN_TAC [`a:num->num`; `a':num->num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_SUM] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:num->num`; `a':num->num`] r3) THEN
      ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The interface and the parser's switch as they were.                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_t3_units_saved_interface;;
type_invention_error := ml_aut_t3_units_saved_tie;;
