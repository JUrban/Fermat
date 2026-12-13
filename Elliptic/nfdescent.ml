(* ========================================================================= *)
(* 2-descent for elliptic curves with full rational 2-torsion,               *)
(*                                                                           *)
(*     E: y^2 = (x - e1)(x - e2)(x - e3),                                    *)
(*                                                                           *)
(* over a field and over a number field. The descent map ec_full2_descent,   *)
(* P |-> (x - e1, x - e2) with the classical values at the points of         *)
(* order 2 (Silverman, AEC X.1.4), is a homomorphism into (f*/f*^2)^2        *)
(* (EC_FULL2_DESCENT_ADD) with kernel 2E(f) (EC_FULL2_DESCENT_KERNEL), in    *)
(* any characteristic other than 2. Over a number field k with e_i in O      *)
(* its values have even valuation at every prime not dividing                *)
(* 2 (e1 - e2)(e1 - e3)(e2 - e3) (NF_EC_FULL2_DESCENT_UNRAMIFIED), and it    *)
(* separates the cosets of 2E(k) (NF_EC_FULL2_DESCENT_INJECTIVE); with       *)
(* the count of the cosets of the squares in a finitely generated abelian    *)
(* group (GROUP_SQUARE_CLASSES_CARD: 2^rank times the number of elements     *)
(* of order dividing 2) this gives the rank bound                            *)
(* 2^(rank E(k) + 2) <= |K(S,2)|^2 (NF_EC_FULL2_RANK_BOUND).                 *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nftwist.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfdescent_iface = !the_interface;;
let ellport_nfdescent_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The curve y^2 = (x - e1)(x - e2)(x - e3) as a Weierstrass model.          *)

let ec_full2 = new_definition
 `ec_full2 (f:A ring) (e1,e2,e3) =
        (f,ring_0 f,ring_neg f (ring_add f e1 (ring_add f e2 e3)),ring_0 f,
         ring_add f (ring_mul f e1 e2)
                    (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3)),
         ring_neg f (ring_mul f e1 (ring_mul f e2 e3)))`;;

(* The 2-descent map, P |-> (x - e1, x - e2), with the values at the points  *)
(* of order 2 that make it a homomorphism into (f*/f*^2)^2 (Silverman, AEC   *)
(* X.1.4: the three coordinates x - e_i have a square product).              *)

let ec_full2_descent = define
 `(ec_full2_descent (f:A ring) (e1:A,e2:A,e3:A) (NONE:(A#A)option) =
        (ring_1 f,ring_1 f)) /\
  (ec_full2_descent f (e1,e2,e3) (SOME(x:A,y:A)) =
        if x = e1
        then (ring_mul f (ring_sub f e1 e2) (ring_sub f e1 e3),
              ring_sub f e1 e2)
        else if x = e2
        then (ring_sub f e2 e1,
              ring_mul f (ring_sub f e2 e1) (ring_sub f e2 e3))
        else (ring_sub f x e1,ring_sub f x e2))`;;

(* The primes of a number field dividing 2 (e1 - e2)(e1 - e3)(e2 - e3), and  *)
(* K(S,2): the classes modulo squares of the nonzero elements with even      *)
(* valuation at every nonzero prime outside S (as in ANT's K(S,m)).          *)

let nf_full2_bad = new_definition
 `nf_full2_bad (k:A ring) (e1,e2,e3) =
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_mul k (ring_of_num k 2)
               (ring_mul k (ring_sub k e1 e2)
                  (ring_mul k (ring_sub k e1 e3) (ring_sub k e2 e3))) IN P}`;;

let nf_ks2 = new_definition
 `nf_ks2 (k:A ring) S =
        {right_coset (unit_group k)
           {ring_pow k y 2 | y | y IN ring_carrier k /\ ~(y = ring_0 k)} x |
         x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
             !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(P IN S)
                 ==> &2 divides
                       dedekind_valuation (ring_of_integers k,k) I P x}`;;

(* ------------------------------------------------------------------------- *)
(* Finitely generated abelian groups modulo squares.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The squares form a (normal) subgroup of an abelian group.                 *)
(* ------------------------------------------------------------------------- *)

let FGQ_SQUARES_SUBGROUP = prove
 (`!G:A group.
        abelian_group G
        ==> {group_pow G y 2 | y | y IN group_carrier G} subgroup_of G /\
            {group_pow G y 2 | y | y IN group_carrier G} normal_subgroup_of G`,
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `\x:A. group_pow G x 2`]
    SUBGROUP_GROUP_IMAGE) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; group_image;
               SIMPLE_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Finite abelian groups: #(G/G^2) = #G[2] and the rank is 0.                *)
(* ------------------------------------------------------------------------- *)

let FGQ_CANCEL = prove
 (`!a b c d n:num. ~(c = 0) ==> b * d = n ==> a * c = n ==> b = c ==> a = d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `a * c = c * (d:num)` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
  ASM_REWRITE_TAC[EQ_MULT_RCANCEL]);;

let FGQ_FINITE = prove
 (`!G:A group.
        abelian_group G /\ FINITE(group_carrier G)
        ==> FINITE {right_coset G {group_pow G y 2 | y | y IN group_carrier G}
                      x | x | x IN group_carrier G} /\
            FINITE {x | x IN group_carrier G /\
                        group_pow G x 2 = group_id G} /\
            CARD {right_coset G {group_pow G y 2 | y | y IN group_carrier G}
                    x | x | x IN group_carrier G} =
            2 EXP (group_rank G) *
            CARD {x | x IN group_carrier G /\ group_pow G x 2 = group_id G}`,
  GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_RANK_FINITE; EXP; MULT_CLAUSES] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FGQ_SQUARES_SUBGROUP) THEN
  ABBREV_TAC `s = {group_pow G y 2 | y | y IN group_carrier (G:A group)}` THEN
  ABBREV_TAC
   `t = {x | x IN group_carrier G /\ group_pow G x 2 = group_id (G:A group)}`
  THEN SUBGOAL_THEN
   `group_kernel (G,G) (\x:A. group_pow G x 2) = t /\
    group_image (G,G) (\x:A. group_pow G x 2) = s`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
    REWRITE_TAC[group_kernel; group_image; SIMPLE_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABELIAN_GROUP_HOMOMORPHISM_POWERING) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `\x:A. group_pow G x 2`]
    FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `\x:A. group_pow G x 2`]
    NORMAL_SUBGROUP_GROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `FINITE(s:A->bool) /\ FINITE(t:A->bool)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; FINITE_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE] THEN
  MP_TAC(ISPECL [`quotient_group G (t:A->bool)`;
                 `subgroup_generated G (s:A->bool)`]
    ISOMORPHIC_GROUP_ORDER) THEN
  ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               QUOTIENT_GROUP] THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
  MP_TAC(ISPECL [`G:A group`; `t:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
  ASM_REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FGQ_CANCEL THEN
  ASM_SIMP_TAC[CARD_EQ_0] THEN ASM_MESON_TAC[SUBGROUP_OF_IMP_NONEMPTY]);;

(* ------------------------------------------------------------------------- *)
(* The integers: rank 1, two cosets of 2Z, no elements of order 2.           *)
(* ------------------------------------------------------------------------- *)

let FGQ_INTEGER_RANK = prove
 (`group_rank integer_group = 1`,
  MATCH_MP_TAC GROUP_RANK_EQ_1 THEN
  REWRITE_TAC[INTEGER_GROUP; IN_UNIV; GROUP_POW_INTEGER_GROUP] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `&1:int` THEN REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `P:num->int` THEN
  REWRITE_TAC[group_independent; INTEGER_GROUP; IN_UNIV; NOT_FORALL_THM;
              NOT_IMP] THEN
  REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; group_lincomb; INTEGER_GROUP;
              GROUP_ZPOW_INTEGER_GROUP] THEN
  ASM_CASES_TAC `(P:num->int) 0 = &0` THENL
   [EXISTS_TAC `\i:num. if i = 0 then &1:int else &0` THEN
    ASM_REWRITE_TAC[NOT_SUC] THEN CONJ_TAC THENL
     [INT_ARITH_TAC;
      EXISTS_TAC `0` THEN REWRITE_TAC[LT_0; INT_OF_NUM_EQ; ARITH_EQ]];
    EXISTS_TAC `\i:num. if i = 0 then (P:num->int)(SUC 0) else --(P 0)` THEN
    ASM_REWRITE_TAC[NOT_SUC] THEN CONJ_TAC THENL
     [INT_ARITH_TAC;
      EXISTS_TAC `SUC 0` THEN REWRITE_TAC[LT_SUC; LT_0; NOT_SUC] THEN
      ASM_REWRITE_TAC[INT_NEG_EQ_0]]]);;

let FGQ_INT_PARITY = prove
 (`!x:int. &2 divides x \/ &2 divides (x - &1)`,
  GEN_TAC THEN MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; int_divides] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `x:int` INT_REM_2_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [DISJ1_TAC; DISJ2_TAC] THEN EXISTS_TAC `x div &2` THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let FGQ_INTEGER = prove
 (`FINITE {right_coset integer_group
            {group_pow integer_group y 2 |
             y | y IN group_carrier integer_group}
            x | x | x IN group_carrier integer_group} /\
   FINITE {x | x IN group_carrier integer_group /\
               group_pow integer_group x 2 = group_id integer_group} /\
   CARD {right_coset integer_group
          {group_pow integer_group y 2 |
           y | y IN group_carrier integer_group}
          x | x | x IN group_carrier integer_group} =
   2 EXP (group_rank integer_group) *
   CARD {x | x IN group_carrier integer_group /\
             group_pow integer_group x 2 = group_id integer_group}`,
  REWRITE_TAC[FGQ_INTEGER_RANK; EXP_1] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier integer_group /\
         group_pow integer_group x 2 = group_id integer_group} = {&0}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INTEGER_GROUP; IN_UNIV;
                GROUP_POW_INTEGER_GROUP] THEN INT_ARITH_TAC;
    REWRITE_TAC[FINITE_SING; CARD_SING; MULT_CLAUSES]] THEN
  MP_TAC(MATCH_MP FGQ_SQUARES_SUBGROUP ABELIAN_INTEGER_GROUP) THEN
  ABBREV_TAC
   `s = {group_pow integer_group y 2 | y | y IN group_carrier integer_group}`
  THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. right_coset integer_group s x = right_coset integer_group s y <=>
          &2 divides (x - y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`integer_group`; `s:int->bool`; `x:int`; `y:int`]
      RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[INTEGER_GROUP; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "s" THEN
    REWRITE_TAC[group_div; INTEGER_GROUP; IN_UNIV; IN_ELIM_THM;
                GROUP_POW_INTEGER_GROUP; int_divides; INT_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{right_coset integer_group s x | x IN group_carrier integer_group} =
    {right_coset integer_group s (&0), right_coset integer_group s (&1)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY;
                INTEGER_GROUP; IN_UNIV] THEN
    X_GEN_TAC `c:int->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:int` SUBST1_TAC) THEN
      ASM_REWRITE_TAC[INT_SUB_RZERO; FGQ_INT_PARITY];
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN MESON_TAC[]];
    ALL_TAC] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV);;

let FGQ_INTEGER_MOD = prove
 (`!d. FINITE {right_coset (integer_mod_group d)
                {group_pow (integer_mod_group d) y 2 |
                 y | y IN group_carrier (integer_mod_group d)}
                x | x | x IN group_carrier (integer_mod_group d)} /\
       FINITE {x | x IN group_carrier (integer_mod_group d) /\
                   group_pow (integer_mod_group d) x 2 =
                   group_id (integer_mod_group d)} /\
       CARD {right_coset (integer_mod_group d)
              {group_pow (integer_mod_group d) y 2 |
               y | y IN group_carrier (integer_mod_group d)}
              x | x | x IN group_carrier (integer_mod_group d)} =
       2 EXP (group_rank (integer_mod_group d)) *
       CARD {x | x IN group_carrier (integer_mod_group d) /\
                 group_pow (integer_mod_group d) x 2 =
                 group_id (integer_mod_group d)}`,
  GEN_TAC THEN ASM_CASES_TAC `(d:num) = 0` THEN
  ASM_REWRITE_TAC[INTEGER_MOD_GROUP_TRIVIAL; FGQ_INTEGER] THEN
  MATCH_MP_TAC FGQ_FINITE THEN
  ASM_REWRITE_TAC[ABELIAN_INTEGER_MOD_GROUP; FINITE_INTEGER_MOD_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Invariance under isomorphism.                                             *)
(* ------------------------------------------------------------------------- *)

let FGQ_ISOMORPHISM_TORSION = prove
 (`!G H (f:A->B) n.
        group_isomorphism (G,H) f
        ==> {x | x IN group_carrier H /\ group_pow H x n = group_id H} =
            IMAGE f
             {x | x IN group_carrier G /\ group_pow G x n = group_id G}`,
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (LABEL_TAC "inj"))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  FIRST_ASSUM(LABEL_TAC "pow" o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)
      MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXISTS_TAC `x:A` THEN
    ASM_REWRITE_TAC[] THEN REMOVE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID];
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "pow" (MP_TAC o SPECL [`x:A`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

let FGQ_EPIMORPHISM_POWERS = prove
 (`!G H (f:A->B) n.
        group_epimorphism (G,H) f
        ==> IMAGE f {group_pow G y n | y | y IN group_carrier G} =
            {group_pow H y n | y | y IN group_carrier H}`,
  REWRITE_TAC[group_epimorphism] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[o_THM; MATCH_MP GROUP_HOMOMORPHISM_POW th]));;

let FGQ_ISOMORPHIC = prove
 (`!(G:A group) (H:B group).
        G isomorphic_group H /\ abelian_group G /\
        FINITE {right_coset G {group_pow G y 2 | y | y IN group_carrier G}
                  x | x | x IN group_carrier G} /\
        FINITE {x | x IN group_carrier G /\ group_pow G x 2 = group_id G} /\
        CARD {right_coset G {group_pow G y 2 | y | y IN group_carrier G}
                x | x | x IN group_carrier G} =
        2 EXP (group_rank G) *
        CARD {x | x IN group_carrier G /\ group_pow G x 2 = group_id G}
        ==> FINITE {right_coset H {group_pow H y 2 | y | y IN group_carrier H}
                      x | x | x IN group_carrier H} /\
            FINITE {x | x IN group_carrier H /\
                        group_pow H x 2 = group_id H} /\
            CARD {right_coset H {group_pow H y 2 | y | y IN group_carrier H}
                    x | x | x IN group_carrier H} =
            2 EXP (group_rank H) *
            CARD {x | x IN group_carrier H /\ group_pow H x 2 = group_id H}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP GROUP_RANK_ISOMORPHIC) THEN
  SUBGOAL_THEN `abelian_group (H:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ISOMORPHIC_GROUP_ABELIANNESS]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `f:A->B` o REWRITE_RULE[isomorphic_group]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FGQ_ISOMORPHISM_TORSION th]) THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (f:A->B)
       {x | x IN group_carrier G /\ group_pow G x 2 = group_id G}) /\
    CARD(IMAGE (f:A->B)
       {x | x IN group_carrier G /\ group_pow G x 2 = group_id G}) =
    CARD {x | x IN group_carrier G /\ group_pow G x 2 = group_id G}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `f:A->B`;
                 `{group_pow G y 2 | y | y IN group_carrier (G:A group)}`;
                 `{group_pow H y 2 | y | y IN group_carrier (H:B group)}`]
    FIRST_GROUP_ISOMORPHISM_THEOREM_GEN_ALT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM; FGQ_EPIMORPHISM_POWERS;
                 FGQ_SQUARES_SUBGROUP] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [GROUP_MONOMORPHISM] o
      MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SING_SUBSET] THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_SIMP_TAC[FGQ_SQUARES_SUBGROUP];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_group G {group_pow G y 2 | y | y IN group_carrier (G:A group)}`;
    `quotient_group H {group_pow H y 2 | y | y IN group_carrier (H:B group)}`]
   ISOMORPHIC_GROUP_FINITENESS) THEN
  MP_TAC(ISPECL
   [`quotient_group G {group_pow G y 2 | y | y IN group_carrier (G:A group)}`;
    `quotient_group H {group_pow H y 2 | y | y IN group_carrier (H:B group)}`]
   ISOMORPHIC_GROUP_ORDER) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; FGQ_SQUARES_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* Direct products: ranks add, cosets and 2-torsion multiply.                *)
(* ------------------------------------------------------------------------- *)

let FGQ_RANK_PROD = prove
 (`!(G:A group) (H:B group).
        abelian_group G /\ finitely_generated_group G /\
        abelian_group H /\ finitely_generated_group H
        ==> group_rank(prod_group G H) = group_rank G + group_rank H`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`prod_group (G:A group) (H:B group)`;
                 `group_carrier (G:A group) CROSS {group_id (H:B group)}`;
                 `{group_id (G:A group)} CROSS group_carrier (H:B group)`]
    GROUP_RANK_SETMUL) THEN
  ASM_REWRITE_TAC[ABELIAN_PROD_GROUP; FINITELY_GENERATED_PROD_GROUP;
                  CROSS_SUBGROUP_OF_PROD_GROUP; CARRIER_SUBGROUP_OF;
                  TRIVIAL_SUBGROUP_OF; GROUP_SETMUL_PROD_GROUP] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{(group_id G:A,group_id H:B)}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_INTER; IN_CROSS; IN_SING;
                FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[GROUP_SETMUL_RID; GROUP_SETMUL_LID; SUBSET_REFL] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 PROD_GROUP)] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  SIMP_TAC[GSYM PROD_GROUP_SUBGROUP_GENERATED; CARRIER_SUBGROUP_OF;
           TRIVIAL_SUBGROUP_OF] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN BINOP_TAC THEN
  MATCH_MP_TAC GROUP_RANK_ISOMORPHIC THEN
  SIMP_TAC[ISOMORPHIC_PROD_TRIVIAL_GROUP;
           TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL; SUBSET_REFL]);;

let FGQ_PROD_POWERS = prove
 (`!(G:A group) (H:B group) n.
        {group_pow (prod_group G H) y n |
         y | y IN group_carrier(prod_group G H)} =
        {group_pow G y n | y | y IN group_carrier G} CROSS
        {group_pow H y n | y | y IN group_carrier H}`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
              EXISTS_PAIR_THM; PROD_GROUP] THEN
  SMT_TAC[GROUP_POW_PROD_GROUP; PAIR_EQ]);;

let FGQ_PROD_TORSION = prove
 (`!(G:A group) (H:B group) n.
        {x | x IN group_carrier(prod_group G H) /\
             group_pow (prod_group G H) x n = group_id(prod_group G H)} =
        {x | x IN group_carrier G /\ group_pow G x n = group_id G} CROSS
        {x | x IN group_carrier H /\ group_pow H x n = group_id H}`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
              PROD_GROUP] THEN
  SMT_TAC[GROUP_POW_PROD_GROUP; PAIR_EQ]);;

let FGQ_PROD = prove
 (`!(G:A group) (H:B group).
        abelian_group G /\ finitely_generated_group G /\
        FINITE {right_coset G {group_pow G y 2 | y | y IN group_carrier G}
                  x | x | x IN group_carrier G} /\
        FINITE {x | x IN group_carrier G /\ group_pow G x 2 = group_id G} /\
        CARD {right_coset G {group_pow G y 2 | y | y IN group_carrier G}
                x | x | x IN group_carrier G} =
        2 EXP (group_rank G) *
        CARD {x | x IN group_carrier G /\ group_pow G x 2 = group_id G} /\
        abelian_group H /\ finitely_generated_group H /\
        FINITE {right_coset H {group_pow H y 2 | y | y IN group_carrier H}
                  x | x | x IN group_carrier H} /\
        FINITE {x | x IN group_carrier H /\ group_pow H x 2 = group_id H} /\
        CARD {right_coset H {group_pow H y 2 | y | y IN group_carrier H}
                x | x | x IN group_carrier H} =
        2 EXP (group_rank H) *
        CARD {x | x IN group_carrier H /\ group_pow H x 2 = group_id H}
        ==> FINITE {right_coset (prod_group G H)
                     {group_pow (prod_group G H) y 2 |
                      y | y IN group_carrier (prod_group G H)}
                      x | x | x IN group_carrier (prod_group G H)} /\
            FINITE {x | x IN group_carrier (prod_group G H) /\
                        group_pow (prod_group G H) x 2 =
                        group_id (prod_group G H)} /\
            CARD {right_coset (prod_group G H)
                   {group_pow (prod_group G H) y 2 |
                    y | y IN group_carrier (prod_group G H)}
                    x | x | x IN group_carrier (prod_group G H)} =
            2 EXP (group_rank (prod_group G H)) *
            CARD {x | x IN group_carrier (prod_group G H) /\
                      group_pow (prod_group G H) x 2 =
                      group_id (prod_group G H)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FGQ_RANK_PROD; FGQ_PROD_POWERS; FGQ_PROD_TORSION;
               FINITE_CROSS; CARD_CROSS] THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`;
                 `{group_pow G y 2 | y | y IN group_carrier (G:A group)}`;
                 `{group_pow H y 2 | y | y IN group_carrier (H:B group)}`]
    ISOMORPHIC_QUOTIENT_PROD_GROUP) THEN
  ASM_SIMP_TAC[FGQ_SQUARES_SUBGROUP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`quotient_group (prod_group G H)
      ({group_pow G y 2 | y | y IN group_carrier (G:A group)} CROSS
       {group_pow H y 2 | y | y IN group_carrier (H:B group)})`;
    `prod_group
      (quotient_group G
         {group_pow G y 2 | y | y IN group_carrier (G:A group)})
      (quotient_group H
         {group_pow H y 2 | y | y IN group_carrier (H:B group)})`]
   ISOMORPHIC_GROUP_FINITENESS) THEN
  MP_TAC(ISPECL
   [`quotient_group (prod_group G H)
      ({group_pow G y 2 | y | y IN group_carrier (G:A group)} CROSS
       {group_pow H y 2 | y | y IN group_carrier (H:B group)})`;
    `prod_group
      (quotient_group G
         {group_pow G y 2 | y | y IN group_carrier (G:A group)})
      (quotient_group H
         {group_pow H y 2 | y | y IN group_carrier (H:B group)})`]
   ISOMORPHIC_GROUP_ORDER) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; PROD_GROUP; FGQ_SQUARES_SUBGROUP;
               CROSS_NORMAL_SUBGROUP_OF_PROD_GROUP; FINITE_CROSS;
               CARD_CROSS] THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[EXP_ADD; MULT_AC]);;

let FGQ_PRODUCT = prove
 (`!(f:K->A group) k.
        FINITE k /\
        (!i. i IN k
             ==> abelian_group (f i) /\ finitely_generated_group (f i) /\
                 FINITE {right_coset (f i)
                          {group_pow (f i) y 2 | y | y IN group_carrier (f i)}
                          x | x | x IN group_carrier (f i)} /\
                 FINITE {x | x IN group_carrier (f i) /\
                             group_pow (f i) x 2 = group_id (f i)} /\
                 CARD {right_coset (f i)
                        {group_pow (f i) y 2 | y | y IN group_carrier (f i)}
                        x | x | x IN group_carrier (f i)} =
                 2 EXP (group_rank (f i)) *
                 CARD {x | x IN group_carrier (f i) /\
                           group_pow (f i) x 2 = group_id (f i)})
        ==> abelian_group (product_group k f) /\
            finitely_generated_group (product_group k f) /\
            FINITE {right_coset (product_group k f)
                     {group_pow (product_group k f) y 2 |
                      y | y IN group_carrier (product_group k f)}
                     x | x | x IN group_carrier (product_group k f)} /\
            FINITE {x | x IN group_carrier (product_group k f) /\
                        group_pow (product_group k f) x 2 =
                        group_id (product_group k f)} /\
            CARD {right_coset (product_group k f)
                   {group_pow (product_group k f) y 2 |
                    y | y IN group_carrier (product_group k f)}
                   x | x | x IN group_carrier (product_group k f)} =
            2 EXP (group_rank (product_group k f)) *
            CARD {x | x IN group_carrier (product_group k f) /\
                      group_pow (product_group k f) x 2 =
                      group_id (product_group k f)}`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN `trivial_group(product_group {} (f:K->A group))`
    ASSUME_TAC THENL
     [REWRITE_TAC[TRIVIAL_PRODUCT_GROUP; NOT_IN_EMPTY]; ALL_TAC] THEN
    ASM_SIMP_TAC[TRIVIAL_IMP_ABELIAN_GROUP;
                 TRIVIAL_IMP_FINITELY_GENERATED_GROUP] THEN
    MATCH_MP_TAC FGQ_FINITE THEN
    ASM_SIMP_TAC[TRIVIAL_IMP_ABELIAN_GROUP; TRIVIAL_IMP_FINITE_GROUP];
    ALL_TAC] THEN
  X_GEN_TAC `j:K` THEN X_GEN_TAC `s:K->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(f:K->A group) j`; `product_group s (f:K->A group)`]
    FGQ_PROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:K->A group`; `j:K`; `s:K->bool`]
    ISOMORPHIC_PRODUCT_GROUP_INSERT) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP ISOMORPHIC_GROUP_ABELIANNESS
    th); GSYM(MATCH_MP ISOMORPHIC_GROUP_FINITE_GENERATION th)]) THEN
  ASM_REWRITE_TAC[ABELIAN_PROD_GROUP; FINITELY_GENERATED_PROD_GROUP] THEN
  MP_TAC(ISPECL [`prod_group ((f:K->A group) j) (product_group s f)`;
                 `product_group (j INSERT s) (f:K->A group)`]
    FGQ_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[ABELIAN_PROD_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The main result.                                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_SQUARE_CLASSES_CARD = prove
 (`!G:A group.
        abelian_group G /\ finitely_generated_group G
        ==> FINITE {right_coset G {group_pow G y 2 | y | y IN group_carrier G}
                      x | x | x IN group_carrier G} /\
            FINITE {x | x IN group_carrier G /\
                        group_pow G x 2 = group_id G} /\
            CARD {right_coset G {group_pow G y 2 | y | y IN group_carrier G}
                    x | x | x IN group_carrier G} =
            2 EXP (group_rank G) *
            CARD {x | x IN group_carrier G /\ group_pow G x 2 = group_id G}`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `G:A group`
    FINITELY_GENERATED_ABELIAN_GROUP_AS_PRODUCT_OF_INTEGER_MOD_GROUPS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:num->num`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\i:num. integer_mod_group (d i)`; `1..n`] FGQ_PRODUCT) THEN
  REWRITE_TAC[FINITE_NUMSEG; ABELIAN_INTEGER_MOD_GROUP; FGQ_INTEGER_MOD] THEN
  SIMP_TAC[CYCLIC_IMP_FINITELY_GENERATED_GROUP;
           CYCLIC_GROUP_INTEGER_MOD_GROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`product_group (1..n) (\i. integer_mod_group (d i))`;
                 `G:A group`] FGQ_ISOMORPHIC) THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The descent map over a field: the points of order 2, the homomorphism     *)
(* property modulo squares and the kernel.                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The model.                                                                *)
(* ------------------------------------------------------------------------- *)

let EC_FULL2_DISC = prove
 (`!f e1 e2 e3:A.
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f
        ==> ec_disc(ec_full2 f (e1,e2,e3)) =
            ring_mul f (ring_of_num f 16)
              (ring_pow f (ring_mul f (ring_sub f e1 e2)
                             (ring_mul f (ring_sub f e1 e3)
                                         (ring_sub f e2 e3))) 2)`,
  REWRITE_TAC[ec_full2; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_TAC);;

let EC_FULL2_CURVE = prove
 (`!f e1 e2 e3 x y:A.
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f
        ==> (ec_curve(ec_full2 f (e1,e2,e3)) (SOME(x,y)) <=>
             x IN ring_carrier f /\ y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_mul f (ring_sub f x e1)
               (ring_mul f (ring_sub f x e2) (ring_sub f x e3)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_full2; ec_curve] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
  BINOP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The group and its points of order 2.                                      *)
(* ------------------------------------------------------------------------- *)

let FFD_DISC_NZ = INTEGRAL_DOMAIN_RULE
 `!f e1 e2 e3 w:A.
        integral_domain f /\ ~(w = ring_0 f) /\ w IN ring_carrier f /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> ~(ring_mul f (ring_pow f w 4)
                (ring_pow f (ring_mul f (ring_sub f e1 e2)
                               (ring_mul f (ring_sub f e1 e3)
                                           (ring_sub f e2 e3))) 2) =
              ring_0 f)`;;

let FFD_GROUP = prove
 (`!f e1 e2 e3:A.
        field f /\ ~(ring_char f = 2) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> group_carrier(ec_group(ec_full2 f (e1,e2,e3))) =
            ec_curve(ec_full2 f (e1,e2,e3)) /\
            group_id(ec_group(ec_full2 f (e1,e2,e3))) = NONE /\
            group_mul(ec_group(ec_full2 f (e1,e2,e3))) =
            ec_add(ec_full2 f (e1,e2,e3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_disc(ec_full2 f (e1,e2,e3)) = ring_0 (f:A ring))`
  MP_TAC THENL
   [ASM_SIMP_TAC[EC_FULL2_DISC] THEN
    SUBGOAL_THEN `ring_of_num f 16 = ring_pow f (ring_of_num f 2) 4:A`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FFD_DISC_NZ THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; FIELD_TWO_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[ec_full2] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_0 f:A`;
    `ring_neg f (ring_add f e1 (ring_add f e2 e3)):A`; `ring_0 f:A`;
    `ring_add f (ring_mul f e1 e2)
       (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3)):A`;
    `ring_neg f (ring_mul f e1 (ring_mul f e2 e3)):A`]
   EC_GROUP_NONSINGULAR) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_0 f:A`;
    `ring_neg f (ring_add f e1 (ring_add f e2 e3)):A`; `ring_0 f:A`;
    `ring_add f (ring_mul f e1 e2)
       (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3)):A`;
    `ring_neg f (ring_mul f e1 (ring_mul f e2 e3)):A`]
   EC_GROUP) THEN
  ASM_SIMP_TAC[ec_nonsingular; RING_0; RING_NEG; RING_ADD; RING_MUL]);;

let FFD_ADD_EQ_NONE = prove
 (`!f e1 e2 e3 x1 y1 x2 y2:A.
        ec_add(ec_full2 f (e1,e2,e3)) (SOME(x1,y1)) (SOME(x2,y2)) = NONE <=>
        x1 = x2 /\
        ring_add f y1
         (ring_add f y2 (ring_add f (ring_mul f (ring_0 f) x2) (ring_0 f))) =
        ring_0 f`,
  REWRITE_TAC[ec_full2; EC_ADD_EQ_NONE]);;

let FFD_TWO_TORSION_LEMMA = INTEGRAL_DOMAIN_RULE
 `!f e1 e2 e3 x y:A.
        integral_domain f /\ ~(ring_of_num f 2 = ring_0 f) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> (ring_pow f y 2 =
             ring_mul f (ring_sub f x e1)
               (ring_mul f (ring_sub f x e2) (ring_sub f x e3)) /\
             ring_add f y
              (ring_add f y
                 (ring_add f (ring_mul f (ring_0 f) x) (ring_0 f))) =
             ring_0 f <=>
             x = e1 /\ y = ring_0 f \/ x = e2 /\ y = ring_0 f \/
             x = e3 /\ y = ring_0 f)`;;

let EC_FULL2_TWO_TORSION = prove
 (`!f e1 e2 e3:A.
        field f /\ ~(ring_char f = 2) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> {p | p IN group_carrier(ec_group(ec_full2 f (e1,e2,e3))) /\
                 group_pow (ec_group(ec_full2 f (e1,e2,e3))) p 2 =
                 group_id (ec_group(ec_full2 f (e1,e2,e3)))} =
            {NONE, SOME(e1,ring_0 f), SOME(e2,ring_0 f), SOME(e3,ring_0 f)} /\
            CARD {p | p IN group_carrier(ec_group(ec_full2 f (e1,e2,e3))) /\
                      group_pow (ec_group(ec_full2 f (e1,e2,e3))) p 2 =
                      group_id (ec_group(ec_full2 f (e1,e2,e3)))} = 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num f 2:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_TWO_NZ]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!s t:(A#A)option->bool. s = t /\ CARD t = 4 ==> s = t /\ CARD s = 4`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                    PAIR_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV] THEN
  MP_TAC(SPEC_ALL FFD_GROUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. group_pow (ec_group(ec_full2 f (e1,e2,e3))) p 2 =
        ec_add (ec_full2 f (e1,e2,e3)) p (p:(A#A)option)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_pow] THEN
    REWRITE_TAC[ec_full2; ec_add];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  REWRITE_TAC[IN; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_full2; ec_curve; ec_add]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_SIMP_TAC[EC_FULL2_CURVE; FFD_ADD_EQ_NONE; option_DISTINCT; option_INJ;
               PAIR_EQ] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier f` THEN
  ASM_CASES_TAC `(y:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC FFD_TWO_TORSION_LEMMA THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_MESON_TAC[RING_0];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The values of the descent map.                                            *)
(* ------------------------------------------------------------------------- *)

let FFD_DESCENT_COORDS = prove
 (`!f e1 e2 e3 x y:A.
        ~(e1 = e2)
        ==> FST(ec_full2_descent f (e1,e2,e3) (SOME(x,y))) =
            (if x = e1 then ring_mul f (ring_sub f e1 e2) (ring_sub f e1 e3)
             else ring_sub f x e1) /\
            SND(ec_full2_descent f (e1,e2,e3) (SOME(x,y))) =
            (if x = e2 then ring_mul f (ring_sub f e2 e1) (ring_sub f e2 e3)
             else ring_sub f x e2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_full2_descent] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let EC_FULL2_DESCENT_NONZERO = prove
 (`!f e1 e2 e3:A p.
        field f /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 f (e1,e2,e3)) p
        ==> FST(ec_full2_descent f (e1,e2,e3) p) IN ring_carrier f /\
            SND(ec_full2_descent f (e1,e2,e3) p) IN ring_carrier f /\
            ~(FST(ec_full2_descent f (e1,e2,e3) p) = ring_0 f) /\
            ~(SND(ec_full2_descent f (e1,e2,e3) p) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_curve(ec_full2 f (e1,e2,e3)) (p:(A#A)option)` THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_full2_descent] THEN
  ASM_SIMP_TAC[EC_FULL2_CURVE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB_EQ_0] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The descent map is a homomorphism modulo squares.                         *)
(* ------------------------------------------------------------------------- *)

let FFD_SQUARE_CASES = prove
 (`!r u:A.
        u IN ring_carrier r
        ==> (?z. z IN ring_carrier r /\
                 ring_mul r (ring_mul r (ring_1 r) (ring_1 r)) (ring_1 r) =
                 ring_pow r z 2) /\
            (?z. z IN ring_carrier r /\
                 ring_mul r (ring_mul r u (ring_1 r)) u = ring_pow r z 2) /\
            (?z. z IN ring_carrier r /\
                 ring_mul r (ring_mul r u u) (ring_1 r) = ring_pow r z 2) /\
            (?z. z IN ring_carrier r /\
                 ring_mul r (ring_mul r (ring_1 r) u) u = ring_pow r z 2)`,
  REPEAT STRIP_TAC THENL
   [EXISTS_TAC `ring_1 r:A`; EXISTS_TAC `u:A`; EXISTS_TAC `u:A`;
    EXISTS_TAC `u:A`] THEN
  ASM_REWRITE_TAC[RING_1] THEN RING_TAC);;

let FFD_ADD_CORE = prove
 (`!f t e x1 x2 x3 z0 l:A.
        integral_domain f /\
        t IN ring_carrier f /\ e IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\ x3 IN ring_carrier f /\
        z0 IN ring_carrier f /\ l IN ring_carrier f /\
        ~(t = ring_0 f) /\
        ring_mul f (ring_sub f x1 e)
          (ring_mul f (ring_sub f x2 e) (ring_sub f x3 e)) =
        ring_pow f z0 2 /\
        ring_add f (ring_mul f (ring_mul f (ring_of_num f 2) l) z0)
          (ring_add f (ring_mul f (ring_sub f x1 e) (ring_sub f x2 e))
            (ring_add f (ring_mul f (ring_sub f x1 e) (ring_sub f x3 e))
                        (ring_mul f (ring_sub f x2 e) (ring_sub f x3 e)))) =
        t
        ==> ?z. z IN ring_carrier f /\
                ring_mul f
                 (ring_mul f (if x3 = e then t else ring_sub f x3 e)
                             (if x1 = e then t else ring_sub f x1 e))
                 (if x2 = e then t else ring_sub f x2 e) =
                ring_pow f z 2`,
  let zero_tac =
    SUBGOAL_THEN `z0 = ring_0 (f:A ring)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `z0:A`; `2:num`]
        INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      RING_TAC;
      ALL_TAC] in
  let contr_tac =
    zero_tac THEN
    SUBGOAL_THEN `t = ring_0 (f:A ring)` MP_TAC THENL
     [RING_TAC; ASM_REWRITE_TAC[]]
  and wit_tac =
    zero_tac THEN EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN RING_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> ASM_CASES_TAC (mk_eq(v,`e:A`)) THEN ASM_REWRITE_TAC[])
    [`x1:A`; `x2:A`; `x3:A`] THENL
   [contr_tac; contr_tac; contr_tac; wit_tac; contr_tac; wit_tac; wit_tac;
    EXISTS_TAC `z0:A` THEN ASM_REWRITE_TAC[] THEN RING_TAC]);;

let FFD_ADD_GEN = prove
 (`!f a b c e t (d:(A#A)option->A) p q.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        e IN ring_carrier f /\
        ring_add f (ring_pow f e 3)
          (ring_add f (ring_mul f a (ring_pow f e 2))
                      (ring_add f (ring_mul f b e) c)) = ring_0 f /\
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f e 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a e)) b) = t /\
        ~(t = ring_0 f) /\
        d NONE = ring_1 f /\
        (!x y. d(SOME(x,y)) = if x = e then t else ring_sub f x e) /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) p /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) q
        ==> ?z. z IN ring_carrier f /\
                ring_mul f
                 (ring_mul f (d(ec_add(f,ring_0 f,a,ring_0 f,b,c) p q)) (d p))
                 (d q) =
                ring_pow f z 2`,
  let sq_tac x =
    MP_TAC(ISPECL [`f:A ring`;
      subst [x,`x:A`] `if x = e then t else ring_sub f x (e:A)`]
      FFD_SQUARE_CASES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier f` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> is_eq(concl th) && rand(concl th) = `t:A`)) THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier f
          ==> (if x = e then t else ring_sub f x e) IN ring_carrier f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ec_curve(f,ring_0 f,a,ring_0 f,b,c) (q:(A#A)option)`;
    `ec_curve(f,ring_0 f,a,ring_0 f,b,c) (p:(A#A)option)`] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`q:(A#A)option`; `p:(A#A)option`] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; FORALL_AND_THM] THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add);
                  CONJUNCT1 ec_curve] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[FFD_SQUARE_CASES; RING_1];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
    sq_tac `x:A`;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
    sq_tac `x:A`;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
    (x2:A) IN ring_carrier f /\ (y2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  ASM_CASES_TAC
   `x1 = x2 /\
    ring_add f y1
     (ring_add f y2 (ring_add f (ring_mul f (ring_0 f) x2) (ring_0 f))) =
    ring_0 (f:A ring)`
  THENL
   [MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                   `c:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
                  EC_ADD_EQ_NONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN sq_tac `x2:A`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                 `c:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
                EC_ADD_PARAM) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC
     (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (free_in `d:(A#A)option->A` o concl))) THEN
  MATCH_MP_TAC FFD_ADD_CORE THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add f (ring_mul f l e) (ring_sub f y1 (ring_mul f l x1)):A`;
    `l:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

let EC_FULL2_DESCENT_ADD = prove
 (`!f e1 e2 e3:A p q.
        field f /\ ~(ring_char f = 2) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 f (e1,e2,e3)) p /\
        ec_curve(ec_full2 f (e1,e2,e3)) q
        ==> (?z. z IN ring_carrier f /\
                 ring_mul f
                  (ring_mul f
                    (FST(ec_full2_descent f (e1,e2,e3)
                           (ec_add(ec_full2 f (e1,e2,e3)) p q)))
                    (FST(ec_full2_descent f (e1,e2,e3) p)))
                  (FST(ec_full2_descent f (e1,e2,e3) q)) =
                 ring_pow f z 2) /\
            (?z. z IN ring_carrier f /\
                 ring_mul f
                  (ring_mul f
                    (SND(ec_full2_descent f (e1,e2,e3)
                           (ec_add(ec_full2 f (e1,e2,e3)) p q)))
                    (SND(ec_full2_descent f (e1,e2,e3) p)))
                  (SND(ec_full2_descent f (e1,e2,e3) q)) =
                 ring_pow f z 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_full2]) THEN REWRITE_TAC[ec_full2] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`f:A ring`; `ring_neg f (ring_add f e1 (ring_add f e2 e3)):A`;
      `ring_add f (ring_mul f e1 e2)
         (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3)):A`;
      `ring_neg f (ring_mul f e1 (ring_mul f e2 e3)):A`; `e1:A`;
      `ring_mul f (ring_sub f e1 e2) (ring_sub f e1 e3):A`;
      `\p:(A#A)option. FST(ec_full2_descent f (e1,e2,e3) p)`;
      `p:(A#A)option`; `q:(A#A)option`] FFD_ADD_GEN);
    MP_TAC(ISPECL
     [`f:A ring`; `ring_neg f (ring_add f e1 (ring_add f e2 e3)):A`;
      `ring_add f (ring_mul f e1 e2)
         (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3)):A`;
      `ring_neg f (ring_mul f e1 (ring_mul f e2 e3)):A`; `e2:A`;
      `ring_mul f (ring_sub f e2 e1) (ring_sub f e2 e3):A`;
      `\p:(A#A)option. SND(ec_full2_descent f (e1,e2,e3) p)`;
      `p:(A#A)option`; `q:(A#A)option`] FFD_ADD_GEN)] THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ec_full2_descent; FFD_DESCENT_COORDS] THEN
  (REPEAT CONJ_TAC THENL
    [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC; RING_TAC;
     ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                  RING_SUB; RING_SUB_EQ_0] THEN
     ASM_MESON_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Halving: if x0 - e_i = r_i^2 and r1 r2 r3 = y0 then (x0,y0) = 2Q.         *)
(* ------------------------------------------------------------------------- *)

let FFD_NZ4 = INTEGRAL_DOMAIN_RULE
 `!f w a b c:A.
        integral_domain f /\
        w IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(w = ring_0 f) /\ ~(a = ring_0 f) /\
        ~(b = ring_0 f) /\ ~(c = ring_0 f)
        ==> ~(ring_mul f w (ring_mul f a (ring_mul f b c)) = ring_0 f)`;;

let FFD_DOUBLE = prove
 (`!f a b c x1 y1 m x3 y3:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        m IN ring_carrier f /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) (SOME(x1,y1)) /\
        ~(ring_mul f (ring_of_num f 2) y1 = ring_0 f) /\
        ring_mul f m (ring_mul f (ring_of_num f 2) y1) =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1)) b) /\
        x3 = ring_sub f (ring_pow f m 2)
               (ring_add f a (ring_mul f (ring_of_num f 2) x1)) /\
        y3 = ring_neg f (ring_add f (ring_mul f m (ring_sub f x3 x1)) y1)
        ==> SOME(x3,y3) =
            ec_add(f,ring_0 f,a,ring_0 f,b,c) (SOME(x1,y1)) (SOME(x1,y1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`; `m:A`]
    EC_DESCENT2_HALVE_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let FFD_HALVE = prove
 (`!f e1 e2 e3 x0 y0 r1 r2 r3:A.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        x0 IN ring_carrier f /\
        r1 IN ring_carrier f /\ r2 IN ring_carrier f /\ r3 IN ring_carrier f /\
        ring_pow f r1 2 = ring_sub f x0 e1 /\
        ring_pow f r2 2 = ring_sub f x0 e2 /\
        ring_pow f r3 2 = ring_sub f x0 e3 /\
        ring_mul f r1 (ring_mul f r2 r3) = y0
        ==> ?q. ec_curve(ec_full2 f (e1,e2,e3)) q /\
                SOME(x0,y0) = ec_add(ec_full2 f (e1,e2,e3)) q q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) && rand(concl th) = `y0:A`)) THEN
  SUBGOAL_THEN
   `~(ring_add f r1 r2 = ring_0 f) /\ ~(ring_add f r1 r3 = ring_0 f) /\
    ~(ring_add f r2 r3 = ring_0 (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(e1:A = e2)`; UNDISCH_TAC `~(e1:A = e3)`;
      UNDISCH_TAC `~(e2:A = e3)`] THEN
    REWRITE_TAC[] THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `e1 = ring_sub f x0 (ring_pow f r1 2) /\
    e2 = ring_sub f x0 (ring_pow f r2 2) /\
    e3 = ring_sub f x0 (ring_pow f r3 2):A`
  MP_TAC THENL [REPEAT CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  MAP_EVERY (fun t -> UNDISCH_TAC t THEN DISCH_THEN(K ALL_TAC))
   [`ring_pow f r1 2 = ring_sub f x0 (e1:A)`;
    `ring_pow f r2 2 = ring_sub f x0 (e2:A)`;
    `ring_pow f r3 2 = ring_sub f x0 (e3:A)`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  EXISTS_TAC
   `SOME(ring_add f x0 (ring_add f (ring_mul f r1 r2)
           (ring_add f (ring_mul f r1 r3) (ring_mul f r2 r3))),
         ring_mul f (ring_add f r1 r2)
           (ring_mul f (ring_add f r1 r3)
                       (ring_add f r2 r3))):(A#A)option` THEN
  REWRITE_TAC[ec_full2] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_curve] THEN REPEAT CONJ_TAC THEN
    TRY RING_CARRIER_TAC THEN RING_TAC;
    DISCH_TAC] THEN
  MATCH_MP_TAC FFD_DOUBLE THEN
  EXISTS_TAC `ring_add f r1 (ring_add f r2 r3):A` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC;
    MATCH_MP_TAC FFD_NZ4 THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_ADD; RING_OF_NUM];
    RING_TAC; RING_TAC; RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the descent map is 2E(f).                                   *)
(* ------------------------------------------------------------------------- *)

let FFD_SQ_ZERO = prove
 (`!f y:A. integral_domain f /\ y IN ring_carrier f /\
           ring_pow f y 2 = ring_0 f
           ==> y = ring_0 f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `y:A`; `2:num`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let FFD_SQUARE_DIV = prove
 (`!f a b w:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        w IN ring_carrier f /\ ~(b = ring_0 f) /\
        ring_mul f (ring_mul f a b) b = ring_pow f w 2
        ==> ?z. z IN ring_carrier f /\ a = ring_pow f z 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv f b IN ring_carrier f /\
    ring_mul f b (ring_inv f b) = ring_1 (f:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul f w (ring_inv f b):A` THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC]);;

let EC_FULL2_DESCENT_KERNEL = prove
 (`!f e1 e2 e3:A p.
        field f /\ ~(ring_char f = 2) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 f (e1,e2,e3)) p
        ==> ((?z1 z2. z1 IN ring_carrier f /\ z2 IN ring_carrier f /\
                      FST(ec_full2_descent f (e1,e2,e3) p) =
                      ring_pow f z1 2 /\
                      SND(ec_full2_descent f (e1,e2,e3) p) =
                      ring_pow f z2 2) <=>
             (?q. ec_curve(ec_full2 f (e1,e2,e3)) q /\
                  p = ec_add(ec_full2 f (e1,e2,e3)) q q))`,
  let inv_tac z =
    SUBGOAL_THEN
     (subst [z,`z:A`]
       `ring_inv f z IN ring_carrier f /\
        ring_mul f z (ring_inv f z) = ring_1 (f:A ring)`)
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC]
  and nz_tac z u v =
    SUBGOAL_THEN (mk_neg(mk_eq(z,`ring_0 (f:A ring)`))) ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC (mk_neg(mk_eq(u,v))) THEN REWRITE_TAC[] THEN RING_TAC;
      ALL_TAC]
  and zero_tac =
    SUBGOAL_THEN `y0 = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC FFD_SQ_ZERO THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN RING_TAC;
      ALL_TAC]
  and fin_tac =
    ASM_REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THEN
    TRY RING_CARRIER_TAC THEN RING_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num f 2:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_TWO_NZ]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z1:A` (X_CHOOSE_THEN `z2:A`
      STRIP_ASSUME_TAC));
    DISCH_THEN(X_CHOOSE_THEN `q:(A#A)option`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`f:A ring`; `e1:A`; `e2:A`; `e3:A`; `q:(A#A)option`;
                   `q:(A#A)option`] EC_FULL2_DESCENT_ADD) THEN
    MP_TAC(ISPECL [`f:A ring`; `e1:A`; `e2:A`; `e3:A`; `q:(A#A)option`]
      EC_FULL2_DESCENT_NONZERO) THEN
    MP_TAC(ISPECL [`f:A ring`; `e1:A`; `e2:A`; `e3:A`;
                   `ec_add (ec_full2 f (e1,e2,e3)) q (q:(A#A)option)`]
      EC_FULL2_DESCENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `w1:A` STRIP_ASSUME_TAC)
                               (X_CHOOSE_THEN `w2:A` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`f:A ring`;
      `FST(ec_full2_descent f (e1,e2,e3)
             (ec_add (ec_full2 f (e1,e2,e3)) q q)):A`;
      `FST(ec_full2_descent f (e1,e2,e3) (q:(A#A)option)):A`; `w1:A`]
     FFD_SQUARE_DIV) THEN
    MP_TAC(ISPECL
     [`f:A ring`;
      `SND(ec_full2_descent f (e1,e2,e3)
             (ec_add (ec_full2 f (e1,e2,e3)) q q)):A`;
      `SND(ec_full2_descent f (e1,e2,e3) (q:(A#A)option)):A`; `w2:A`]
     FFD_SQUARE_DIV) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]] THEN
  UNDISCH_TAC `ec_curve(ec_full2 f (e1,e2,e3)) (p:(A#A)option)` THEN
  MAP_EVERY UNDISCH_TAC
   [`SND(ec_full2_descent f (e1,e2,e3) p) = ring_pow f (z2:A) 2`;
    `FST(ec_full2_descent f (e1,e2,e3) p) = ring_pow f (z1:A) 2`] THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [REPEAT DISCH_TAC THEN EXISTS_TAC `NONE:(A#A)option` THEN
    REWRITE_TAC[ec_full2; ec_curve; ec_add];
    MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`]] THEN
  ASM_SIMP_TAC[FFD_DESCENT_COORDS; EC_FULL2_CURVE] THEN
  ASM_CASES_TAC `x0:A = e1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN zero_tac THEN
    nz_tac `z2:A` `e1:A` `e2:A` THEN inv_tac `z2:A` THEN
    MATCH_MP_TAC FFD_HALVE THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `z2:A`; `ring_mul f z1 (ring_inv f z2):A`] THEN
    fin_tac;
    ALL_TAC] THEN
  ASM_CASES_TAC `x0:A = e2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN zero_tac THEN
    nz_tac `z1:A` `e1:A` `e2:A` THEN inv_tac `z1:A` THEN
    MATCH_MP_TAC FFD_HALVE THEN
    MAP_EVERY EXISTS_TAC
     [`z1:A`; `ring_0 f:A`; `ring_mul f z2 (ring_inv f z1):A`] THEN
    fin_tac;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  nz_tac `z1:A` `x0:A` `e1:A` THEN nz_tac `z2:A` `x0:A` `e2:A` THEN
  inv_tac `z1:A` THEN inv_tac `z2:A` THEN
  MATCH_MP_TAC FFD_HALVE THEN
  MAP_EVERY EXISTS_TAC
   [`z1:A`; `z2:A`;
    `ring_mul f y0 (ring_mul f (ring_inv f z1) (ring_inv f z2)):A`] THEN
  fin_tac);;

(* ------------------------------------------------------------------------- *)
(* Over a number field: unramified values, injectivity on E(k)/2E(k) and     *)
(* the rank bound.                                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* An integer lemma: the parity argument for the valuations of x - e_i.      *)
(* ------------------------------------------------------------------------- *)

let FND_PARITY = prove
 (`!v1 v2 v3 w:int.
        &2 * w = v1 + v2 + v3 /\
        min v2 (&0) <= v1 /\ min v3 (&0) <= v1 /\
        min v1 (&0) <= v2 /\ min v3 (&0) <= v2 /\
        min v1 (&0) <= v3 /\ min v2 (&0) <= v3 /\
        min v1 v2 <= &0 /\ min v1 v3 <= &0 /\ min v2 v3 <= &0
        ==> &2 divides v1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[int_divides] THEN
  ASM_CASES_TAC `v1:int < &0` THENL
   [EXISTS_TAC `w - v1:int`;
    ASM_CASES_TAC `v1:int = &0` THENL
     [EXISTS_TAC `&0:int`; EXISTS_TAC `w:int`]] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN INT_ARITH_TAC);;

let FND_PARITY2 = prove
 (`!v1 v2 v3 w:int.
        &2 * w = v1 + v2 + v3 /\
        min v2 (&0) <= v1 /\ min v3 (&0) <= v1 /\
        min v1 (&0) <= v2 /\ min v3 (&0) <= v2 /\
        min v1 (&0) <= v3 /\ min v2 (&0) <= v3 /\
        min v1 v2 <= &0 /\ min v1 v3 <= &0 /\ min v2 v3 <= &0
        ==> &2 divides v1 /\ &2 divides v2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC FND_PARITY THENL
   [MAP_EVERY EXISTS_TAC [`v2:int`; `v3:int`; `w:int`];
    MAP_EVERY EXISTS_TAC [`v1:int`; `v3:int`; `w:int`]] THEN
  ONCE_REWRITE_TAC[INT_MIN_SYM] THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[INT_MIN_SYM] THEN ASM_REWRITE_TAC[] THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Ring identities, nonzero products and membership in O_k.                  *)
(* ------------------------------------------------------------------------- *)

let FND_RING_SUB_LEMMA = prove
 (`!r a b:A.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_add r b (ring_sub r a b) = a /\
            ring_add r a (ring_neg r (ring_sub r a b)) = b /\
            ring_add r a (ring_neg r b) = ring_sub r a b`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let FND_RING_SUB_SUB = prove
 (`!r x u w:A.
        x IN ring_carrier r /\ u IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_sub r (ring_sub r x u) (ring_sub r x w) = ring_sub r w u`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let FND_RING_SUB_SYM = prove
 (`!r a b:A.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r b a = ring_neg r (ring_sub r a b)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* Nonzeroness of a product of powers of nonzero factors in a field.         *)

let FND_NZ_TAC =
  REPEAT(FIRST
   [MATCH_MP_TAC FIELD_MUL_NONZERO THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC FIELD_POW_NONZERO THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    (fun g -> if is_neg (snd g) then NO_TAC g else RING_CARRIER_TAC g)]) THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; NUMBER_FIELD_RING_OF_NUM_EQ_0; ARITH_EQ];;

(* Membership of a ring expression over k in O_k for the field named k: the  *)
(* operations of k become those of O_k (by SUBST, since GSYM of the clauses  *)
(* would loop as a rewrite), then RING_CARRIER_TAC.                          *)

let FND_O_TAC =
  MAP_EVERY (fun th -> TRY(SUBST1_TAC(GSYM(ISPEC `k:A ring` th))))
            (CONJUNCTS RING_OF_INTEGERS) THEN
  RING_CARRIER_TAC;;

(* ------------------------------------------------------------------------- *)
(* Valuations: P-units and the ultrametric inequality for x - u, x - w.      *)
(* ------------------------------------------------------------------------- *)

let FND_VAL_UNIT = prove
 (`!k:A ring P u.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        u IN ring_carrier(ring_of_integers k) /\ ~(u = ring_0 k) /\
        ~(u IN P)
        ==> dedekind_valuation (ring_of_integers k,k) I P u = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`]
    NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_OF_NUM_LT; INT_OF_NUM_EQ] THEN ARITH_TAC);;

let FND_VAL_PAIR = prove
 (`!k:A ring P a b.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
        ~(ring_sub k a b = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P (ring_sub k a b) = &0
        ==> min (dedekind_valuation (ring_of_integers k,k) I P b) (&0) <=
            dedekind_valuation (ring_of_integers k,k) I P a /\
            min (dedekind_valuation (ring_of_integers k,k) I P a) (&0) <=
            dedekind_valuation (ring_of_integers k,k) I P b /\
            min (dedekind_valuation (ring_of_integers k,k) I P a)
                (dedekind_valuation (ring_of_integers k,k) I P b) <= &0`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b:A`; `ring_sub k a b:A`]
      NUMBER_FIELD_VALUATION_ADD);
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`;
                   `ring_neg k (ring_sub k a b):A`]
      NUMBER_FIELD_VALUATION_ADD);
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `ring_neg k b:A`]
      NUMBER_FIELD_VALUATION_ADD)] THEN
  ASM_SIMP_TAC[FND_RING_SUB_LEMMA; NUMBER_FIELD_VALUATION_NEG; RING_SUB;
               RING_NEG]);;

let FND_VAL_XPAIR = prove
 (`!k:A ring P x u w.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ u IN ring_carrier k /\ w IN ring_carrier k /\
        ~(x = u) /\ ~(x = w) /\ ~(u = w) /\
        dedekind_valuation (ring_of_integers k,k) I P (ring_sub k w u) = &0
        ==> min (dedekind_valuation (ring_of_integers k,k) I P
                 (ring_sub k x w)) (&0) <=
            dedekind_valuation (ring_of_integers k,k) I P (ring_sub k x u) /\
            min (dedekind_valuation (ring_of_integers k,k) I P
                 (ring_sub k x u)) (&0) <=
            dedekind_valuation (ring_of_integers k,k) I P (ring_sub k x w) /\
            min (dedekind_valuation (ring_of_integers k,k) I P
                 (ring_sub k x u))
                (dedekind_valuation (ring_of_integers k,k) I P
                 (ring_sub k x w)) <= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(w:A = u)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC FND_VAL_PAIR THEN
  ASM_SIMP_TAC[FND_RING_SUB_SUB] THEN ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The bad element 2 (e1 - e2)(e1 - e3)(e2 - e3) and the bad primes.         *)
(* ------------------------------------------------------------------------- *)

let FND_IDEAL_MUL = prove
 (`!k:A ring P x y.
        ring_ideal (ring_of_integers k) P /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k) /\
        (x IN P \/ y IN P)
        ==> ring_mul k x y IN P`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `x:A`; `y:A`]
      IN_RING_IDEAL_RMUL);
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `x:A`; `y:A`]
      IN_RING_IDEAL_LMUL)] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let FND_BAD_ELEMENT = prove
 (`!k:A ring e1 e2 e3.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> ring_mul k (ring_of_num k 2)
             (ring_mul k (ring_sub k e1 e2)
               (ring_mul k (ring_sub k e1 e3) (ring_sub k e2 e3)))
            IN ring_carrier(ring_of_integers k) /\
            ~(ring_mul k (ring_of_num k 2)
               (ring_mul k (ring_sub k e1 e2)
                 (ring_mul k (ring_sub k e1 e3) (ring_sub k e2 e3))) =
              ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [FND_O_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier k /\ (e2:A) IN ring_carrier k /\
    (e3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  FND_NZ_TAC);;

(* Off the bad primes the differences e_i - e_j are P-units.                 *)

let FND_BAD_UNITS = prove
 (`!k:A ring e1 e2 e3 P.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN nf_full2_bad k (e1,e2,e3))
        ==> dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e1 e2) = &0 /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e2 e1) = &0 /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e1 e3) = &0 /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e3 e1) = &0 /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e2 e3) = &0 /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e3 e2) = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nf_full2_bad; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier k /\ (e2:A) IN ring_carrier k /\
    (e3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k 2 IN ring_carrier(ring_of_integers k) /\
    ring_sub k e1 e2 IN ring_carrier(ring_of_integers k) /\
    ring_sub k e1 e3 IN ring_carrier(ring_of_integers k) /\
    ring_sub k e2 e3 IN ring_carrier(ring_of_integers k) /\
    ring_mul k (ring_sub k e1 e3) (ring_sub k e2 e3) IN
    ring_carrier(ring_of_integers k) /\
    ring_mul k (ring_sub k e1 e2)
               (ring_mul k (ring_sub k e1 e3) (ring_sub k e2 e3)) IN
    ring_carrier(ring_of_integers (k:A ring))`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN FND_O_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k e1 e2 IN P) /\ ~(ring_sub k e1 e3 IN P) /\
    ~(ring_sub k e2 e3 IN (P:A->bool))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC FND_IDEAL_MUL THEN ASM_REWRITE_TAC[] THEN
           DISJ2_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers k,k) I P (ring_sub k e1 e2) = &0 /\
    dedekind_valuation (ring_of_integers k,k) I P (ring_sub k e1 e3) = &0 /\
    dedekind_valuation (ring_of_integers (k:A ring),k) I P
      (ring_sub k e2 e3) = &0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC FND_VAL_UNIT THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`] FND_RING_SUB_SYM);
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e3:A`] FND_RING_SUB_SYM);
    MP_TAC(ISPECL [`k:A ring`; `e2:A`; `e3:A`] FND_RING_SUB_SYM)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_NEG; RING_SUB]);;

let NF_FULL2_BAD_FINITE = prove
 (`!k:A ring e1 e2 e3.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> FINITE(nf_full2_bad k (e1,e2,e3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FND_BAD_ELEMENT) THEN
  REWRITE_TAC[nf_full2_bad] THEN
  ABBREV_TAC
   `d = ring_mul k (ring_of_num k 2)
          (ring_mul k (ring_sub k e1 e2)
             (ring_mul k (ring_sub k e1 e3) (ring_sub k e2 e3))):A` THEN
  POP_ASSUM(K ALL_TAC) THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ~(dedekind_valuation (ring_of_integers k,k) I P (d:A) =
                     &0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_VALUATION_FINITE THEN
    ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d:A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The descent map is unramified outside the bad primes.                     *)
(* ------------------------------------------------------------------------- *)

let NF_EC_FULL2_DESCENT_UNRAMIFIED = prove
 (`!k:A ring e1 e2 e3 p P.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 k (e1,e2,e3)) p /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN nf_full2_bad k (e1,e2,e3))
        ==> &2 divides dedekind_valuation (ring_of_integers k,k) I P
                         (FST(ec_full2_descent k (e1,e2,e3) p)) /\
            &2 divides dedekind_valuation (ring_of_integers k,k) I P
                         (SND(ec_full2_descent k (e1,e2,e3) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `P:A->bool`]
    FND_BAD_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier k /\ (e2:A) IN ring_carrier k /\
    (e3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `ec_curve(ec_full2 k (e1,e2,e3)) (p:(A#A)option)` THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_full2_descent] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_1; INT_DIVIDES_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_SIMP_TAC[EC_FULL2_CURVE] THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:A = e1` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; RING_SUB; RING_SUB_EQ_0;
                 INT_ADD_LID; INT_DIVIDES_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `x:A = e2` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; RING_SUB; RING_SUB_EQ_0;
                 INT_ADD_LID; INT_DIVIDES_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `x:A = e3` THENL
   [ASM_REWRITE_TAC[INT_DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k x e1 = ring_0 k) /\ ~(ring_sub k x e2 = ring_0 k) /\
    ~(ring_sub k x e3 = ring_0 k) /\
    ~(ring_mul k (ring_sub k x e2) (ring_sub k x e3) = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; FIELD_MUL_EQ_0; RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `~(y:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_pow k y 2 =
      ring_mul k (ring_sub k x e1)
        (ring_mul k (ring_sub k x e2) (ring_sub k x (e3:A)))` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; FIELD_MUL_EQ_0; RING_SUB;
                 RING_MUL] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * dedekind_valuation (ring_of_integers k,k) I P (y:A) =
    dedekind_valuation (ring_of_integers k,k) I P (ring_sub k x e1) +
    dedekind_valuation (ring_of_integers k,k) I P (ring_sub k x e2) +
    dedekind_valuation (ring_of_integers k,k) I P (ring_sub k x e3)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`; `2`]
      NUMBER_FIELD_VALUATION_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC FND_PARITY2 THEN
  MAP_EVERY EXISTS_TAC
   [`dedekind_valuation (ring_of_integers k,k) I P (ring_sub k x e3:A)`;
    `dedekind_valuation (ring_of_integers k,k) I P (y:A)`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `e1:A`; `e2:A`]
    FND_VAL_XPAIR) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `e1:A`; `e3:A`]
    FND_VAL_XPAIR) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `e2:A`; `e3:A`]
    FND_VAL_XPAIR) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The group E(k) of y^2 = (x - e1)(x - e2)(x - e3).                         *)
(* ------------------------------------------------------------------------- *)

let FND_DESCENT_NEG = prove
 (`!f e1 e2 e3 p:(A#A)option.
        ec_full2_descent f (e1,e2,e3) (ec_neg(ec_full2 f (e1,e2,e3)) p) =
        ec_full2_descent f (e1,e2,e3) p`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_full2; ec_neg;
              ec_full2_descent]);;

let FND_FULL2_COEFFS = prove
 (`!f e1 e2 e3:A.
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f
        ==> ring_neg f (ring_add f e1 (ring_add f e2 e3)) IN ring_carrier f /\
            ring_add f (ring_mul f e1 e2)
              (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3))
            IN ring_carrier f /\
            ring_neg f (ring_mul f e1 (ring_mul f e2 e3)) IN ring_carrier f`,
  REPEAT STRIP_TAC THEN RING_CARRIER_TAC);;

let FND_FULL2_DISC_NZ = prove
 (`!f e1 e2 e3:A.
        field f /\ ~(ring_char f = 2) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> ~(ec_disc(ec_full2 f (e1,e2,e3)) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num f 16 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [SUBST1_TAC(ARITH_RULE `16 = 2 EXP 4`) THEN
    REWRITE_TAC[RING_OF_NUM_EXP] THEN MATCH_MP_TAC FIELD_POW_NONZERO THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; RING_CHAR_DIVIDES_PRIME;
                 PRIME_2];
    ASM_SIMP_TAC[EC_FULL2_DISC] THEN FND_NZ_TAC]);;

let FND_FULL2_GROUP = prove
 (`!f e1 e2 e3:A.
        field f /\ ~(ring_char f = 2) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> group_carrier(ec_group(ec_full2 f (e1,e2,e3))) =
            ec_curve(ec_full2 f (e1,e2,e3)) /\
            group_id(ec_group(ec_full2 f (e1,e2,e3))) = NONE /\
            group_inv(ec_group(ec_full2 f (e1,e2,e3))) =
            ec_neg(ec_full2 f (e1,e2,e3)) /\
            group_mul(ec_group(ec_full2 f (e1,e2,e3))) =
            ec_add(ec_full2 f (e1,e2,e3)) /\
            abelian_group(ec_group(ec_full2 f (e1,e2,e3)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_DISC_NZ) THEN
  MP_TAC(ISPECL [`f:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_COEFFS) THEN
  ASM_REWRITE_TAC[ec_full2] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[EC_GROUP; ABELIAN_EC_GROUP; RING_0] THEN
  ASM_SIMP_TAC[FUN_EQ_THM; EC_POINTS_NONSINGULAR; ec_nonsingular; RING_0]);;

let FND_FULL2_CLOSED = prove
 (`!f e1 e2 e3 u v:(A#A)option.
        field f /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ec_curve(ec_full2 f (e1,e2,e3)) u /\ ec_curve(ec_full2 f (e1,e2,e3)) v
        ==> ec_curve(ec_full2 f (e1,e2,e3))
              (ec_add(ec_full2 f (e1,e2,e3)) u v) /\
            ec_curve(ec_full2 f (e1,e2,e3))
              (ec_neg(ec_full2 f (e1,e2,e3)) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_COEFFS) THEN
  UNDISCH_TAC `ec_curve(ec_full2 f (e1,e2,e3)) (v:(A#A)option)` THEN
  UNDISCH_TAC `ec_curve(ec_full2 f (e1,e2,e3)) (u:(A#A)option)` THEN
  ASM_REWRITE_TAC[ec_full2] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG; RING_0]);;

let FND_FULL2_FG = prove
 (`!k e1 e2 e3:A.
        number_field k /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> finitely_generated_group(ec_group(ec_full2 k (e1,e2,e3)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) = 2)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [number_field]) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_DISC_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_COEFFS) THEN
  ASM_REWRITE_TAC[ec_full2] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC MORDELL_WEIL_NUMBER_FIELD THEN ASM_REWRITE_TAC[RING_0]);;

(* ------------------------------------------------------------------------- *)
(* Squares in a field and a group identity.                                  *)
(* ------------------------------------------------------------------------- *)

let FND_SQUARE_CANCEL = prove
 (`!f a z w:A.
        field f /\ a IN ring_carrier f /\ z IN ring_carrier f /\
        w IN ring_carrier f /\ ~(z = ring_0 f) /\
        ring_mul f a (ring_pow f z 2) = ring_pow f w 2
        ==> ?t. t IN ring_carrier f /\ a = ring_pow f t 2`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_mul f w (ring_inv f z):A` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  MP_TAC(ISPECL [`f:A ring`; `z:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`f:A ring`; `z:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv f z:A`,`v:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let FND_SQUARE_DIV1 = prove
 (`!f a z w:A.
        field f /\ a IN ring_carrier f /\ z IN ring_carrier f /\
        w IN ring_carrier f /\ ~(ring_pow f z 2 = ring_0 f) /\
        ring_mul f a (ring_pow f z 2) = ring_pow f w 2
        ==> ?t. t IN ring_carrier f /\ a = ring_pow f t 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FND_SQUARE_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`z:A`; `w:A`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(ring_pow f (ring_0 f) 2 = ring_0 (f:A ring))` THEN
  REWRITE_TAC[RING_POW_ZERO; ARITH_EQ]);;

let FND_SQUARE_DIV2 = prove
 (`!f s a b t w:A.
        field f /\ s IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ t IN ring_carrier f /\ w IN ring_carrier f /\
        ~(a = ring_0 f) /\ ~(b = ring_0 f) /\
        ring_mul f a b = ring_pow f t 2 /\
        ring_mul f (ring_mul f s b) a = ring_pow f w 2
        ==> ?u. u IN ring_carrier f /\ s = ring_pow f u 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FND_SQUARE_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`t:A`; `w:A`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul f a b = ring_pow f (ring_0 f) 2:A` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; FIELD_MUL_EQ_0];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC]);;

let FND_GROUP_LEMMA = prove
 (`!G p q:A.
        p IN group_carrier G /\ q IN group_carrier G
        ==> group_mul G q (group_mul G (group_inv G q) p) = p`,
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* p - q is in 2E(k) iff delta(p) delta(q) is a square in both coordinates.  *)
(* ------------------------------------------------------------------------- *)

let NF_EC_FULL2_DESCENT_INJECTIVE = prove
 (`!k:A ring e1 e2 e3 p q.
        number_field k /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 k (e1,e2,e3)) p /\
        ec_curve(ec_full2 k (e1,e2,e3)) q
        ==> ((?r. ec_curve(ec_full2 k (e1,e2,e3)) r /\
                  p = ec_add(ec_full2 k (e1,e2,e3)) q
                        (ec_add(ec_full2 k (e1,e2,e3)) r r)) <=>
             (?z. z IN ring_carrier k /\
                  ring_mul k (FST(ec_full2_descent k (e1,e2,e3) p))
                             (FST(ec_full2_descent k (e1,e2,e3) q)) =
                  ring_pow k z 2) /\
             (?z. z IN ring_carrier k /\
                  ring_mul k (SND(ec_full2_descent k (e1,e2,e3) p))
                             (SND(ec_full2_descent k (e1,e2,e3) q)) =
                  ring_pow k z 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) = 2)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [number_field]) THEN ARITH_TAC;
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `r:(A#A)option` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `r:(A#A)option`;
                   `r:(A#A)option`] FND_FULL2_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `s = ec_add(ec_full2 k (e1,e2,e3)) r (r:(A#A)option)` THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; t]
        EC_FULL2_DESCENT_NONZERO) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC)
     [`s:(A#A)option`; `q:(A#A)option`;
      `ec_add(ec_full2 k (e1,e2,e3)) q (s:(A#A)option)`] THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `q:(A#A)option`;
                   `s:(A#A)option`] EC_FULL2_DESCENT_ADD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `w1:A` STRIP_ASSUME_TAC)
                               (X_CHOOSE_THEN `w2:A` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `s:(A#A)option`]
      EC_FULL2_DESCENT_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `r:(A#A)option` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z1:A` (X_CHOOSE_THEN `z2:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN SUBST_ALL_TAC))))) THEN
    CONJ_TAC THEN MATCH_MP_TAC FND_SQUARE_DIV1 THENL
     [MAP_EVERY EXISTS_TAC [`z1:A`; `w1:A`];
      MAP_EVERY EXISTS_TAC [`z2:A`; `w2:A`]] THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC)
                             (X_CHOOSE_THEN `t2:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `q:(A#A)option`;
                 `q:(A#A)option`] FND_FULL2_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`;
                 `ec_neg(ec_full2 k (e1,e2,e3)) (q:(A#A)option)`;
                 `p:(A#A)option`] FND_FULL2_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`;
                 `ec_neg(ec_full2 k (e1,e2,e3)) (q:(A#A)option)`;
                 `p:(A#A)option`] EC_FULL2_DESCENT_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FND_DESCENT_NEG]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `w1:A` STRIP_ASSUME_TAC)
                             (X_CHOOSE_THEN `w2:A` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `s = ec_add(ec_full2 k (e1,e2,e3))
                    (ec_neg(ec_full2 k (e1,e2,e3)) q) (p:(A#A)option)` THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; t]
      EC_FULL2_DESCENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`s:(A#A)option`; `q:(A#A)option`; `p:(A#A)option`] THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `s:(A#A)option`]
    EC_FULL2_DESCENT_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `FST(ec_full2_descent k (e1,e2,e3) s):A`;
                   `FST(ec_full2_descent k (e1,e2,e3) p):A`;
                   `FST(ec_full2_descent k (e1,e2,e3) q):A`;
                   `t1:A`; `w1:A`] FND_SQUARE_DIV2) THEN
    MP_TAC(ISPECL [`k:A ring`; `SND(ec_full2_descent k (e1,e2,e3) s):A`;
                   `SND(ec_full2_descent k (e1,e2,e3) p):A`;
                   `SND(ec_full2_descent k (e1,e2,e3) q):A`;
                   `t2:A`; `w2:A`] FND_SQUARE_DIV2) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(A#A)option` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN EXPAND_TAC "s" THEN
  MP_TAC(ISPECL [`ec_group(ec_full2 k (e1,e2,e3)):((A#A)option)group`;
                 `p:(A#A)option`; `q:(A#A)option`] FND_GROUP_LEMMA) THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Classes modulo squares in k* and in E(k), and the counting argument.      *)
(* ------------------------------------------------------------------------- *)

let FND_SQ_SUBGROUP = prove
 (`!k:A ring.
        field k
        ==> {ring_pow k y 2 | y | y IN ring_carrier k /\ ~(y = ring_0 k)}
            subgroup_of unit_group k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`unit_group k:A group`; `2`]
    ABELIAN_GROUP_HOMOMORPHISM_POWERING) THEN
  REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[group_image; FIELD_UNIT_GROUP; UNIT_GROUP_POW] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_DIFF; IN_SING] THEN
  MESON_TAC[]);;

let FND_KS2_COSET_EQ = prove
 (`!k:A ring a b.
        field k /\ a IN ring_carrier k /\ ~(a = ring_0 k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> (right_coset (unit_group k)
              {ring_pow k y 2 | y | y IN ring_carrier k /\ ~(y = ring_0 k)}
              a =
             right_coset (unit_group k)
              {ring_pow k y 2 | y | y IN ring_carrier k /\ ~(y = ring_0 k)}
              b <=>
             ?z. z IN ring_carrier k /\ ring_mul k a b = ring_pow k z 2)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ o lhand o snd) THEN
  ASM_SIMP_TAC[FND_SQ_SUBGROUP; FIELD_UNIT_GROUP; IN_DIFF; IN_SING] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_div; UNIT_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] RING_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] FIELD_INV_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv k b:A`,`c:A`) THEN REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul k y b:A` THEN ASM_SIMP_TAC[RING_MUL] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_neg o concl))) THEN
    RING_TAC;
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul k z c:A` THEN ASM_SIMP_TAC[RING_MUL] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_mul k a b = ring_pow k (ring_0 k) 2:A` THEN
      ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; FIELD_MUL_EQ_0];
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_neg o concl))) THEN
      RING_TAC]]);;

let FND_KS2_FINITE = prove
 (`!k:A ring S. number_field k /\ FINITE S ==> FINITE(nf_ks2 k S)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_ks2] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `2`]
    NUMBER_FIELD_KSM_QUOTIENT_FINITE) THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let FND_SQUARES_SUBGROUP = prove
 (`!G:A group.
        abelian_group G
        ==> {group_pow G y 2 | y | y IN group_carrier G} subgroup_of G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `2`] ABELIAN_GROUP_HOMOMORPHISM_POWERING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
  REWRITE_TAC[group_image; SIMPLE_IMAGE]);;

let FND_ABELIAN_DIV_SQUARE = prove
 (`!G p q y:A.
        abelian_group G /\ p IN group_carrier G /\ q IN group_carrier G /\
        y IN group_carrier G
        ==> (group_div G p q = group_pow G y 2 <=>
             p = group_mul G q (group_mul G y y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_mul G q (group_mul G y y) =
                group_mul G (group_mul G y y) (q:A)` SUBST1_TAC THENL
   [ASM_MESON_TAC[abelian_group; GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_2] THEN
  MP_TAC(ISPECL [`G:A group`; `p:A`; `q:A`; `y:A`]
   (GROUP_RULE
    `!G p q y:A.
        p IN group_carrier G /\ q IN group_carrier G /\
        y IN group_carrier G
        ==> (group_div G p q = group_mul G y y <=>
             p = group_mul G (group_mul G y y) q)`)) THEN
  ASM_REWRITE_TAC[]);;

let FND_CARD_IMAGE_LE = prove
 (`!(f:A->B) (g:A->C) s t.
        FINITE t /\ (!x. x IN s ==> g x IN t) /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y)
        ==> CARD {f x | x IN s} <= CARD t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUNCTION_FACTORS_LEFT_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `h:C->B`))) THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s = IMAGE (h:C->B) (IMAGE (g:A->C) s)`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (g:A->C) s SUBSET t` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (g:A->C) s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD(IMAGE (g:A->C) s)` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE; CARD_SUBSET]);;

(* Two points are in the same coset of 2E(k) iff the classes of their     *)
(* descent coordinates modulo squares agree.                               *)

let FND_COSET_DESCENT = prove
 (`!k:A ring e1 e2 e3 p q.
        number_field k /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 k (e1,e2,e3)) p /\
        ec_curve(ec_full2 k (e1,e2,e3)) q
        ==> (right_coset (ec_group(ec_full2 k (e1,e2,e3)))
              {group_pow (ec_group(ec_full2 k (e1,e2,e3))) y 2 | y |
               y IN group_carrier(ec_group(ec_full2 k (e1,e2,e3)))} p =
             right_coset (ec_group(ec_full2 k (e1,e2,e3)))
              {group_pow (ec_group(ec_full2 k (e1,e2,e3))) y 2 | y |
               y IN group_carrier(ec_group(ec_full2 k (e1,e2,e3)))} q <=>
             right_coset (unit_group k)
              {ring_pow k y 2 | y | y IN ring_carrier k /\ ~(y = ring_0 k)}
              (FST(ec_full2_descent k (e1,e2,e3) p)) =
             right_coset (unit_group k)
              {ring_pow k y 2 | y | y IN ring_carrier k /\ ~(y = ring_0 k)}
              (FST(ec_full2_descent k (e1,e2,e3) q)) /\
             right_coset (unit_group k)
              {ring_pow k y 2 | y | y IN ring_carrier k /\ ~(y = ring_0 k)}
              (SND(ec_full2_descent k (e1,e2,e3) p)) =
             right_coset (unit_group k)
              {ring_pow k y 2 | y | y IN ring_carrier k /\ ~(y = ring_0 k)}
              (SND(ec_full2_descent k (e1,e2,e3) q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) = 2)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [number_field]) THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; t]
      EC_FULL2_DESCENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`p:(A#A)option`; `q:(A#A)option`] THEN
  ASM_SIMP_TAC[FND_KS2_COSET_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`;
                 `q:(A#A)option`] NF_EC_FULL2_DESCENT_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `p IN group_carrier(ec_group(ec_full2 k (e1,e2,e3))) /\
    q IN group_carrier(ec_group(ec_full2 k (e1,e2,e3))) /\
    abelian_group(ec_group(ec_full2 k (e1,e2,e3):A ring#A#A#A#A#A))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_GROUP) THEN
    ASM_SIMP_TAC[IN];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FND_SQUARES_SUBGROUP]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  TRANS_TAC EQ_TRANS
   `?y. y IN group_carrier(ec_group(ec_full2 k (e1,e2,e3))) /\
        p = group_mul (ec_group(ec_full2 k (e1,e2,e3))) q
             (group_mul (ec_group(ec_full2 k (e1,e2,e3))) y
                        (y:(A#A)option))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN ABS_TAC THEN
    MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
    DISCH_TAC THEN MATCH_MP_TAC FND_ABELIAN_DIV_SQUARE THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN]]);;

let FND_FULL2_CARRIER = prove
 (`!f e1 e2 e3 p:(A#A)option.
        field f /\ ~(ring_char f = 2) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> (p IN group_carrier(ec_group(ec_full2 f (e1,e2,e3))) <=>
             ec_curve(ec_full2 f (e1,e2,e3)) p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_GROUP) THEN
  ASM_SIMP_TAC[IN]);;

(* ------------------------------------------------------------------------- *)
(* The rank bound.                                                           *)
(* ------------------------------------------------------------------------- *)

let NF_EC_FULL2_RANK_BOUND = prove
 (`!k:A ring e1 e2 e3.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> FINITE(nf_ks2 k (nf_full2_bad k (e1,e2,e3))) /\
            2 EXP (group_rank(ec_group(ec_full2 k (e1,e2,e3))) + 2) <=
            CARD(nf_ks2 k (nf_full2_bad k (e1,e2,e3))) EXP 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) = 2)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [number_field]) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier k /\ (e2:A) IN ring_carrier k /\
    (e3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] NF_FULL2_BAD_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(nf_ks2 k (nf_full2_bad k (e1,e2,e3:A)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FND_KS2_FINITE THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPEC `ec_group(ec_full2 k (e1,e2,e3)):((A#A)option)group`
    GROUP_SQUARE_CLASSES_CARD) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_GROUP) THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_FG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] EC_FULL2_TWO_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[EXP_ADD; ARITH_RULE `2 EXP 2 = 4`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
    [`right_coset (ec_group(ec_full2 k (e1,e2,e3)))
       {group_pow (ec_group(ec_full2 k (e1,e2,e3))) y 2 | y |
        y IN group_carrier(ec_group(ec_full2 (k:A ring) (e1,e2,e3)))}`;
     `\p:(A#A)option.
        right_coset (unit_group k)
          {ring_pow k y 2 | y | y IN ring_carrier k /\ ~(y = ring_0 k)}
          (FST(ec_full2_descent k (e1,e2,e3) p)),
        right_coset (unit_group k)
          {ring_pow k y 2 | y | y IN ring_carrier k /\ ~(y = ring_0 k)}
          (SND(ec_full2_descent k (e1,e2,e3) p))`;
     `group_carrier(ec_group(ec_full2 (k:A ring) (e1,e2,e3)))`;
     `nf_ks2 k (nf_full2_bad k (e1,e2,e3)) CROSS
      nf_ks2 k (nf_full2_bad k (e1,e2,e3:A))`]
   FND_CARD_IMAGE_LE) THEN
  ASM_SIMP_TAC[CARD_CROSS; FINITE_CROSS; EXP_2] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_CROSS; PAIR_EQ] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`]
      FND_FULL2_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`]
      EC_FULL2_DESCENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[nf_ks2; IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `FST(ec_full2_descent k (e1,e2,e3) p):A`;
      EXISTS_TAC `SND(ec_full2_descent k (e1,e2,e3) p):A`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`;
                   `P:A->bool`] NF_EC_FULL2_DESCENT_UNRAMIFIED) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `q:(A#A)option`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `q:(A#A)option`]
      FND_FULL2_CARRIER) THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`]
      FND_FULL2_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`;
                   `q:(A#A)option`] FND_COSET_DESCENT) THEN
    ASM_SIMP_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfdescent_iface;;
type_invention_error := ellport_nfdescent_tie;;
