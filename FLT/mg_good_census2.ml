(* ========================================================================= *)
(* The zeros of j on the q-expansion function field of Gamma_H(M) over an    *)
(* algebraically closed field of characteristic 2, M odd: their orders are   *)
(* 1, 3, 4, 6 or 12; the orders add up to the index of the group of the      *)
(* matrices x with x or -x in Gamma_H(M); and the numbers n_e of the zeros   *)
(* of order e satisfy                                                        *)
(*   n_1 + n_3 + 2 n_4 + 2 n_6 + 4 n_12 = #(Gamma_H(M) \ SL2(Z) / <S T>),    *)
(*   n_1 + 3 n_3 + 2 n_4 + 4 n_6 + 6 n_12 = #(Gamma_H(M) \ SL2(Z) / <S>).    *)
(*                                                                           *)
(* The zeros are the classes of the points of order M of the curve           *)
(* y^2 + y = x^3 (j = 0) modulo its 24 automorphisms (u, s^2, s, t), u^3 =   *)
(* 1, s^4 = s, t^2 + t = s^6. Modulo the sign (1,0,0,1) these form a group   *)
(* of order 12 in which every element has square or cube 1; it acts on the   *)
(* classes, and on each orbit the number of the fixed classes of an element  *)
(* of order 2 or 3 is given by the table of such actions. The element        *)
(* (w,0,0,0), w a primitive cube root of 1, is S T in a suitable basis of    *)
(* the M-torsion, the element (1,1,1,w) is S (the file on torsion classes).  *)
(*                                                                           *)
(* The first part is general: the sums by the five values and the census of  *)
(* an action of such a group whose orbits are the fibres of a map.           *)
(* ========================================================================= *)

let mg_good_census2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_good_census3.ml";;
type_invention_error := false;;
needs "FLT/actiontwelve.ml";;
type_invention_error := true;;

let mg_good_census2_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Three sums over a finite set by the values 1, 3, 4, 6, 12 of a function   *)
(* c: of c itself and of two functions that c determines by the tables       *)
(* 1, 3, 0, 2, 0 and 1, 0, 1, 0, 0.                                          *)
(* ------------------------------------------------------------------------- *)

let NSUM_VALUES_1_3_4_6_12 = prove
 (`!(s:A->bool) (c:A->num) (d2:A->num) (d3:A->num).
        FINITE s /\
        (!w. w IN s
             ==> c w = 1 /\ d2 w = 1 /\ d3 w = 1 \/
                 c w = 3 /\ d2 w = 3 /\ d3 w = 0 \/
                 c w = 4 /\ d2 w = 0 /\ d3 w = 1 \/
                 c w = 6 /\ d2 w = 2 /\ d3 w = 0 \/
                 c w = 12 /\ d2 w = 0 /\ d3 w = 0)
        ==> nsum s c =
            CARD {w | w IN s /\ c w = 1} + 3 * CARD {w | w IN s /\ c w = 3} +
            4 * CARD {w | w IN s /\ c w = 4} +
            6 * CARD {w | w IN s /\ c w = 6} +
            12 * CARD {w | w IN s /\ c w = 12} /\
            nsum s d2 =
            CARD {w | w IN s /\ c w = 1} + 3 * CARD {w | w IN s /\ c w = 3} +
            2 * CARD {w | w IN s /\ c w = 6} /\
            nsum s d3 =
            CARD {w | w IN s /\ c w = 1} + CARD {w | w IN s /\ c w = 4}`,
  mg_good_census_values_tac);;

(* ------------------------------------------------------------------------- *)
(* The census of an action of a group of order 12 in which every element     *)
(* has square or cube 1: a finite set xs with an action whose orbits are     *)
(* the fibres of a map plc onto s0, e w the size of the fibre over w, an     *)
(* element g2 of order 2 and an element g3 of order 3, and two numbers dS,   *)
(* dST with 2 dS = #xs + #Fix(g2), 3 dST = #xs + 2 #Fix(g3).                 *)
(* ------------------------------------------------------------------------- *)

let CENSUS_OF_ORDER_TWELVE_ORBITS = prove
 (`!(Q:A group) (xs:B->bool) (act:A->B->B) (plc:B->C) (s0:C->bool)
    (e:C->int) g2 g3 dS dST ix.
        FINITE(group_carrier Q) /\ CARD(group_carrier Q) = 12 /\
        (!g. g IN group_carrier Q
             ==> group_pow Q g 2 = group_id Q \/
                 group_pow Q g 3 = group_id Q) /\
        FINITE xs /\ group_action Q xs act /\
        (!x y. x IN xs /\ y IN xs
               ==> (plc x = plc y <=>
                    ?g. g IN group_carrier Q /\ act g x = y)) /\
        IMAGE plc xs = s0 /\
        (!x. x IN xs
             ==> e(plc x) = &(CARD {y | y IN xs /\ plc y = plc x})) /\
        g2 IN group_carrier Q /\ ~(g2 = group_id Q) /\
        group_pow Q g2 2 = group_id Q /\
        g3 IN group_carrier Q /\ ~(g3 = group_id Q) /\
        group_pow Q g3 3 = group_id Q /\
        CARD xs = ix /\
        2 * dS = CARD xs + CARD {x | x IN xs /\ act g2 x = x} /\
        3 * dST = CARD xs + 2 * CARD {x | x IN xs /\ act g3 x = x}
        ==> (!w. w IN s0
                 ==> e w = &1 \/ e w = &3 \/ e w = &4 \/ e w = &6 \/
                     e w = &12) /\
            isum s0 e = &ix /\
            CARD {w | w IN s0 /\ e w = &1} +
            CARD {w | w IN s0 /\ e w = &3} +
            2 * CARD {w | w IN s0 /\ e w = &4} +
            2 * CARD {w | w IN s0 /\ e w = &6} +
            4 * CARD {w | w IN s0 /\ e w = &12} = dST /\
            CARD {w | w IN s0 /\ e w = &1} +
            3 * CARD {w | w IN s0 /\ e w = &3} +
            2 * CARD {w | w IN s0 /\ e w = &4} +
            4 * CARD {w | w IN s0 /\ e w = &6} +
            6 * CARD {w | w IN s0 /\ e w = &12} = dS`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["finq"; "cq"; "exq"; "finx"; "actx"; "orb"; "img"; "eq";
         "g2"; "g2n"; "g2p"; "g3"; "g3n"; "g3p"; "ix"; "ds"; "dst"]
        (CONJUNCTS th))) THEN
  SUBGOAL_THEN `FINITE(s0:C->bool)` (LABEL_TAC "fins") THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FINITE_IMAGE THEN
    USE_THEN "finx" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN s0 ==> ?x:B. x IN xs /\ (plc:B->C) x = w`
  (LABEL_TAC "onto") THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN s0
        ==> group_action (Q:A group) {y:B | y IN xs /\ (plc:B->C) y = w}
                         (act:A->B->B) /\
            ~({y:B | y IN xs /\ (plc:B->C) y = w} = {}) /\
            (!x y. x IN {y:B | y IN xs /\ (plc:B->C) y = w} /\
                   y IN {y:B | y IN xs /\ (plc:B->C) y = w}
                   ==> ?g. g IN group_carrier Q /\ act g x = y)`
  (LABEL_TAC "fib") THENL
   [X_GEN_TAC `w:C` THEN DISCH_TAC THEN
    MGRO_USE_TAC "onto" [`w:C`] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    REWRITE_TAC[group_action; IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY] THEN
    USE_THEN "actx" (MP_TAC o REWRITE_RULE[group_action]) THEN
    USE_THEN "orb" MP_TAC THEN
    POP_ASSUM MP_TAC THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN s0
        ==> CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 1 /\
            CARD {x | x IN xs /\ plc x = w /\ (act:A->B->B) g2 x = x} = 1 /\
            CARD {x | x IN xs /\ plc x = w /\ act g3 x = x} = 1 \/
            CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 3 /\
            CARD {x | x IN xs /\ plc x = w /\ (act:A->B->B) g2 x = x} = 3 /\
            CARD {x | x IN xs /\ plc x = w /\ act g3 x = x} = 0 \/
            CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 4 /\
            CARD {x | x IN xs /\ plc x = w /\ (act:A->B->B) g2 x = x} = 0 /\
            CARD {x | x IN xs /\ plc x = w /\ act g3 x = x} = 1 \/
            CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 6 /\
            CARD {x | x IN xs /\ plc x = w /\ (act:A->B->B) g2 x = x} = 2 /\
            CARD {x | x IN xs /\ plc x = w /\ act g3 x = x} = 0 \/
            CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 12 /\
            CARD {x | x IN xs /\ plc x = w /\ (act:A->B->B) g2 x = x} = 0 /\
            CARD {x | x IN xs /\ plc x = w /\ act g3 x = x} = 0`
  (LABEL_TAC "pw") THENL
   [X_GEN_TAC `w:C` THEN DISCH_TAC THEN
    MGRO_USE_TAC "fib" [`w:C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`Q:A group`; `{y:B | y IN xs /\ (plc:B->C) y = w}`; `act:A->B->B`]
     NATCARD_FIXEDBY_TRANSITIVE_ORDER_TWELVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `g3:A` (CONJUNCT2(CONJUNCT2 th))) THEN
      MP_TAC(SPEC `g2:A` (CONJUNCT1(CONJUNCT2 th))) THEN
      MP_TAC(CONJUNCT1 th)) THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM;
                    GSYM CONJ_ASSOC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN s0
        ==> (e:C->int) w = &(CARD {y:B | y IN xs /\ (plc:B->C) y = w})`
  (LABEL_TAC "ew") THENL
   [X_GEN_TAC `w:C` THEN DISCH_TAC THEN
    MGRO_USE_TAC "onto" [`w:C`] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    USE_THEN "eq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (l,pt) ->
    MP_TAC(ISPECL [`plc:B->C`; pt; `xs:B->bool`]
      CARD_RESTRICT_NSUM_FIBRES) THEN
    USE_THEN "finx" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "img" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SET_RULE `{x:B | x IN s} = s`] THEN
    DISCH_THEN(LABEL_TAC l))
   ["fx",`\x:B. T`; "fx2",`\x:B. (act:A->B->B) g2 x = x`;
    "fx3",`\x:B. (act:A->B->B) g3 x = x`] THEN
  MP_TAC(ISPECL
   [`s0:C->bool`;
    `\w:C. CARD {y:B | y IN xs /\ (plc:B->C) y = w}`;
    `\w:C. CARD {x:B | x IN xs /\ (plc:B->C) x = w /\
                       (act:A->B->B) g2 x = x}`;
    `\w:C. CARD {x:B | x IN xs /\ (plc:B->C) x = w /\
                       (act:A->B->B) g3 x = x}`]
   NSUM_VALUES_1_3_4_6_12) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "fins" ACCEPT_TAC; USE_THEN "pw" ACCEPT_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "v1")
     (CONJUNCTS_THEN2 (LABEL_TAC "v2") (LABEL_TAC "v3")))] THEN
  SUBGOAL_THEN
   `!i. {w | w IN s0 /\ (e:C->int) w = &i} =
        {w | w IN s0 /\ CARD {y:B | y IN xs /\ (plc:B->C) y = w} = i}`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:C` THEN
    ASM_CASES_TAC `(w:C) IN s0` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ew" (fun th -> ASM_SIMP_TAC[th; INT_OF_NUM_EQ]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:C` THEN DISCH_TAC THEN
    USE_THEN "ew" (fun th -> ASM_SIMP_TAC[th; INT_OF_NUM_EQ]) THEN
    MGRO_USE_TAC "pw" [`w:C`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `isum s0 (\w:C. &(CARD {y:B | y IN xs /\ (plc:B->C) y = w}):int)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[] THEN
      USE_THEN "ew" ACCEPT_TAC;
      USE_THEN "fins" (fun th -> SIMP_TAC[th; mg_good_census_isum]) THEN
      REWRITE_TAC[INT_OF_NUM_EQ] THEN
      USE_THEN "ix" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      USE_THEN "fx" ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   (map (fun (v,i) -> mk_eq(mk_var(v,`:num`),
      subst [i,`i:num`]
       `CARD {w:C | w IN s0 /\
                   CARD {y:B | y IN xs /\ (plc:B->C) y = w} = i}`))
     ["n1",`1`; "n3",`3`; "n4",`4`; "n6",`6`; "n12",`12`] @
    [`tot = nsum s0 (\w:C. CARD {y:B | y IN xs /\ (plc:B->C) y = w})`;
     `t2 = nsum s0 (\w:C. CARD {x:B | x IN xs /\ (plc:B->C) x = w /\
                                      (act:A->B->B) g2 x = x})`;
     `t3 = nsum s0 (\w:C. CARD {x:B | x IN xs /\ (plc:B->C) x = w /\
                                      (act:A->B->B) g3 x = x})`;
     `fa = CARD {x:B | x IN xs /\ (act:A->B->B) g2 x = x}`;
     `fb = CARD {x:B | x IN xs /\ (act:A->B->B) g3 x = x}`;
     `cx = CARD(xs:B->bool)`]) THEN
  MAP_EVERY (fun l -> USE_THEN l MP_TAC)
   ["v1"; "v2"; "v3"; "fx"; "fx2"; "fx3"; "ix"; "ds"; "dst"] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Group theory: the subgroup {1, z} of an involution z; a central subgroup  *)
(* is normal; the quotient of a group of order 24 by a normal subgroup of    *)
(* order 2 that contains the square or the cube of every element; the coset  *)
(* of an inverse in a quotient.                                              *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_OF_INVOLUTION = prove
 (`!G z:A. z IN group_carrier G /\ group_mul G z z = group_id G
           ==> {group_id G, z} subgroup_of G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_inv G z:A = z` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_LINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY; IMP_CONJ;
              RIGHT_FORALL_IMP_THM] THEN
  ASM_SIMP_TAC[IN_INSERT; GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID;
               GROUP_MUL_RID]);;

let NORMAL_SUBGROUP_OF_CENTRAL = prove
 (`!G n:A->bool.
        n subgroup_of G /\
        (!x y. x IN group_carrier G /\ y IN n
               ==> group_mul G x y = group_mul G y x)
        ==> n normal_subgroup_of G`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G x (group_inv G a):A = group_mul G (group_inv G a) x`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]);;

let QUOTIENT_GROUP_ORDER_TWELVE_SQ_CUBE = prove
 (`!G n:A->bool.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 24 /\
        n normal_subgroup_of G /\ CARD n = 2 /\
        (!c. c IN group_carrier G
             ==> group_pow G c 2 IN n \/ group_pow G c 3 IN n)
        ==> FINITE(group_carrier(quotient_group G n)) /\
            CARD(group_carrier(quotient_group G n)) = 12 /\
            (!g. g IN group_carrier(quotient_group G n)
                 ==> group_pow (quotient_group G n) g 2 =
                     group_id(quotient_group G n) \/
                     group_pow (quotient_group G n) g 3 =
                     group_id(quotient_group G n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `n:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_POW; RIGHT_COSET_EQ_SUBGROUP; GROUP_POW]]);;

let QUOTIENT_GROUP_INV_COSET = prove
 (`!G n a:A.
        n normal_subgroup_of G /\ a IN group_carrier G
        ==> right_coset G n (group_inv G a) IN
            group_carrier(quotient_group G n) /\
            (~(a IN n)
             ==> ~(right_coset G n (group_inv G a) =
                   group_id(quotient_group G n))) /\
            (!m. group_pow G a m IN n
                 ==> group_pow (quotient_group G n)
                               (right_coset G n (group_inv G a)) m =
                     group_id(quotient_group G n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; QUOTIENT_GROUP_POW; GROUP_INV;
               RIGHT_COSET_EQ_SUBGROUP; GROUP_POW] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `group_inv G a:A` THEN
    ASM_SIMP_TAC[GROUP_INV];
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `a:A = group_inv G (group_inv G a)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_MESON_TAC[subgroup_of]];
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_INV_POW] THEN ASM_MESON_TAC[subgroup_of]]);;

(* ------------------------------------------------------------------------- *)
(* Maps ap a of a set xs, a in a group G, with ap (a b) = ap b o ap a and    *)
(* ap a = identity for a in a normal subgroup n: the quotient G/n acts on    *)
(* xs by ap of the inverse of a representative, and its orbits are the       *)
(* orbits of G.                                                              *)
(* ------------------------------------------------------------------------- *)

let mg_good_census_right_coset = prove
 (`!G n c r:A.
        r IN right_coset G n c <=> ?y. y IN n /\ r = group_mul G y c`,
  REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
  MESON_TAC[]);;

let QUOTIENT_GROUP_ACTION_OF_RIGHT_ACTION = prove
 (`!(G:A group) n (xs:B->bool) (ap:A->B->B).
        n normal_subgroup_of G /\
        (!a x. a IN group_carrier G /\ x IN xs ==> ap a x IN xs) /\
        (!x. x IN xs ==> ap (group_id G) x = x) /\
        (!a b x. a IN group_carrier G /\ b IN group_carrier G /\ x IN xs
                 ==> ap (group_mul G a b) x = ap b (ap a x)) /\
        (!a x. a IN n /\ x IN xs ==> ap a x = x)
        ==> (!c x. c IN group_carrier G /\ x IN xs
                   ==> ap (group_inv G (@d. d IN right_coset G n c)) x =
                       ap (group_inv G c) x) /\
            group_action (quotient_group G n) xs
                         (\g x. ap (group_inv G (@d. d IN g)) x) /\
            (!x y. x IN xs /\ y IN xs
                   ==> ((?g. g IN group_carrier(quotient_group G n) /\
                             ap (group_inv G (@d. d IN g)) x = y) <=>
                        (?a. a IN group_carrier G /\ ap a x = y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["nn"; "cl"; "one"; "mul"; "triv"] (CONJUNCTS th))) THEN
  USE_THEN "nn" (ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["s1"; "s2"; "s3"; "s4"]
          (CONJUNCTS(GEN_REWRITE_RULE I [subgroup_of] th)))) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?y:A. y IN n /\ (@d. d IN right_coset G n c) = group_mul G y c`
     (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
    THENL
     [REWRITE_TAC[GSYM mg_good_census_right_coset] THEN
      CONV_TAC SELECT_CONV THEN EXISTS_TAC `c:A` THEN
      MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "s1" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL] THEN
    USE_THEN "mul" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]) THEN
    USE_THEN "triv" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "s3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "cl" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "key") THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[group_action; QUOTIENT_GROUP] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "key" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "cl" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REMOVE_THEN "key" (MP_TAC o SPECL [`group_id G:A`; `x:B`]) THEN
      ASM_SIMP_TAC[RIGHT_COSET_ID; GROUP_ID; GROUP_INV_ID];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN X_GEN_TAC `d:A` THEN
      DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_SETMUL_RIGHT_COSET] THEN
      SUBGOAL_THEN `(ap:A->B->B) (group_inv G d) x IN xs` ASSUME_TAC THENL
       [USE_THEN "cl" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
        ALL_TAC] THEN
      USE_THEN "key" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL]) THEN
      ASM_SIMP_TAC[GROUP_INV_MUL] THEN
      USE_THEN "mul" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[EXISTS_IN_GSPEC] THEN
    EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    EXISTS_TAC `group_inv G c:A` THEN
    USE_THEN "key" (fun th -> ASM_SIMP_TAC[th; GROUP_INV; GROUP_INV_INV])]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 2: 1 + 1 = 0, -1 = 1, x + x = 0; the curve y^2 + y = x^3   *)
(* has discriminant -27 = 1 and j = 0.                                       *)
(* ------------------------------------------------------------------------- *)

let mg_good_census_char2 = prove
 (`!f:A ring.
        ring_char f = 2
        ==> ring_add f (ring_1 f) (ring_1 f) = ring_0 f /\
            ring_neg f (ring_1 f) = ring_1 f /\
            (!x. x IN ring_carrier f ==> ring_add f x x = ring_0 f)`,
  let lem1 = prove
   (`!f:A ring. ring_add f (ring_1 f) (ring_1 f) = ring_of_num f 2`,
    RING_TAC)
  and lem2 = prove
   (`!f x:A. x IN ring_carrier f
             ==> ring_add f x x = ring_mul f (ring_of_num f 2) x`,
    RING_TAC) in
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `f:A ring` lem1) THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_LNEG_UNIQUE THEN ASM_REWRITE_TAC[RING_1];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[lem2; RING_MUL_LZERO]]]);;

let EC_J0_MODEL_CHAR_TWO = prove
 (`!f:A ring.
        field f /\ ring_char f = 2
        ==> ~(ec_disc(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
              ring_0 f) /\
            ec_jinv(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
            ring_0 f`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_disc(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
    ring_neg f (ring_of_num f 27):A` ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_c4(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) = ring_0 f:A`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[ec_jinv] THEN
    REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_NEG; RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The automorphisms of y^2 + y = x^3 in characteristic 2: the (u,s^2,s,t)   *)
(* with u^3 = 1, s^4 + s = 0, t^2 + t = s^6.                                 *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_CHAR2_J0_MODEL = prove
 (`!f u r s t:A.
        field f /\ ring_char f = 2
        ==> ((u,r,s,t) IN
             ec_aut(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) <=>
             u IN ring_carrier f /\ s IN ring_carrier f /\
             t IN ring_carrier f /\ r = ring_pow f s 2 /\
             ring_pow f u 3 = ring_1 f /\
             ring_add f (ring_pow f s 4) s = ring_0 f /\
             ring_add f (ring_pow f t 2) t = ring_pow f s 6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_1 f:A`; `ring_0 f:A`; `ring_0 f:A`]
    EC_AUT_CHAR2_0) THEN
  ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_TRIPLE_THM; PAIR_EQ] THEN
  TRANS_TAC EQ_TRANS
   `(u:A) IN ring_carrier f /\ s IN ring_carrier f /\
    t IN ring_carrier f /\ r = ring_pow f s 2 /\
    ring_pow f u 3 = ring_1 f /\
    ring_add f (ring_pow f s 4) (ring_mul f (ring_1 f) s) =
    ring_mul f (ring_add f (ring_1 f) u) (ring_0 f) /\
    ring_add f (ring_pow f t 2) (ring_mul f (ring_1 f) t) =
    ring_add f (ring_mul f (ring_pow f s 2) (ring_0 f))
               (ring_pow f s 6)` THEN
  CONJ_TAC THENL [SMT_TAC[]; ALL_TAC] THEN
  MAP_EVERY ASM_CASES_TAC
   [`(u:A) IN ring_carrier f`; `(s:A) IN ring_carrier f`;
    `(t:A) IN ring_carrier f`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD;
               RING_1; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The sign (1,0,0,1): with the identity a normal subgroup of two elements   *)
(* of the group of the automorphisms; it acts on the points as the inverse.  *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_CHAR2_J0_SIGN = prove
 (`!f:A ring.
        field f /\ ring_char f = 2
        ==> {(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
             (ring_1 f,ring_0 f,ring_0 f,ring_1 f)} normal_subgroup_of
            ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) /\
            CARD {(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
                  (ring_1 f,ring_0 f,ring_0 f,ring_1 f)} = 2 /\
            (!P. P IN ec_points(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                                ring_0 f)
                 ==> ec_cov_point f (ring_1 f,ring_0 f,ring_0 f,ring_1 f) P =
                     group_inv (ec_group(f,ring_0 f,ring_0 f,ring_1 f,
                                         ring_0 f,ring_0 f)) P)`,
  let cen = prove
   (`!f u r s t:A.
        field f /\ u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ring_pow f u 3 = ring_1 f
        ==> ec_cov_mul f (u,r,s,t) (ring_1 f,ring_0 f,ring_0 f,ring_0 f) =
            ec_cov_mul f (ring_1 f,ring_0 f,ring_0 f,ring_0 f) (u,r,s,t) /\
            ec_cov_mul f (u,r,s,t) (ring_1 f,ring_0 f,ring_0 f,ring_1 f) =
            ec_cov_mul f (ring_1 f,ring_0 f,ring_0 f,ring_1 f) (u,r,s,t)`,
    REWRITE_TAC[ec_cov_mul; PAIR_EQ] THEN FIELD_TAC) in
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` mg_good_census_char2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "two")
   (CONJUNCTS_THEN2 (LABEL_TAC "neg1") (LABEL_TAC "dbl"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`;
    `ring_0 f:A`] EC_AUT_GROUP) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_1 f,ring_0 f,ring_0 f,ring_1 f:A) IN
    ec_aut(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_AUT_CHAR2_J0_MODEL; RING_0; RING_1; RING_POW_ZERO;
                 RING_POW_ONE; ARITH_EQ; RING_ADD_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_aut_group(f:A ring,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)`;
    `(ring_1 f,ring_0 f,ring_0 f,ring_1 f):A#A#A#A`]
   SUBGROUP_OF_INVOLUTION) THEN
  ASM_REWRITE_TAC[ec_cov_mul; PAIR_EQ] THEN
  ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_LID; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_0; RING_1] THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_OF_CENTRAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
                NOT_IN_EMPTY] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
    ASM_SIMP_TAC[EC_AUT_CHAR2_J0_MODEL] THEN STRIP_TAC THEN
    MATCH_MP_TAC cen THEN ASM_SIMP_TAC[RING_POW];
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; PAIR_EQ] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`;
      `ring_0 f:A`; `P:(A#A)option`] EC_COV_POINT_NEG_ONE) THEN
    ASM_REWRITE_TAC[RING_0; RING_1; RING_NEG_0]]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism (u,r,s,t) with u = 1 and s = 0 is the identity or the     *)
(* sign; so the square of an automorphism with u = 1 and the cube of one     *)
(* with u not 1 lie in the sign subgroup.                                    *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_CHAR2_J0_SQ_CUBE = prove
 (`!f u r s t:A.
        field f /\ ring_char f = 2 /\
        (u,r,s,t) IN ec_aut(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)
        ==> (u = ring_1 f
             ==> group_pow (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,
                                         ring_0 f,ring_0 f)) (u,r,s,t) 2 IN
                 {(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
                  (ring_1 f,ring_0 f,ring_0 f,ring_1 f)}) /\
            (~(u = ring_1 f)
             ==> group_pow (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,
                                         ring_0 f,ring_0 f)) (u,r,s,t) 3 IN
                 {(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
                  (ring_1 f,ring_0 f,ring_0 f,ring_1 f)})`,
  let tq = prove
   (`!f t:A.
        field f /\ t IN ring_carrier f /\
        ring_add f (ring_pow f t 2) t = ring_0 f
        ==> t = ring_0 f \/ t = ring_neg f (ring_1 f)`,
    FIELD_TAC)
  and cube = prove
   (`!f u s:A.
        field f /\ u IN ring_carrier f /\ s IN ring_carrier f /\
        ring_pow f u 3 = ring_1 f /\ ~(u = ring_1 f)
        ==> ring_mul f u (ring_mul f u u) = ring_1 f /\
            ring_add f s (ring_mul f u (ring_add f s (ring_mul f u s))) =
            ring_0 f`,
    FIELD_TAC) in
  let lemN = prove
   (`!f a:A#A#A#A.
        field f /\ ring_char f = 2 /\
        a IN ec_aut(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) /\
        FST a = ring_1 f /\ FST(SND(SND a)) = ring_0 f
        ==> a IN {(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
                  (ring_1 f,ring_0 f,ring_0 f,ring_1 f)}`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`f:A ring`; `u:A`; `r:A`; `s:A`; `t:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[EC_AUT_CHAR2_J0_MODEL] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["cu"; "cs"; "ct"; "rr"; "u3"; "s4"; "t2"; "u1"; "s0"]
          (CONJUNCTS th))) THEN
    MP_TAC(ISPEC `f:A ring` mg_good_census_char2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`f:A ring`; `t:A`] tq) THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ; RING_POW_ZERO;
                    ARITH_EQ]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let fth = el 0 ths and cth = el 1 ths and mth = el 2 ths in
    let rel = CONJUNCTS(REWRITE_RULE
     [MATCH_MP EC_AUT_CHAR2_J0_MODEL (CONJ fth cth)] mth) in
    MAP_EVERY ASSUME_TAC [fth; cth; mth; el 0 rel; el 1 rel; el 4 rel]) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`;
    `ring_0 f:A`] EC_AUT_GROUP) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  DISCH_THEN(fun ga ->
    SUBGOAL_THEN
     `(u,r,s,t:A) IN
      group_carrier(ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                                 ring_0 f))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[ga]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                              ring_0 f)) (u,r,s,t:A) 2 =
      group_mul (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                              ring_0 f)) (u,r,s,t) (u,r,s,t) /\
      group_pow (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                              ring_0 f)) (u,r,s,t:A) 3 =
      group_mul (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                              ring_0 f)) (u,r,s,t)
       (group_mul (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                                ring_0 f)) (u,r,s,t) (u,r,s,t))`
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
     [REWRITE_TAC[ARITH_RULE `3 = 1 + 2`] THEN
      ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; GROUP_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                              ring_0 f)) (u,r,s,t:A) (u,r,s,t) IN
      group_carrier(ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                                 ring_0 f)) /\
      group_mul (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                              ring_0 f)) (u,r,s,t:A)
       (group_mul (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                                ring_0 f)) (u,r,s,t) (u,r,s,t)) IN
      group_carrier(ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                                 ring_0 f))`
    MP_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    REWRITE_TAC[ga; ec_cov_mul] THEN STRIP_TAC) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [POP_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC lemN THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    MP_TAC(ISPEC `f:A ring` mg_good_census_char2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[RING_MUL_LID; RING_1; th]);
    MATCH_MP_TAC lemN THEN ASM_REWRITE_TAC[FST; SND] THEN
    MATCH_MP_TAC cube THEN ASM_REWRITE_TAC[]]);;

let EC_AUT_CHAR2_J0_SQ_OR_CUBE = prove
 (`!f c:A#A#A#A.
        field f /\ ring_char f = 2 /\
        c IN ec_aut(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)
        ==> group_pow (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                                    ring_0 f)) c 2 IN
            {(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
             (ring_1 f,ring_0 f,ring_0 f,ring_1 f)} \/
            group_pow (ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,
                                    ring_0 f)) c 3 IN
            {(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
             (ring_1 f,ring_0 f,ring_0 f,ring_1 f)}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP EC_AUT_CHAR2_J0_SQ_CUBE) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The census in characteristic 2.                                           *)
(* ------------------------------------------------------------------------- *)

let ORD_CENSUS_QEXP_FIELD_GAMMAH_OF_CHAR_TWO = prove
(`!M (H:num->bool) (k:A ring) s0.
     ~(M = 0) /\ zmod_unit_subgroup M H /\ ~(2 divides M) /\
     algebraically_closed_field k /\ ring_char k = 2 /\
     modular_jq k IN ring_carrier(qexp_function_field_c k (gammaH M H)) /\
     FINITE s0 /\
     (!w. w IN s0 <=>
          curve_place (k,qexp_function_field_c k (gammaH M H))
                      (laurent_const k) w /\
          &0 < curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k))
     ==> (!w. w IN s0
              ==> curve_ord (qexp_function_field_c k (gammaH M H)) w
                    (modular_jq k) = &1 \/
                  curve_ord (qexp_function_field_c k (gammaH M H)) w
                    (modular_jq k) = &3 \/
                  curve_ord (qexp_function_field_c k (gammaH M H)) w
                    (modular_jq k) = &4 \/
                  curve_ord (qexp_function_field_c k (gammaH M H)) w
                    (modular_jq k) = &6 \/
                  curve_ord (qexp_function_field_c k (gammaH M H)) w
                    (modular_jq k) = &12) /\
         isum s0
          (\w. curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k)) =
         &(CARD (group_cosets modular_group (gammaH M {u | ?t. t IN H /\
                                                 ((&u:int == &t) (mod &M) \/
                                                  (&u:int == -- &t)
                                                      (mod &M))}))) /\
         CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &1} +
         CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &3} +
         2 * CARD {w | w IN s0 /\
                       curve_ord (qexp_function_field_c k (gammaH M H)) w
                         (modular_jq k) = &4} +
         2 * CARD {w | w IN s0 /\
                       curve_ord (qexp_function_field_c k (gammaH M H)) w
                         (modular_jq k) = &6} +
         4 * CARD {w | w IN s0 /\
                       curve_ord (qexp_function_field_c k (gammaH M H)) w
                         (modular_jq k) = &12} =
         CARD {group_setmul modular_group
                 (right_coset modular_group (gammaH M H) x)
                 {group_zpow modular_group
                  (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN (:int)} |
               x IN group_carrier modular_group} /\
         CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &1} +
         3 * CARD {w | w IN s0 /\
                       curve_ord (qexp_function_field_c k (gammaH M H)) w
                         (modular_jq k) = &3} +
         2 * CARD {w | w IN s0 /\
                       curve_ord (qexp_function_field_c k (gammaH M H)) w
                         (modular_jq k) = &4} +
         4 * CARD {w | w IN s0 /\
                       curve_ord (qexp_function_field_c k (gammaH M H)) w
                         (modular_jq k) = &6} +
         6 * CARD {w | w IN s0 /\
                       curve_ord (qexp_function_field_c k (gammaH M H)) w
                         (modular_jq k) = &12} =
         CARD {group_setmul modular_group
                 (right_coset modular_group (gammaH M H) x)
                 {group_zpow modular_group sl2_s n | n IN (:int)} |
               x IN group_carrier modular_group}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
                       MP_TAC(last(CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` EC_J0_MODEL_CHAR_TWO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  DISCH_THEN(fun s0th ->
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`; `ring_0 k:A`; `ring_0 k:A`;
      `ring_1 k:A`; `ring_0 k:A`; `ring_0 k:A`;
      `s0:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`]
     TORSION_CLASSES_PLACES_OF_JINV_ZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0; RING_1] THEN ACCEPT_TAC s0th; ALL_TAC]) THEN
  DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "img")
    (CONJUNCTS_THEN2 (LABEL_TAC "sep0") (LABEL_TAC "eq")))) THEN
  SUBGOAL_THEN
   `ec_points(k:A ring,ring_0 k,ring_0 k,ring_1 k,ring_0 k,ring_0 k) =
    group_carrier(ec_group(k,ring_0 k,ring_0 k,ring_1 k,ring_0 k,
                           ring_0 k)) /\
    abelian_group(ec_group(k:A ring,ring_0 k,ring_0 k,ring_1 k,ring_0 k,
                           ring_0 k))`
  (CONJUNCTS_THEN2 (LABEL_TAC "pts") ASSUME_TAC) THENL
   [ASM_SIMP_TAC[EC_GROUP; ABELIAN_EC_GROUP; RING_0; RING_1]; ALL_TAC] THEN
  ABBREV_TAC
   `gr = ec_group(k:A ring,ring_0 k,ring_0 k,ring_1 k,ring_0 k,
                  ring_0 k)` THEN
  ABBREV_TAC
   `ga = ec_aut_group(k:A ring,ring_0 k,ring_0 k,ring_1 k,ring_0 k,
                      ring_0 k)` THEN
  ABBREV_TAC
   `hp = {u | ?t. t IN (H:num->bool) /\
                  ((&u:int == &t) (mod &M) \/
                   (&u:int == -- &t) (mod &M))}` THEN
  POP_ASSUM(LABEL_TAC "hpd") THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`; `hp:num->bool`]
    ZMOD_UNIT_SUBGROUP_PM_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "hp" THEN REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["h1"; "h2"; "h3"; "h4"] (CONJUNCTS th)))] THEN
  ABBREV_TAC
   `xp (s:(A#A)option->bool) <=>
    ?tq. tq IN group_carrier (gr:((A#A)option)group) /\
         group_element_order gr tq = M /\
         s = {group_pow gr tq u | u IN hp}` THEN
  POP_ASSUM(LABEL_TAC "xpd") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `?w:A. w IN ring_carrier k /\ ring_pow k w 3 = ring_1 k /\
          ~(w = ring_1 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `3`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A` o MATCH_MP (MESON[CARD_SUBSET;
      FINITE_SING; CARD_SING; HAS_SIZE; ARITH_RULE `~(3 <= 1)`]
     `!s a:A. s HAS_SIZE 3 ==> ~(s SUBSET {a})`) o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`;
    `(k,ring_0 k,ring_0 k,ring_1 k,ring_0 k,ring_0 k):A ring#A#A#A#A#A`]
    EC_AUT_CHAR2_0_POINT_MAPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgin")
   (CONJUNCTS_THEN2 (LABEL_TAC "ioin") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!a. a IN ec_aut(k:A ring,ring_0 k,ring_0 k,ring_1 k,ring_0 k,ring_0 k)
        ==> group_endomorphism (gr:((A#A)option)group) (ec_cov_point k a) /\
            group_monomorphism (gr,gr) (ec_cov_point k a)`
  (LABEL_TAC "aut") THENL
   [X_GEN_TAC `a:A#A#A#A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_1 k:A`; `ring_0 k:A`;
      `ring_0 k:A`; `a:A#A#A#A`] EC_AUT_POINTS) THEN
    ASM_REWRITE_TAC[RING_0; RING_1; group_automorphism; GROUP_ISOMORPHISM;
                    group_endomorphism; group_monomorphism] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x. xp s /\ x IN s
          ==> x IN group_carrier (gr:((A#A)option)group)`
  (LABEL_TAC "c0") THENL
   [USE_THEN "xpd" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MAP_EVERY X_GEN_TAC [`s:(A#A)option->bool`; `x:(A#A)option`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `tq:(A#A)option` STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a s. a IN ec_aut(k:A ring,ring_0 k,ring_0 k,ring_1 k,ring_0 k,
                      ring_0 k) /\ xp s
          ==> xp (IMAGE (ec_cov_point k a) s)`
  (LABEL_TAC "k1") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "xpd" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC TORSION_CLASS_IMAGE_IN THEN CONJ_TAC THENL
     [MGRO_USE_TAC "aut" [`a:A#A#A#A`] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `M:num`;
    `(k,ring_0 k,ring_0 k,ring_1 k,ring_0 k,ring_0 k):A ring#A#A#A#A#A`]
    EC_AUT_CHAR2_0_TORSION_BASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `p1:(A#A)option` (X_CHOOSE_THEN `q1:(A#A)option`
     (CONJUNCTS_THEN2 (LABEL_TAC "b1")
       (CONJUNCTS_THEN2 (LABEL_TAC "b1p") (LABEL_TAC "b1q")))))
   (X_CHOOSE_THEN `p2:(A#A)option` (X_CHOOSE_THEN `q2:(A#A)option`
     (CONJUNCTS_THEN2 (LABEL_TAC "b2")
       (CONJUNCTS_THEN2 (LABEL_TAC "b2p") (LABEL_TAC "b2q")))))) THEN
  MAP_EVERY (fun (l,pt,qt) ->
    MP_TAC(ISPECL
     [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_1 k:A`; `ring_0 k:A`;
      `ring_0 k:A`; `M:num`; pt; qt] EC_TORSION_BASIS_GROUP_FORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0; RING_1]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC l))
   ["bg1",`p1:(A#A)option`,`q1:(A#A)option`;
    "bg2",`p2:(A#A)option`,`q2:(A#A)option`] THEN
  MAP_EVERY (fun (l,cnt,pt,qt,at) ->
    MP_TAC(ISPECL
     [`gr:((A#A)option)group`; `M:num`; `H:num->bool`; pt; qt;
      mk_comb(`ec_cov_point (k:A ring)`,at)] cnt) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MGRO_USE_TAC "aut" [at] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC l))
   ["cst",mg_good_census_fixst,`p1:(A#A)option`,`q1:(A#A)option`,
    `(w,ring_0 k,ring_0 k,ring_0 k):A#A#A#A`;
    "cs",mg_good_census_fixs,`p2:(A#A)option`,`q2:(A#A)option`,
    `(ring_1 k,ring_1 k,ring_1 k,w):A#A#A#A`] THEN
  MP_TAC(ISPEC `k:A ring` EC_AUT_CHAR2_J0_SIGN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nn")
   (CONJUNCTS_THEN2 (LABEL_TAC "cn") (LABEL_TAC "ngp"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_1 k:A`; `ring_0 k:A`;
    `ring_0 k:A`] EC_AUT_GROUP) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gc")
   (CONJUNCTS_THEN2 (LABEL_TAC "gi")
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "gm")))) THEN
  MP_TAC(ISPECL
   [`ga:(A#A#A#A)group`;
    `{(ring_1 k,ring_0 k,ring_0 k,ring_0 k),
      (ring_1 k,ring_0 k,ring_0 k,ring_1 k:A)}`]
   QUOTIENT_GROUP_ORDER_TWELVE_SQ_CUBE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_1 k:A`; `ring_0 k:A`;
      `ring_0 k:A`] EC_AUT_CHAR2_0_CARD) THEN
    ASM_REWRITE_TAC[RING_0; RING_1] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `c:A#A#A#A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A#A#A#A`] EC_AUT_CHAR2_J0_SQ_OR_CUBE) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q1")
     (CONJUNCTS_THEN2 (LABEL_TAC "q2") (LABEL_TAC "q3")))] THEN
  ABBREV_TAC
   `sn = {(ring_1 k,ring_0 k,ring_0 k,ring_0 k),
          (ring_1 k,ring_0 k,ring_0 k,ring_1 k:A)}` THEN
  POP_ASSUM(LABEL_TAC "snd") THEN
  SUBGOAL_THEN
   `!a. a IN ec_aut(k:A ring,ring_0 k,ring_0 k,ring_1 k,ring_0 k,ring_0 k)
        ==> a IN ec_covs k`
  (LABEL_TAC "cv") THENL
   [REWRITE_TAC[IN_EC_AUT_GEN] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. xp s
        ==> IMAGE (ec_cov_point (k:A ring)
                    (ring_1 k,ring_0 k,ring_0 k,ring_0 k)) s = s`
  (LABEL_TAC "id1") THENL
   [X_GEN_TAC `s:(A#A)option->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:(A#A)option. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
    X_GEN_TAC `x:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_1 k:A`; `ring_0 k:A`;
      `ring_0 k:A`; `x:(A#A)option`] EC_COV_POINT_ONE) THEN
    ASM_REWRITE_TAC[RING_0; RING_1] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "c0" MATCH_MP_TAC THEN
    EXISTS_TAC `s:(A#A)option->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. xp s
        ==> IMAGE (ec_cov_point (k:A ring)
                    (ring_1 k,ring_0 k,ring_0 k,ring_1 k)) s = s`
  (LABEL_TAC "id2") THENL
   [X_GEN_TAC `s:(A#A)option->bool` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `IMAGE (group_inv (gr:((A#A)option)group)) s` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `x:(A#A)option` THEN
      DISCH_TAC THEN USE_THEN "ngp" MATCH_MP_TAC THEN
      USE_THEN "c0" MATCH_MP_TAC THEN
      EXISTS_TAC `s:(A#A)option->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC TORSION_CLASS_INV THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `hp:num->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ga:(A#A#A#A)group`; `sn:A#A#A#A->bool`; `{s:(A#A)option->bool | xp s}`;
    `\a:A#A#A#A. IMAGE (ec_cov_point (k:A ring) a)`]
   QUOTIENT_GROUP_ACTION_OF_RIGHT_ACTION) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "nn" ACCEPT_TAC;
      USE_THEN "gc" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "k1" ACCEPT_TAC;
      USE_THEN "gi" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "id1" ACCEPT_TAC;
      USE_THEN "gc" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "gm" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY X_GEN_TAC
       [`a:A#A#A#A`; `b:A#A#A#A`; `s:(A#A)option->bool`] THEN
      STRIP_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
      MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `x:(A#A)option` THEN
      DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_1 k:A`; `ring_0 k:A`;
        `ring_0 k:A`; `a:A#A#A#A`; `b:A#A#A#A`; `x:(A#A)option`]
       EC_COV_POINT_MUL) THEN
      ASM_REWRITE_TAC[RING_0; RING_1] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "cv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "cv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "c0" MATCH_MP_TAC THEN
        EXISTS_TAC `s:(A#A)option->bool` THEN ASM_REWRITE_TAC[]];
      USE_THEN "snd" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
      CONJ_TAC THENL
       [USE_THEN "id1" ACCEPT_TAC; USE_THEN "id2" ACCEPT_TAC]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "key")
     (CONJUNCTS_THEN2 (LABEL_TAC "act") (LABEL_TAC "orb")))] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  MAP_EVERY (fun (l,ut,rt,st,tt,m) ->
    let at = mk_pair(ut,mk_pair(rt,mk_pair(st,tt))) in
    MP_TAC(ISPECL [`ga:(A#A#A#A)group`; `sn:A#A#A#A->bool`; at]
      QUOTIENT_GROUP_INV_COSET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; ut; rt; st; tt] EC_AUT_CHAR2_J0_SQ_CUBE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC (l^"c"))
     (CONJUNCTS_THEN2 MP_TAC (MP_TAC o SPEC m))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC (l^"p")) THEN
    ANTS_TAC THENL
     [USE_THEN "snd" (fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ];
      DISCH_THEN(LABEL_TAC (l^"n"))] THEN
    MP_TAC(ISPECL [`ga:(A#A#A#A)group`; at] GROUP_INV) THEN
    MP_TAC(ISPECL [`ga:(A#A#A#A)group`; at] GROUP_INV_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC (l^"ii")) THEN DISCH_THEN(LABEL_TAC (l^"i")))
   ["g2",`ring_1 k:A`,`ring_1 k:A`,`ring_1 k:A`,`w:A`,`2`;
    "g3",`w:A`,`ring_0 k:A`,`ring_0 k:A`,`ring_0 k:A`,`3`] THEN
  SUBGOAL_THEN
   `!x y. xp x /\ xp y
          ==> ((plc:((A#A)option->bool)->
                    (((1->num)->A)#((1->num)->A)->bool)->bool) x = plc y <=>
               ?g. g IN group_carrier(quotient_group ga sn) /\
                   IMAGE (ec_cov_point (k:A ring)
                           (group_inv ga (@d. d IN g))) x = y)`
  (LABEL_TAC "orbq") THENL
   [MAP_EVERY X_GEN_TAC [`x:(A#A)option->bool`; `y:(A#A)option->bool`] THEN
    STRIP_TAC THEN
    MGRO_USE_TAC "sep0" [`x:(A#A)option->bool`; `y:(A#A)option->bool`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MGRO_USE_TAC "orb" [`x:(A#A)option->bool`; `y:(A#A)option->bool`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (l,cl,at) ->
    let it = mk_comb(`group_inv (ga:(A#A#A#A)group)`,at) in
    let lhs = subst [it,`iv:A#A#A#A`]
     `{x | xp x /\
           IMAGE (ec_cov_point (k:A ring)
                   (group_inv ga (@d. d IN right_coset ga sn iv))) x =
           x}`
    and rhs = subst [at,`av:A#A#A#A`]
     `{s | xp s /\ IMAGE (ec_cov_point (k:A ring) av) s = s}` in
    SUBGOAL_THEN (mk_eq(lhs,rhs))
     (fun th -> USE_THEN cl (fun cth ->
        LABEL_TAC l (REWRITE_RULE[GSYM th] cth))) THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `s:(A#A)option->bool` THEN
      ASM_CASES_TAC `(xp:((A#A)option->bool)->bool) s` THEN
      ASM_REWRITE_TAC[] THEN
      MGRO_USE_TAC "key" [it; `s:(A#A)option->bool`] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC])
   ["ds","cs",`(ring_1 k,ring_1 k,ring_1 k,w):A#A#A#A`;
    "dst","cst",`(w,ring_0 k,ring_0 k,ring_0 k):A#A#A#A`] THEN
  MP_TAC(ISPECL
   [`gr:((A#A)option)group`; `M:num`; `H:num->bool`; `p1:(A#A)option`;
    `q1:(A#A)option`] mg_good_census_index) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "idx")) THEN
  MP_TAC(ISPECL
   [`quotient_group (ga:(A#A#A#A)group) sn`;
    `{s:(A#A)option->bool | xp s}`;
    `\g x. IMAGE (ec_cov_point (k:A ring)
                   (group_inv ga (@d. d IN g))) x`;
    `plc:((A#A)option->bool)->
         (((1->num)->A)#((1->num)->A)->bool)->bool`;
    `s0:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`;
    `\w. curve_ord (qexp_function_field_c k (gammaH M H)) w
                   (modular_jq (k:A ring))`;
    `right_coset ga sn
      (group_inv ga (ring_1 k,ring_1 k,ring_1 k,w):A#A#A#A)`;
    `right_coset ga sn
      (group_inv ga (w,ring_0 k,ring_0 k,ring_0 k):A#A#A#A)`;
    `CARD {group_setmul modular_group
             (right_coset modular_group (gammaH M H) x)
             {group_zpow modular_group sl2_s n | n IN (:int)} |
           x IN group_carrier modular_group}`;
    `CARD {group_setmul modular_group
             (right_coset modular_group (gammaH M H) x)
             {group_zpow modular_group
              (ring_matrix_mul integer_ring sl2_s sl2_t)
              n | n IN (:int)} |
           x IN group_carrier modular_group}`;
    `CARD (group_cosets modular_group (gammaH M hp))`]
    CENSUS_OF_ORDER_TWELVE_ORBITS) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   (map (fun l -> USE_THEN l MATCH_ACCEPT_TAC)
     ["q1"; "q2"; "q3"; "fin"; "act"; "orbq"; "img"; "eq";
      "g2c"; "g2n"; "g2p"; "g3c"; "g3n"; "g3p"; "idx"; "ds"; "dst"]));;

the_interface := mg_good_census2_saved_interface;;
type_invention_error := mg_good_census2_saved_tie;;
