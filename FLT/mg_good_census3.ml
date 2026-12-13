(* ========================================================================= *)
(* The zeros of j on the q-expansion function field of Gamma_H(M) over an    *)
(* algebraically closed field of characteristic 3, M prime to 3: their       *)
(* orders are 1, 2, 3 or 6; the orders add up to the index of the group of   *)
(* the matrices x with x or -x in Gamma_H(M); and the numbers n_e of the     *)
(* zeros of order e satisfy                                                  *)
(*   n_1 + 2 n_2 + n_3 + 2 n_6 = #(Gamma_H(M) \ SL2(Z) / <S T>),             *)
(*   n_1 + n_2 + 2 n_3 + 3 n_6 = #(Gamma_H(M) \ SL2(Z) / <S>).               *)
(*                                                                           *)
(* The zeros are the classes of the points of order M of the curve           *)
(* y^2 = x^3 - x (j = 0) modulo its automorphisms, a zero having as its      *)
(* order the number of the classes over it. Modulo sign the automorphisms    *)
(* are the six words in alpha (of square -1) and beta (beta^2 + beta + 1 =   *)
(* 0): a dihedral action of order six on the classes, whose orbits have 1,   *)
(* 2, 3 or 6 elements, with the fixed classes of alpha and of beta counted   *)
(* by the orbit sizes. A basis (P, beta P) of the M-torsion identifies the   *)
(* classes with the cosets of the group above and beta with S T, a basis     *)
(* (P, alpha P) alpha with S (the file on torsion classes); counting the     *)
(* orbits of S T and of S gives the two double coset numbers.                *)
(*                                                                           *)
(* The first part is general: the sum over the fibres of a map, the count    *)
(* by values, and the census of a dihedral action of order six on a finite   *)
(* set, in the form used here; then the classes of a curve with j = 0 as     *)
(* the zeros of j (TORSION_CLASSES_PLACES_OF_JINV_ZERO), used again in       *)
(* characteristic 2.                                                         *)
(* ========================================================================= *)

let mg_good_census3_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_mod_descent.ml";;
type_invention_error := false;;
needs "FLT/ecautstab.ml";;
type_invention_error := false;;
needs "FLT/dihedralcensus.ml";;
type_invention_error := false;;
needs "FLT/mg_ram_orbits.ml";;
type_invention_error := false;;
needs "FLT/curveprolong.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "Elliptic/ecjinv.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/coprimelift.ml";;
type_invention_error := false;;
needs "FLT/mg_good_orbcount.ml";;
type_invention_error := true;;

let mg_good_census3_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The elements of a finite set with a property, counted fibre by fibre      *)
(* of a map; two disjoint values; a sum by its values.                       *)
(* ------------------------------------------------------------------------- *)

let CARD_RESTRICT_NSUM_FIBRES = prove
 (`!(f:A->B) (P:A->bool) s.
        FINITE s
        ==> CARD {x | x IN s /\ P x} =
            nsum (IMAGE f s) (\y. CARD {x | x IN s /\ f x = y /\ P x})`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; NSUM_RESTRICT_SET] THEN
  MP_TAC(ISPECL [`f:A->B`; `\x:A. if P x then 1 else 0`; `s:A->bool`]
    NSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[NSUM_RESTRICT_SET] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `(f:A->B) x = y` THEN ASM_REWRITE_TAC[]);;

let CARD_RESTRICT_DISJ = prove
 (`!(s:A->bool) (c:A->num) i j.
        FINITE s /\ ~(i = j)
        ==> CARD {w | w IN s /\ (c w = i \/ c w = j)} =
            CARD {w | w IN s /\ c w = i} + CARD {w | w IN s /\ c w = j}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{w:A | w IN s /\ (c w = i \/ c w = j:num)} =
    {w | w IN s /\ c w = i} UNION {w | w IN s /\ c w = j}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC CARD_UNION THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[]]);;

let mg_good_census_values_tac =
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; NSUM_RESTRICT_SET;
               GSYM NSUM_LMUL; GSYM NSUM_ADD] THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `w:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV;;

let NSUM_VALUES_1_2_3_6 = prove
 (`!(s:A->bool) (c:A->num).
        FINITE s /\
        (!w. w IN s ==> c w = 1 \/ c w = 2 \/ c w = 3 \/ c w = 6)
        ==> nsum s c =
            CARD {w | w IN s /\ c w = 1} + 2 * CARD {w | w IN s /\ c w = 2} +
            3 * CARD {w | w IN s /\ c w = 3} +
            6 * CARD {w | w IN s /\ c w = 6}`,
  mg_good_census_values_tac);;

let mg_good_census_isum = prove
 (`!s (f:A->num). FINITE s ==> isum s (\x. &(f x)) = &(nsum s f)`,
  GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[ISUM_CLAUSES; NSUM_CLAUSES; GSYM INT_OF_NUM_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The census of a dihedral action of order six: a finite set xs with maps   *)
(* a, b (a^2 = 1, b^3 = 1, a b = b^2 a), a map plc onto s0 whose fibres are  *)
(* the orbits, e w the size of the fibre over w, and two numbers dS, dST     *)
(* with 2 dS = #xs + #Fix(a), 3 dST = #xs + 2 #Fix(b).                       *)
(* ------------------------------------------------------------------------- *)

let CENSUS_OF_DIHEDRAL_THREE_ORBITS = prove
 (`!(xs:B->bool) (a:B->B) (b:B->B) (plc:B->C) (s0:C->bool) (e:C->int)
    dS dST ix.
        FINITE xs /\
        (!x. x IN xs ==> a x IN xs) /\ (!x. x IN xs ==> b x IN xs) /\
        (!x. x IN xs ==> a(a x) = x) /\
        (!x. x IN xs ==> b(b(b x)) = x) /\
        (!x. x IN xs ==> a(b x) = b(b(a x))) /\
        (!x y. x IN xs /\ y IN xs
               ==> (plc x = plc y <=>
                    y = x \/ y = a x \/ y = b x \/ y = b(b x) \/
                    y = a(b x) \/ y = a(b(b x)))) /\
        IMAGE plc xs = s0 /\
        (!x. x IN xs
             ==> e(plc x) = &(CARD {y | y IN xs /\ plc y = plc x})) /\
        CARD xs = ix /\
        2 * dS = CARD xs + CARD {x | x IN xs /\ a x = x} /\
        3 * dST = CARD xs + 2 * CARD {x | x IN xs /\ b x = x}
        ==> (!w. w IN s0 ==> e w = &1 \/ e w = &2 \/ e w = &3 \/ e w = &6) /\
            isum s0 e = &ix /\
            CARD {w | w IN s0 /\ e w = &1} +
            2 * CARD {w | w IN s0 /\ e w = &2} +
            CARD {w | w IN s0 /\ e w = &3} +
            2 * CARD {w | w IN s0 /\ e w = &6} = dST /\
            CARD {w | w IN s0 /\ e w = &1} +
            CARD {w | w IN s0 /\ e w = &2} +
            2 * CARD {w | w IN s0 /\ e w = &3} +
            3 * CARD {w | w IN s0 /\ e w = &6} = dS`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["finX"; "amap"; "bmap"; "aa"; "bbb"; "ab"; "sep"; "img"; "eq";
         "mu"; "ds"; "dst"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`xs:B->bool`; `a:B->B`; `b:B->B`; `plc:B->C`; `s0:C->bool`]
    ORBIT_CENSUS_OF_DIHEDRAL_THREE_RELATIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1")
   (CONJUNCTS_THEN2 (LABEL_TAC "d2") (LABEL_TAC "d3"))) THEN
  SUBGOAL_THEN `FINITE(s0:C->bool)` (LABEL_TAC "fins") THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN s0 ==> ?x:B. x IN xs /\ (plc:B->C) x = w`
  (LABEL_TAC "onto") THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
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
  SUBGOAL_THEN
   `!w. w IN s0
        ==> CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 1 \/
            CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 2 \/
            CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 3 \/
            CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 6`
  (LABEL_TAC "cw") THENL
   [X_GEN_TAC `w:C` THEN DISCH_TAC THEN
    MGRO_USE_TAC "onto" [`w:C`] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    USE_THEN "d1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`plc:B->C`; `\x:B. T`; `xs:B->bool`]
    CARD_RESTRICT_NSUM_FIBRES) THEN
  ASM_REWRITE_TAC[SET_RULE `{x:B | x IN s} = s`] THEN
  DISCH_THEN(LABEL_TAC "fx") THEN
  MP_TAC(ISPECL [`s0:C->bool`;
                 `\w:C. CARD {y:B | y IN xs /\ (plc:B->C) y = w}`]
    NSUM_VALUES_1_2_3_6) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "e2")] THEN
  MP_TAC(ISPECL [`s0:C->bool`;
                 `\w:C. CARD {y:B | y IN xs /\ (plc:B->C) y = w}`;
                 `1`; `3`] CARD_RESTRICT_DISJ) THEN
  REWRITE_TAC[ARITH_EQ] THEN ANTS_TAC THENL
   [USE_THEN "fins" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "e3")] THEN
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
    USE_THEN "cw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `isum s0 (\w:C. &(CARD {y:B | y IN xs /\ (plc:B->C) y = w}):int)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[] THEN
      USE_THEN "ew" ACCEPT_TAC;
      USE_THEN "fins" (fun th -> SIMP_TAC[th; mg_good_census_isum]) THEN
      REWRITE_TAC[INT_OF_NUM_EQ] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "fx" ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`n1 = CARD {w:C | w IN s0 /\
                     CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 1}`;
    `n2 = CARD {w:C | w IN s0 /\
                     CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 2}`;
    `n3 = CARD {w:C | w IN s0 /\
                     CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 3}`;
    `n6 = CARD {w:C | w IN s0 /\
                     CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 6}`;
    `n13 = CARD {w:C | w IN s0 /\
                      (CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 1 \/
                       CARD {y:B | y IN xs /\ (plc:B->C) y = w} = 3)}`;
    `tot = nsum s0 (\w:C. CARD {y:B | y IN xs /\ (plc:B->C) y = w})`;
    `fa = CARD {x:B | x IN xs /\ a x = x}`;
    `fb = CARD {x:B | x IN xs /\ b x = x}`] THEN
  MAP_EVERY (fun l -> USE_THEN l MP_TAC)
   ["e2"; "fx"; "e3"; "d2"; "d3"; "mu"; "ds"; "dst"] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Curves: the classes in two notations; a torsion basis of a curve as a     *)
(* basis of the M-torsion of its group of points.                            *)
(* ------------------------------------------------------------------------- *)

let TORSION_CLASS_FORM = prove
 (`!(G:A group) tq M (H:num->bool).
        {group_pow G tq u |
         u | ?t. t IN H /\
                 ((&u:int == &t) (mod &M) \/ (&u:int == -- &t) (mod &M))} =
        {group_pow G tq u |
         u IN {u | ?t. t IN H /\
                       ((&u:int == &t) (mod &M) \/
                        (&u:int == -- &t) (mod &M))}}`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM]);;

let EC_TORSION_BASIS_GROUP_FORM = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
        ==> P IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) P n =
            group_id (ec_group(f,a1,a2,a3,a4,a6)) /\
            Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q n =
            group_id (ec_group(f,a1,a2,a3,a4,a6)) /\
            (!R. R IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
                 group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n =
                 group_id (ec_group(f,a1,a2,a3,a4,a6))
                 ==> ?!c. FST c < n /\ SND c < n /\
                          R = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                               (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P
                                          (FST c))
                               (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q
                                          (SND c)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
                       MP_TAC(last(CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
  REWRITE_TAC[ec_torsion_basis; ec_tors; IN_ELIM_THM] THEN
  REWRITE_TAC[IN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of j as the classes of the points of order M of a curve with    *)
(* j = 0, modulo its automorphisms: a map plc from the classes onto the      *)
(* zeros whose fibres are the orbits of the automorphisms, the order of j    *)
(* at plc s being the number of the classes in the fibre of s.               *)
(* ------------------------------------------------------------------------- *)

let TORSION_CLASSES_PLACES_OF_JINV_ZERO = prove
 (`!(k:A ring) M (H:num->bool) a1 a2 a3 a4 a6 s0.
     algebraically_closed_field k /\ ~(M = 0) /\
     ~(ring_char k divides M) /\ zmod_unit_subgroup M H /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc (k,a1,a2,a3,a4,a6) = ring_0 k) /\
     ec_jinv (k,a1,a2,a3,a4,a6) = ring_0 k /\
     modular_jq k IN ring_carrier(qexp_function_field_c k (gammaH M H)) /\
     FINITE s0 /\
     (!w. w IN s0 <=>
          curve_place (k,qexp_function_field_c k (gammaH M H))
                      (laurent_const k) w /\
          &0 < curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (modular_jq k))
     ==> ?plc.
           IMAGE plc
            {s | ?tq. tq IN group_carrier (ec_group (k,a1,a2,a3,a4,a6)) /\
                      group_element_order (ec_group (k,a1,a2,a3,a4,a6)) tq =
                      M /\
                      s = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) tq u |
                           u IN {u | ?t. t IN H /\
                                         ((&u:int == &t) (mod &M) \/
                                          (&u:int == -- &t) (mod &M))}}} =
           s0 /\
           (!s s'.
              s IN
              {s | ?tq. tq IN group_carrier (ec_group (k,a1,a2,a3,a4,a6)) /\
                        group_element_order (ec_group (k,a1,a2,a3,a4,a6)) tq =
                        M /\
                        s = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) tq u |
                             u IN {u | ?t. t IN H /\
                                           ((&u:int == &t) (mod &M) \/
                                            (&u:int == -- &t) (mod &M))}}} /\
              s' IN
              {s | ?tq. tq IN group_carrier (ec_group (k,a1,a2,a3,a4,a6)) /\
                        group_element_order (ec_group (k,a1,a2,a3,a4,a6)) tq =
                        M /\
                        s = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) tq u |
                             u IN {u | ?t. t IN H /\
                                           ((&u:int == &t) (mod &M) \/
                                            (&u:int == -- &t) (mod &M))}}}
              ==> (plc s = plc s' <=>
                   ?c. c IN ec_aut (k,a1,a2,a3,a4,a6) /\
                       IMAGE (ec_cov_point k c) s = s')) /\
           (!s. s IN
                {s | ?tq. tq IN group_carrier (ec_group (k,a1,a2,a3,a4,a6)) /\
                          group_element_order (ec_group (k,a1,a2,a3,a4,a6))
                                              tq = M /\
                          s = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) tq u |
                               u IN {u | ?t. t IN H /\
                                             ((&u:int == &t) (mod &M) \/
                                              (&u:int == -- &t) (mod &M))}}}
                ==> curve_ord (qexp_function_field_c k (gammaH M H)) (plc s)
                              (modular_jq k) =
                    &(CARD
                       {s' | s' IN
                             {s | ?tq. tq IN group_carrier
                                               (ec_group (k,a1,a2,a3,a4,a6)) /\
                                       group_element_order
                                        (ec_group (k,a1,a2,a3,a4,a6)) tq = M /\
                                       s = {group_pow
                                             (ec_group (k,a1,a2,a3,a4,a6))
                                             tq u |
                                            u IN {u | ?t. t IN H /\
                                                          ((&u:int == &t)
                                                           (mod &M) \/
                                                           (&u:int == -- &t)
                                                           (mod &M))}}} /\
                             plc s' = plc s}))`,
  let ecg = prove
   (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f
        ==> ec_points(f,a1,a2,a3,a4,a6) =
            group_carrier(ec_group(f,a1,a2,a3,a4,a6))`,
    SIMP_TAC[EC_GROUP]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
                       MP_TAC(last(CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `modular_jq (k:A ring) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field (k:A ring)`;
      `IMAGE (laurent_const k) (ring_carrier k) UNION
       int_form_ratios_c (k:A ring) (gammaH M H)`]
     RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (laurent_field k) (modular_jq k)
             (laurent_const k (ring_0 k)) = modular_jq (k:A ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_SUB_RZERO];
    ALL_TAC] THEN
  DISCH_THEN(fun s0th ->
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
      `a6:A`; `s0:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`]
     EXISTS_ORBITMAP_TORSION_ORBIT_PLACES_QEXP_FIELD_GAMMAH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ACCEPT_TAC s0th; ALL_TAC]) THEN
  DISCH_THEN(CHOOSE_THEN (CHOOSE_THEN (fun th ->
    MP_TAC(REWRITE_RULE[CONJUNCT1 th] (CONJUNCT2 th))))) THEN
  ASM_SIMP_TAC[ecg; TORSION_CLASS_FORM] THEN
  ABBREV_TAC
   `hp = {u | ?t. t IN (H:num->bool) /\
                  ((&u:int == &t) (mod &M) \/
                   (&u:int == -- &t) (mod &M))}` THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`; `hp:num->bool`]
    ZMOD_UNIT_SUBGROUP_PM_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "hp" THEN REWRITE_TAC[IN_ELIM_THM];
    STRIP_TAC] THEN
  ABBREV_TAC
   `xp (s:(A#A)option->bool) <=>
    ?tq. tq IN group_carrier (ec_group (k:A ring,a1,a2,a3,a4,a6)) /\
         group_element_order (ec_group (k,a1,a2,a3,a4,a6)) tq = M /\
         s = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) tq u | u IN hp}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "o2") (CONJUNCTS_THEN2
   (LABEL_TAC "o3") (CONJUNCTS_THEN2 (LABEL_TAC "o4") (LABEL_TAC "o5")))) THEN
  W(fun (asl,w) ->
      EXISTS_TAC(mk_var("plc",type_of(fst(dest_exists w))))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    USE_THEN "o2" (fun o2 -> USE_THEN "o3" (fun o3 -> MESON_TAC[o2; o3]));
    MAP_EVERY X_GEN_TAC
     [`s:(A#A)option->bool`; `s':(A#A)option->bool`] THEN
    STRIP_TAC THEN
    MGRO_USE_TAC "o4"
     [`s:(A#A)option->bool`; `s':(A#A)option->bool`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CONJ_ASSOC; GSYM IN_EC_AUT_GEN] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `c:A#A#A#A`] EC_AUT_POINTS) THEN
    ASM_REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`ec_group (k:A ring,a1,a2,a3,a4,a6)`; `M:num`; `hp:num->bool`]
       TORSION_CLASS_IMAGE_EQ) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
      MESON_TAC[]];
    USE_THEN "o5" MATCH_ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Two remarks on groups, and the three counts of the file on torsion        *)
(* classes with the classes written over the set of residues.                *)
(* ------------------------------------------------------------------------- *)

let GROUP_MUL_CYCLE_EQ = prove
 (`!G (a:A) b c d.
        a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G /\
        group_mul G (group_mul G c b) a = group_id G /\
        group_mul G (group_mul G d c) b = group_id G
        ==> d = a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G (group_mul G (group_mul G d c) b) a:A` THEN
    CONJ_TAC THENL
     [MP_TAC(el 4 ths) THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_MUL_RID];
      REWRITE_TAC[el 5 ths] THEN ASM_SIMP_TAC[GROUP_MUL_LID]]));;

let GROUP_MUL_TRIPLE_ID_EQ = prove
 (`!G (a:A) b c.
        a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\
        group_mul G (group_mul G c b) a = group_id G
        ==> c = group_mul G (group_inv G a) (group_inv G b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `c:A`; `group_mul G b a:A`]
    GROUP_RINV_UNIQUE) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV_MUL] THEN
  MESON_TAC[]);;

let mg_good_census_index =
  REWRITE_RULE[TORSION_CLASS_FORM] TORSION_CLASSES_CARD_INDEX;;
let mg_good_census_fixs =
  REWRITE_RULE[TORSION_CLASS_FORM] TORSION_CLASSES_FIXED_S_COUNT;;
let mg_good_census_fixst =
  REWRITE_RULE[TORSION_CLASS_FORM] TORSION_CLASSES_FIXED_ST_COUNT;;

(* ------------------------------------------------------------------------- *)
(* The census for a dicyclic group of automorphisms, without curves: an      *)
(* abelian group G with a basis of G[M], M prime to 3, endomorphisms alpha   *)
(* and beta with alpha^2 = -1, beta^2 + beta + 1 = 0, alpha beta = beta^2    *)
(* alpha, and a map plc on the classes whose fibres are the orbits of the    *)
(* six words in alpha and beta, e (plc s) being the size of the fibre of s.  *)
(* ------------------------------------------------------------------------- *)

let TORSION_CLASSES_CENSUS_DICYCLIC = prove
 (`!(G:A group) M (H:num->bool) alpha beta P Q (plc:(A->bool)->C) s0
    (e:C->int).
     abelian_group G /\ zmod_unit_subgroup M H /\ ~(3 divides M) /\
     P IN group_carrier G /\ group_pow G P M = group_id G /\
     Q IN group_carrier G /\ group_pow G Q M = group_id G /\
     (!R. R IN group_carrier G /\ group_pow G R M = group_id G
          ==> ?!c. FST c < M /\ SND c < M /\
                   R = group_mul G (group_pow G P (FST c))
                                   (group_pow G Q (SND c))) /\
     group_endomorphism G alpha /\ group_endomorphism G beta /\
     (!x. x IN group_carrier G ==> alpha(alpha x) = group_inv G x) /\
     (!x. x IN group_carrier G
          ==> group_mul G (group_mul G (beta(beta x)) (beta x)) x =
              group_id G) /\
     (!x. x IN group_carrier G ==> alpha(beta x) = beta(beta(alpha x))) /\
     IMAGE plc
      {s | ?tq. tq IN group_carrier G /\ group_element_order G tq = M /\
                s = {group_pow G tq u |
                     u IN {u | ?t. t IN H /\
                                   ((&u:int == &t) (mod &M) \/
                                    (&u:int == -- &t) (mod &M))}}} = s0 /\
     (!s s'.
        s IN
        {s | ?tq. tq IN group_carrier G /\ group_element_order G tq = M /\
                  s = {group_pow G tq u |
                       u IN {u | ?t. t IN H /\
                                     ((&u:int == &t) (mod &M) \/
                                      (&u:int == -- &t) (mod &M))}}} /\
        s' IN
        {s | ?tq. tq IN group_carrier G /\ group_element_order G tq = M /\
                  s = {group_pow G tq u |
                       u IN {u | ?t. t IN H /\
                                     ((&u:int == &t) (mod &M) \/
                                      (&u:int == -- &t) (mod &M))}}}
        ==> (plc s = plc s' <=>
             s' = s \/ s' = IMAGE alpha s \/ s' = IMAGE beta s \/
             s' = IMAGE beta (IMAGE beta s) \/
             s' = IMAGE alpha (IMAGE beta s) \/
             s' = IMAGE alpha (IMAGE beta (IMAGE beta s)))) /\
     (!s. s IN
          {s | ?tq. tq IN group_carrier G /\ group_element_order G tq = M /\
                    s = {group_pow G tq u |
                         u IN {u | ?t. t IN H /\
                                       ((&u:int == &t) (mod &M) \/
                                        (&u:int == -- &t) (mod &M))}}}
          ==> e (plc s) =
              &(CARD
                 {s' | s' IN
                       {s | ?tq. tq IN group_carrier G /\
                                 group_element_order G tq = M /\
                                 s = {group_pow G tq u |
                                      u IN {u | ?t. t IN H /\
                                                    ((&u:int == &t)
                                                     (mod &M) \/
                                                     (&u:int == -- &t)
                                                     (mod &M))}}} /\
                       plc s' = plc s}))
     ==> (!w. w IN s0 ==> e w = &1 \/ e w = &2 \/ e w = &3 \/ e w = &6) /\
         isum s0 e =
         &(CARD (group_cosets modular_group (gammaH M {u | ?t. t IN H /\
                                                 ((&u:int == &t) (mod &M) \/
                                                  (&u:int == -- &t)
                                                      (mod &M))}))) /\
         CARD {w | w IN s0 /\ e w = &1} +
         2 * CARD {w | w IN s0 /\ e w = &2} +
         CARD {w | w IN s0 /\ e w = &3} +
         2 * CARD {w | w IN s0 /\ e w = &6} =
         CARD {group_setmul modular_group
                 (right_coset modular_group (gammaH M H) x)
                 {group_zpow modular_group
                  (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN (:int)} |
               x IN group_carrier modular_group} /\
         CARD {w | w IN s0 /\ e w = &1} +
         CARD {w | w IN s0 /\ e w = &2} +
         2 * CARD {w | w IN s0 /\ e w = &3} +
         3 * CARD {w | w IN s0 /\ e w = &6} =
         CARD {group_setmul modular_group
                 (right_coset modular_group (gammaH M H) x)
                 {group_zpow modular_group sl2_s n | n IN (:int)} |
               x IN group_carrier modular_group}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["ab"; "zus"; "m3"; "p"; "pm"; "q"; "qm"; "bas"; "ea"; "eb";
         "raa"; "rb"; "rab"; "img"; "sep"; "eq"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `P:A`; `Q:A`]
    TORSION_BASIS_ZPOW_COORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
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
   `xp (s:A->bool) <=>
    ?tq. tq IN group_carrier (G:A group) /\ group_element_order G tq = M /\
         s = {group_pow G tq u | u IN hp}` THEN
  POP_ASSUM(LABEL_TAC "xpd") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  MP_TAC(ISPECL [`G:A group`; `alpha:A->A`; `beta:A->A`; `M:num`; `P:A`; `Q:A`]
    TORSION_BASIS_DICYCLIC_RELATIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `p1:A` (CONJUNCTS_THEN2 (LABEL_TAC "p1")
     (CONJUNCTS_THEN2 (LABEL_TAC "p1m") (LABEL_TAC "bas1"))))
   (X_CHOOSE_THEN `p2:A` (CONJUNCTS_THEN2 (LABEL_TAC "p2")
     (CONJUNCTS_THEN2 (LABEL_TAC "p2m") (LABEL_TAC "bas2"))))) THEN
  SUBGOAL_THEN
   `group_homomorphism (G,G) (alpha:A->A) /\
    group_homomorphism (G,G) (beta:A->A)`
   (CONJUNCTS_THEN2 (LABEL_TAC "ha") (LABEL_TAC "hb")) THENL
   [ASM_REWRITE_TAC[GSYM group_endomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (alpha:A->A) x IN group_carrier G) /\
    (!x. x IN group_carrier G ==> (beta:A->A) x IN group_carrier G)`
   (CONJUNCTS_THEN2 (LABEL_TAC "ca") (LABEL_TAC "cb")) THENL
   [MAP_EVERY (fun l -> USE_THEN l (MP_TAC o CONJUNCT1 o
       REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]))
     ["hb"; "ha"] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G ==> beta(beta(beta x)) = x`
  (LABEL_TAC "b3") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `G:A group` GROUP_MUL_CYCLE_EQ) THEN
    MAP_EVERY EXISTS_TAC [`(beta:A->A) x`; `(beta:A->A)(beta x)`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_monomorphism (G,G) (alpha:A->A) /\
    group_monomorphism (G,G) (beta:A->A)`
   (CONJUNCTS_THEN2 (LABEL_TAC "ma") (LABEL_TAC "mb")) THENL
   [ASM_REWRITE_TAC[group_monomorphism] THEN CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (MP_TAC o AP_TERM `alpha:A->A`))) THEN
      ASM_SIMP_TAC[GROUP_INV_EQ];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (MP_TAC o AP_TERM `\z:A. (beta:A->A)(beta z)`))) THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s x:A. xp s /\ x IN s ==> x IN group_carrier G`
  (LABEL_TAC "c0") THENL
   [USE_THEN "xpd" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MAP_EVERY X_GEN_TAC [`s:A->bool`; `x:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `tq:A` STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s. xp s ==> xp (IMAGE (alpha:A->A) s)) /\
    (!s. xp s ==> xp (IMAGE (beta:A->A) s))`
   (CONJUNCTS_THEN2 (LABEL_TAC "xa") (LABEL_TAC "xb")) THENL
   [CONJ_TAC THEN X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    USE_THEN "xpd" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC TORSION_CLASS_IMAGE_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s. xp s ==> IMAGE (alpha:A->A) (IMAGE alpha s) = s) /\
    (!s. xp s ==> IMAGE (beta:A->A) (IMAGE beta (IMAGE beta s)) = s) /\
    (!s. xp s
         ==> IMAGE (alpha:A->A) (IMAGE (beta:A->A) s) =
             IMAGE beta (IMAGE beta (IMAGE alpha s)))`
   (CONJUNCTS_THEN2 (LABEL_TAC "ia")
     (CONJUNCTS_THEN2 (LABEL_TAC "ib") (LABEL_TAC "iab"))) THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `s:A->bool` THEN DISCH_TAC THENL
     [TRANS_TAC EQ_TRANS `IMAGE (group_inv (G:A group)) s` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
        REWRITE_TAC[o_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        USE_THEN "raa" MATCH_MP_TAC THEN USE_THEN "c0" MATCH_MP_TAC THEN
        EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC TORSION_CLASS_INV THEN
        MAP_EVERY EXISTS_TAC [`M:num`; `hp:num->bool`] THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[GSYM IMAGE_o] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
      REWRITE_TAC[o_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "b3" MATCH_MP_TAC THEN USE_THEN "c0" MATCH_MP_TAC THEN
      EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
      REWRITE_TAC[o_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "rab" MATCH_MP_TAC THEN USE_THEN "c0" MATCH_MP_TAC THEN
      EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G ((beta:A->A) p1) M = group_id G /\
    group_pow G ((alpha:A->A) p2) M = group_id G`
   (CONJUNCTS_THEN2 (LABEL_TAC "q1m") (LABEL_TAC "q2m")) THENL
   [CONJ_TAC THENL
     [USE_THEN "hb" (fun th ->
        MP_TAC(SPECL [`p1:A`; `M:num`]
          (MATCH_MP GROUP_HOMOMORPHISM_POW th)) THEN
        MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[group_homomorphism] th))));
      USE_THEN "ha" (fun th ->
        MP_TAC(SPECL [`p2:A`; `M:num`]
          (MATCH_MP GROUP_HOMOMORPHISM_POW th)) THEN
        MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[group_homomorphism] th))))]
    THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(beta:A->A)(beta p1) =
    group_mul G (group_inv G p1) (group_inv G (beta p1))`
  (LABEL_TAC "q1r") THENL
   [MATCH_MP_TAC GROUP_MUL_TRIPLE_ID_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `M:num`; `H:num->bool`; `p1:A`; `(beta:A->A) p1`;
    `beta:A->A`] mg_good_census_fixst) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "cst") THEN
  MP_TAC(ISPECL
   [`G:A group`; `M:num`; `H:num->bool`; `p2:A`; `(alpha:A->A) p2`;
    `alpha:A->A`] mg_good_census_fixs) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "cs") THEN
  MP_TAC(ISPECL [`G:A group`; `M:num`; `H:num->bool`; `P:A`; `Q:A`]
    mg_good_census_index) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "idx")) THEN
  MP_TAC(ISPECL
   [`{s:A->bool | xp s}`; `IMAGE (alpha:A->A)`; `IMAGE (beta:A->A)`;
    `plc:(A->bool)->C`; `s0:C->bool`; `e:C->int`;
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
    CENSUS_OF_DIHEDRAL_THREE_ORBITS) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   (map (fun l -> USE_THEN l MATCH_ACCEPT_TAC)
     ["fin"; "xa"; "xb"; "ia"; "ib"; "iab"; "sep"; "img"; "eq"; "idx";
      "cs"; "cst"]));;

(* ------------------------------------------------------------------------- *)
(* The curve y^2 = x^3 - x in characteristic 3: discriminant 64 = 1, j = 0.  *)
(* ------------------------------------------------------------------------- *)

let EC_J0_MODEL_CHAR_THREE = prove
 (`!f:A ring.
        field f /\ ring_char f = 3
        ==> ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                      ring_0 f) = ring_0 f) /\
            ec_jinv(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                    ring_0 f) = ring_0 f`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_disc(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) =
    ring_of_num f 64:A` ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_c4(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) =
    ring_0 f:A` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ec_c4(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) =
      ring_of_num f 48:A` SUBST1_TAC THENL
     [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN REWRITE_TAC[DIVIDES_MOD] THEN
      CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN REWRITE_TAC[DIVIDES_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[ec_jinv] THEN
    REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_NEG; RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The census in characteristic 3.                                           *)
(* ------------------------------------------------------------------------- *)

let ORD_CENSUS_QEXP_FIELD_GAMMAH_OF_CHAR_THREE = prove
(`!M (H:num->bool) (k:A ring) s0.
     ~(M = 0) /\ zmod_unit_subgroup M H /\ ~(3 divides M) /\
     algebraically_closed_field k /\ ring_char k = 3 /\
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
                    (modular_jq k) = &2 \/
                  curve_ord (qexp_function_field_c k (gammaH M H)) w
                    (modular_jq k) = &3 \/
                  curve_ord (qexp_function_field_c k (gammaH M H)) w
                    (modular_jq k) = &6) /\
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
         2 * CARD {w | w IN s0 /\
                       curve_ord (qexp_function_field_c k (gammaH M H)) w
                         (modular_jq k) = &2} +
         CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &3} +
         2 * CARD {w | w IN s0 /\
                       curve_ord (qexp_function_field_c k (gammaH M H)) w
                         (modular_jq k) = &6} =
         CARD {group_setmul modular_group
                 (right_coset modular_group (gammaH M H) x)
                 {group_zpow modular_group
                  (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN (:int)} |
               x IN group_carrier modular_group} /\
         CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &1} +
         CARD {w | w IN s0 /\
                   curve_ord (qexp_function_field_c k (gammaH M H)) w
                     (modular_jq k) = &2} +
         2 * CARD {w | w IN s0 /\
                       curve_ord (qexp_function_field_c k (gammaH M H)) w
                         (modular_jq k) = &3} +
         3 * CARD {w | w IN s0 /\
                       curve_ord (qexp_function_field_c k (gammaH M H)) w
                         (modular_jq k) = &6} =
         CARD {group_setmul modular_group
                 (right_coset modular_group (gammaH M H) x)
                 {group_zpow modular_group sl2_s n | n IN (:int)} |
               x IN group_carrier modular_group}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
                       MP_TAC(last(CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` EC_J0_MODEL_CHAR_THREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_neg k (ring_1 k):A IN ring_carrier k` ASSUME_TAC THENL
   [SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_neg k (ring_1 k):A`; `2`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun s0th ->
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`; `ring_0 k:A`; `ring_0 k:A`;
      `ring_0 k:A`; `ring_neg k (ring_1 k):A`; `ring_0 k:A`;
      `s0:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`]
     TORSION_CLASSES_PLACES_OF_JINV_ZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0] THEN ACCEPT_TAC s0th; ALL_TAC]) THEN
  DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "img")
    (CONJUNCTS_THEN2 (LABEL_TAC "sep0") (LABEL_TAC "eq")))) THEN
  SUBGOAL_THEN
   `ec_points(k:A ring,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),
              ring_0 k) =
    group_carrier(ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                           ring_neg k (ring_1 k),ring_0 k)) /\
    abelian_group(ec_group(k:A ring,ring_0 k,ring_0 k,ring_0 k,
                           ring_neg k (ring_1 k),ring_0 k))`
  (CONJUNCTS_THEN2 (LABEL_TAC "pts") ASSUME_TAC) THENL
   [ASM_SIMP_TAC[EC_GROUP; ABELIAN_EC_GROUP; RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
    `ring_neg k (ring_1 k):A`; `ring_0 k:A`; `M:num`]
   EC_TORSION_BASIS_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
   (X_CHOOSE_THEN `Q:(A#A)option` ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
    `ring_neg k (ring_1 k):A`; `ring_0 k:A`; `M:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_TORSION_BASIS_GROUP_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `i:A`;
    `(k,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),ring_0 k):
     A ring#A#A#A#A#A`] EC_AUT_CHAR3_0_WORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `alpha:(A#A)option->(A#A)option`
   (X_CHOOSE_THEN `beta:(A#A)option->(A#A)option` (fun th ->
      MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
       (zip ["w1"; "w2"; "w3"; "w4"; "w5"; "w6"; "w7"; "w8"; "w9"]
            (CONJUNCTS th))))) THEN
  REMOVE_THEN "w3" (K ALL_TAC) THEN REMOVE_THEN "w4" (K ALL_TAC) THEN
  ABBREV_TAC
   `gr = ec_group(k:A ring,ring_0 k,ring_0 k,ring_0 k,
                  ring_neg k (ring_1 k),ring_0 k)` THEN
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
   `group_endomorphism (gr:((A#A)option)group) alpha /\
    group_endomorphism (gr:((A#A)option)group) beta`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_endomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier (gr:((A#A)option)group)
         ==> (alpha:(A#A)option->(A#A)option) x IN group_carrier gr) /\
    (!x. x IN group_carrier (gr:((A#A)option)group)
         ==> (beta:(A#A)option->(A#A)option) x IN group_carrier gr)`
   (CONJUNCTS_THEN2 (LABEL_TAC "ca") (LABEL_TAC "cb")) THENL
   [MAP_EVERY (fun l -> USE_THEN l (MP_TAC o CONJUNCT1 o
       REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]))
     ["w2"; "w1"] THEN
    MESON_TAC[];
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
   `!m x. m IN {I, (alpha:(A#A)option->(A#A)option), beta, beta o beta,
                alpha o beta, alpha o beta o beta} /\
          x IN group_carrier (gr:((A#A)option)group)
          ==> m x IN group_carrier gr`
  (LABEL_TAC "cm") THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[o_THM; I_THM] THEN
    REPEAT(FIRST [USE_THEN "ca" MATCH_MP_TAC; USE_THEN "cb" MATCH_MP_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s s'. xp s /\ xp s'
           ==> ((?c. c IN ec_aut (k:A ring,ring_0 k,ring_0 k,ring_0 k,
                                  ring_neg k (ring_1 k),ring_0 k) /\
                     IMAGE (ec_cov_point k c) s = s') <=>
                (?m. m IN {I, (alpha:(A#A)option->(A#A)option), beta,
                           beta o beta, alpha o beta, alpha o beta o beta} /\
                     s' = IMAGE m s))`
  (LABEL_TAC "dd") THENL
   [MAP_EVERY X_GEN_TAC [`s:(A#A)option->bool`; `s':(A#A)option->bool`] THEN
    STRIP_TAC THEN EQ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s1:A`; `t:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
      MGRO_USE_TAC "w8" [`u:A`; `r:A`; `s1:A`; `t:A`] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:(A#A)option->(A#A)option`
       (CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN (LABEL_TAC "mm")))) THEN
      EXISTS_TAC `m:(A#A)option->(A#A)option` THEN ASM_REWRITE_TAC[] THENL
       [MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `x:(A#A)option` THEN
        DISCH_TAC THEN USE_THEN "mm" MATCH_MP_TAC THEN
        USE_THEN "c0" MATCH_MP_TAC THEN
        EXISTS_TAC `s:(A#A)option->bool` THEN ASM_REWRITE_TAC[];
        TRANS_TAC EQ_TRANS
         `IMAGE (group_inv (gr:((A#A)option)group))
                (IMAGE (ec_cov_point (k:A ring) (u,r,s1,t)) s)` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN MATCH_MP_TAC TORSION_CLASS_INV THEN
          MAP_EVERY EXISTS_TAC [`M:num`; `hp:num->bool`] THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
          X_GEN_TAC `x:(A#A)option` THEN DISCH_TAC THEN
          REWRITE_TAC[o_THM] THEN
          SUBGOAL_THEN `x IN group_carrier (gr:((A#A)option)group)`
          ASSUME_TAC THENL
           [USE_THEN "c0" MATCH_MP_TAC THEN
            EXISTS_TAC `s:(A#A)option->bool` THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          USE_THEN "mm" (fun th -> ASM_SIMP_TAC[th]) THEN
          MATCH_MP_TAC GROUP_INV_INV THEN USE_THEN "cm" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]]];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `m:(A#A)option->(A#A)option` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
      MGRO_USE_TAC "w9" [`m:(A#A)option->(A#A)option`] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
       (X_CHOOSE_THEN `s1:A` (X_CHOOSE_THEN `t:A`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pw")))))) THEN
      EXISTS_TAC `(u,r,s1,t):A#A#A#A` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `x:(A#A)option` THEN
      DISCH_TAC THEN USE_THEN "pw" MATCH_MP_TAC THEN
      USE_THEN "c0" MATCH_MP_TAC THEN
      EXISTS_TAC `s:(A#A)option->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s s'. xp s /\ xp s'
           ==> ((plc:((A#A)option->bool)->
                     (((1->num)->A)#((1->num)->A)->bool)->bool) s = plc s' <=>
                s' = s \/
                s' = IMAGE (alpha:(A#A)option->(A#A)option) s \/
                s' = IMAGE (beta:(A#A)option->(A#A)option) s \/
                s' = IMAGE beta (IMAGE beta s) \/
                s' = IMAGE alpha (IMAGE beta s) \/
                s' = IMAGE alpha (IMAGE beta (IMAGE beta s)))`
  (LABEL_TAC "sep") THENL
   [MAP_EVERY X_GEN_TAC [`s:(A#A)option->bool`; `s':(A#A)option->bool`] THEN
    STRIP_TAC THEN
    MGRO_USE_TAC "sep0" [`s:(A#A)option->bool`; `s':(A#A)option->bool`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MGRO_USE_TAC "dd" [`s:(A#A)option->bool`; `s':(A#A)option->bool`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXISTS_IN_CLAUSES; IMAGE_o; IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gr:((A#A)option)group`; `M:num`; `H:num->bool`;
    `alpha:(A#A)option->(A#A)option`; `beta:(A#A)option->(A#A)option`;
    `P:(A#A)option`; `Q:(A#A)option`;
    `plc:((A#A)option->bool)->
         (((1->num)->A)#((1->num)->A)->bool)->bool`;
    `s0:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`;
    `\w. curve_ord (qexp_function_field_c k (gammaH M H)) w
                   (modular_jq (k:A ring))`]
   TORSION_CLASSES_CENSUS_DICYCLIC) THEN
  ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

the_interface := mg_good_census3_saved_interface;;
type_invention_error := mg_good_census3_saved_tie;;
