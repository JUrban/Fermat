(* ========================================================================= *)
(* The mod p representation of the Frey curve is irreducible for p > 13.     *)
(*                                                                           *)
(* MAZUR_FREY_OF_STEP_THREE: for k an algebraic closure of Q (qbar_setting), *)
(* (a,b,c,p) as in frey_package and 13 < p, the Galois representation on     *)
(* the p-torsion of frey_curve_int (a,b,c,p) is irreducible                  *)
(* (ec_mod_rep_irreducible): the theorem that FREY_PACKAGE_IMPOSSIBLE_SQF    *)
(* (FLT/fermat_reduction_sqf.ml) reads, at its type; and                     *)
(* MAZUR_FREY_LARGE_OF_STEP_THREE, the same for a field of any type.         *)
(* Proof: if not, there is a Galois-stable line N in E[p] with trivial       *)
(* action on E[p]/N (FREY_REDUCIBLE_HAS_COFIXED_LINE). The quotient by N is  *)
(* an integral model B with a point of order p fixed by Galois               *)
(* (EC_QUOTIENT_DATUM_PRIME_J); 3 divides abc (FREY_COFIXED_THREE_DIVIDES),  *)
(* so B is multiplicative at 2 and 3, and its rational points of order p     *)
(* are outside the zero component there                                      *)
(* (EC_ZERO_COMPONENT_RATIONAL_TORSION_BOUND), hence at every                *)
(* multiplicative prime other than p (ST3_STEP_THREE). This gives the        *)
(* triple of B (FREY_COFIXED_QUOTIENT_TRIPLE), the labelling at p            *)
(* (FREY_LABEL_P) and a contradiction (FREY_TRIPLE_ENDGAME).                 *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)

let mg_mazur_of_step_three_saved_tie = !type_invention_error;;
(* FLT/mg_bounded_quotients.ml is read first, as in a load of its own,       *)
(* then FLT/mg_step_three.ml: its files are read as in its own load.         *)
type_invention_error := false;;
needs "FLT/mg_bounded_quotients.ml";;
type_invention_error := false;;
needs "FLT/mg_step_three.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/freycofix.ml";;
type_invention_error := false;;
needs "FLT/ecnotions.ml";;
type_invention_error := false;;
needs "FLT/mg_ec_quotient_datum_j.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_zc.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_label_p.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_triple.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_endgame.ml";;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;

let mg_mazur_of_step_three_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

let MAZUR_FREY_LARGE_OF_STEP_THREE = prove
 (`!(k:A ring) a b c p.
        qbar_setting k /\ frey_package(a,b,c,p) /\ 13 < p
        ==> ec_mod_rep_irreducible k (frey_curve_int(a,b,c,p)) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?A1 A2 A3 A4 A6. frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[frey_curve_int] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_mod_rep_irreducible] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `~(2 = p) /\ ~(3 = p) /\ ~(p = 3) /\ ~(p = 5) /\ ~(p = 7) /\
    ~(p = 13) /\ 11 <= p /\ 7 <= p /\ ~(p <= 2 * 2 + 1) /\
    ~(p <= 3 * 3 + 1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `13 < p` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`; `A1:int`;
                 `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    FREY_REDUCIBLE_HAS_COFIXED_LINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:(A#A)option->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`] SER_EC_TORS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(N:(A#A)option->bool) /\ CARD N = p`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `?R:(A#A)option. R IN N /\ ~(R = NONE)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `~(N:(A#A)option->bool = {})` MP_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_NONEMPTY]; ALL_TAC] THEN
      UNDISCH_TAC `~(N:(A#A)option->bool = {NONE})` THEN SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SER_SUBGROUP_CARD_PRIME THEN
    MAP_EVERY EXISTS_TAC
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
      `ec_tors(k:A ring,ring_of_int k A1,ring_of_int k A2,
               ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) p`;
      `R:(A#A)option`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `N:(A#A)option->bool`]
    EC_QUOTIENT_DATUM_PRIME_J) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `ph:(A#A)option->(A#A)option`; `Q:(A#A)option`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 (LABEL_TAC "equi")
     (CONJUNCTS_THEN2 (LABEL_TAC "tr") STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`; `A1:int`;
                 `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                 `N:(A#A)option->bool`] FREY_COFIXED_THREE_DIVIDES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(&3:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
    ~((&3:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                  `A3:int`; `A4:int`; `A6:int`; `3`]
      FREY_CURVE_INT_DISC_DIVIDES) THEN
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                  `A3:int`; `A4:int`; `A6:int`; `3`] FREY_CURVE_INT_C4) THEN
    ASM_REWRITE_TAC[PRIME_CONV `prime 3`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((&2:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
     ~((&2:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6))) /\
    (&3:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
    ~((&3:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "tr" (MP_TAC o SPEC `2`);
      USE_THEN "tr" (MP_TAC o SPEC `3`)] THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[PRIME_2; PRIME_CONV `prime 3`]; SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P l v m.
        P IN group_carrier
              (ec_group(k:A ring,ring_of_int k B1,ring_of_int k B2,
                        ring_of_int k B3,ring_of_int k B4,
                        ring_of_int k B6)) /\
        (!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> ec_map f P = P) /\
        group_element_order
         (ec_group(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                   ring_of_int k B4,ring_of_int k B6)) P = p /\
        prime l /\ ~(l = p) /\
        (&l:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
        ~((&l:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
        valuation_lies_over k (v,m) l
        ==> ~ec_zero_component k (v,m) (B1,B2,B3,B4,B6) P`
  (LABEL_TAC "off") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `P IN ec_tors (k:A ring,ring_of_int k B1,ring_of_int k B2,
                    ring_of_int k B3,ring_of_int k B4,ring_of_int k B6) p /\
      ~(P = NONE)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`ec_group(k:A ring,ring_of_int k B1,ring_of_int k B2,
                  ring_of_int k B3,ring_of_int k B4,ring_of_int k B6)`;
        `P:(A#A)option`; `p:num`] GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
      UNDISCH_TAC
       `P IN group_carrier
              (ec_group(k:A ring,ring_of_int k B1,ring_of_int k B2,
                        ring_of_int k B3,ring_of_int k B4,
                        ring_of_int k B6))` THEN
      ASM_REWRITE_TAC[IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                   `B6:int`; `p:num`; `P:(A#A)option`; `l:num`;
                   `v:A->bool`; `m:A->bool`] ST3_STEP_THREE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`v2:A->bool`; `m2:A->bool`] THEN
    DISCH_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                     `B6:int`; `2`; `p:num`; `v2:A->bool`; `m2:A->bool`;
                     `P:(A#A)option`]
        EC_ZERO_COMPONENT_RATIONAL_TORSION_BOUND);
      MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                     `B6:int`; `3`; `p:num`; `v2:A->bool`; `m2:A->bool`;
                     `P:(A#A)option`]
        EC_ZERO_COMPONENT_RATIONAL_TORSION_BOUND)] THEN
    ASM_REWRITE_TAC[PRIME_2; PRIME_CONV `prime 3`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`; `A1:int`;
                 `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                 `N:(A#A)option->bool`; `B1:int`; `B2:int`; `B3:int`;
                 `B4:int`; `B6:int`; `ph:(A#A)option->(A#A)option`;
                 `Q:(A#A)option`] FREY_COFIXED_QUOTIENT_TRIPLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`xa:A`; `ya:A`; `xb:A`; `yb:A`; `xc:A`; `yc:A`; `ea:int`; `eb:int`;
    `ec:int`; `gd:int`; `Ya:int`; `Yb:int`; `Yc:int`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_kernel
     (ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6),
      ec_group(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
               ring_of_int k B4,ring_of_int k B6))
     (ph:(A#A)option->(A#A)option) = N`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `R:(A#A)option` THEN
    MP_TAC(ISPECL
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
      `N:(A#A)option->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `R:(A#A)option`) THEN
    USE_THEN "ker" (MP_TAC o SPEC `R:(A#A)option`) THEN
    REWRITE_TAC[IN] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`; `A1:int`;
                 `A2:int`; `A3:int`; `A4:int`; `A6:int`; `B1:int`; `B2:int`;
                 `B3:int`; `B4:int`; `B6:int`;
                 `ph:(A#A)option->(A#A)option`; `xa:A`; `ya:A`; `xb:A`;
                 `yb:A`; `xc:A`; `yc:A`; `ea:int`; `eb:int`; `ec:int`;
                 `gd:int`; `Ya:int`; `Yb:int`; `Yc:int`] FREY_LABEL_P) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `Ya:int`; `Yb:int`;
                `Yc:int`] FREY_TRIPLE_ENDGAME) THEN
  ASM_REWRITE_TAC[]);;

(* The same at the type of the field of the top theorem. *)
let MAZUR_FREY_OF_STEP_THREE =
  INST_TYPE [`:real#num`,`:A`] MAZUR_FREY_LARGE_OF_STEP_THREE;;

the_interface := mg_mazur_of_step_three_saved_interface;;
type_invention_error := mg_mazur_of_step_three_saved_tie;;
