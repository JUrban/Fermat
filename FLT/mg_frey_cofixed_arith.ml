(* ========================================================================= *)
(* The sizes of the triple of an isogenous curve, on integers.               *)
(*                                                                           *)
(* ISOGENY_TRIPLE_SIZES: let sa + sb = sc be coprime nonzero integers, sb    *)
(* even, dw = (sa sb sc)^2 / 256, and let wa + wb + wc = 0 be integers with  *)
(* 2 cv = wa^2 + wb^2 + wc^2 and 256 dv = (wa wb wc)^2, dv not 0 (the        *)
(* differences of the roots of the 2-division cubic of a second curve, with  *)
(* its c4 and discriminant). If at every prime l other than p that divides   *)
(* sa sb sc: l does not divide cv, ord_l dv = p ord_l dw, and l divides wa,  *)
(* wb, wc exactly when it divides sa, sb, sc; and if at every other prime    *)
(* l not p the quotient cv^3 / dv is l-integral: then with gd the common     *)
(* divisor and wa = gd Ya, wb = gd Yb, wc = gd Yc, the integers Ya, Yb, Yc   *)
(* are pairwise coprime with sum 0 and, up to powers of p,                   *)
(* abs Ya = abs sa^p, 2^(4p-4) abs Yb = abs sb^p, abs Yc = abs sc^p.         *)
(* Proof: the orders at each prime l not p (INT_INDEX_MUL, INT_INDEX_POW,    *)
(* INT_INDEX_EQ_0, ISOGENY_TRIPLE_ORDERS_MULT, _GOOD; the half sum of        *)
(* squares is coprime to Ya Yb Yc: INT_ZEROSUM_HALF_SQUARES_COPRIME), then   *)
(* INT_ABS_EQ_UP_TO_PRIME_POWERS.                                            *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)

let mg_frey_cofixed_arith_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_int.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_endgame_t.ml";;

let mg_frey_cofixed_arith_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sizes of the triple of the quotient, on integers.                     *)
(* ------------------------------------------------------------------------- *)

let ISOGENY_TRIPLE_SIZES = prove
 (`!p (sa:int) (sb:int) (sc:int) (dw:int) (cv:int) (dv:int) (wa:int)
        (wb:int) (wc:int).
        prime p /\ ~(p = 2) /\
        ~(sa = &0) /\ ~(sb = &0) /\ ~(sc = &0) /\ sa + sb = sc /\
          coprime(sa,sb) /\ (&2:int) divides sb /\
        &256 * dw = (sa * sb * sc) pow 2 /\ ~(dv = &0) /\
        wa + wb + wc = &0 /\
        &2 * cv = wa pow 2 + wb pow 2 + wc pow 2 /\
        &256 * dv = (wa * wb * wc) pow 2 /\
        (!l. prime l /\ ~(l = p) /\ (&l:int) divides sa * sb * sc
             ==> ~((&l:int) divides cv) /\
                 index l (num_of_int(abs dv)) = p * index l (num_of_int(abs
                   dw)) /\
                 ((&l:int) divides wa <=> (&l:int) divides sa) /\
                 ((&l:int) divides wb <=> (&l:int) divides sb) /\
                 ((&l:int) divides wc <=> (&l:int) divides sc)) /\
        (!l n. prime l /\ ~(l = p) /\ ~((&l:int) divides sa * sb * sc) /\
          (&l:int) pow n divides dv
               ==> (&l:int) pow n divides cv pow 3)
        ==> ?gd Ya Yb Yc.
              wa = gd * Ya /\ wb = gd * Yb /\ wc = gd * Yc /\
              coprime(Ya,Yb) /\ coprime(Yb,Yc) /\ coprime(Yc,Ya) /\ Ya + Yb +
                Yc = &0 /\
              (?i u. abs Ya * &p pow i = abs sa pow p * &p pow u) /\
              (?i u. &2 pow (4 * p - 4) * abs Yb * &p pow i = abs sb pow p * &p
                pow u) /\
              (?i u. abs Yc * &p pow i = abs sc pow p * &p pow u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 13 cs)) THEN
    LABEL_TAC "mult" (el 13 cs) THEN LABEL_TAC "good" (el 14 cs)) THEN
  SUBGOAL_THEN `~(wa:int = &0) /\ ~(wb:int = &0) /\ ~(wc:int = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `&256 * dv:int = (wa * wb * wc) pow 2` THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_POW_ZERO; ARITH_EQ;
                    INT_ENTIRE; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(dw:int = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `&256 * dw:int = (sa * sb * sc) pow 2` THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_POW_EQ_0; INT_ENTIRE; ARITH_EQ] THEN
    CONV_TAC(RAND_CONV SYM_CONV) THEN
    ASM_REWRITE_TAC[INT_POW_EQ_0; INT_ENTIRE; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(sa:int,sc) /\ coprime(sb:int,sc)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(sa:int,sb)` THEN
    UNDISCH_TAC `sa + sb:int = sc` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`wa:int`; `wb:int`] INT_GCD_COPRIME_EXISTS) THEN
  ABBREV_TAC `gd = gcd(wa:int,wb)` THEN
  DISCH_THEN(X_CHOOSE_THEN `Ya:int` (X_CHOOSE_THEN `Yb:int`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `Yc:int = --Ya - Yb` THEN
  SUBGOAL_THEN `wc:int = Yc * gd` ASSUME_TAC THENL
   [UNDISCH_TAC `wa + wb + wc:int = &0` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Yc" THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(gd:int = &0) /\ ~(Ya:int = &0) /\ ~(Yb:int = &0) /\ ~(Yc:int = &0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(wa:int = &0)`; `~(wb:int = &0)`; `~(wc:int = &0)`] THEN
    ASM_REWRITE_TAC[INT_ENTIRE] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Ya + Yb + Yc:int = &0 /\ coprime(Yb:int,Yc) /\ coprime(Yc:int,Ya)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Yc" THEN REPEAT CONJ_TAC THENL
     [INT_ARITH_TAC;
      UNDISCH_TAC `coprime(Ya:int,Yb)` THEN CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `coprime(Ya:int,Yb)` THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  ABBREV_TAC `s:int = Ya pow 2 + Ya * Yb + Yb pow 2` THEN
  SUBGOAL_THEN `&2 * s:int = Ya pow 2 + Yb pow 2 + Yc pow 2`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "Yc"] THEN CONV_TAC INT_RING; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(s:int,Ya * Yb * Yc)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_ZEROSUM_HALF_SQUARES_COPRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s:int = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `&2 * s:int = Ya pow 2 + Yb pow 2 + Yc pow 2` THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t INT_LE_POW_2))
     [`Ya:int`; `Yb:int`; `Yc:int`] THEN
    SUBGOAL_THEN `~((Ya:int) pow 2 = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[INT_POW_EQ_0; ARITH_EQ]; INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cv:int = gd pow 2 * s /\
    &256 * dv:int = gd pow 6 * (Ya * Yb * Yc) pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `&2 * cv:int = wa pow 2 + wb pow 2 + wc pow 2` THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["s"; "Yc"] THEN
      CONV_TAC INT_RING;
      UNDISCH_TAC `&256 * dv:int = (wa * wb * wc) pow 2` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> UNDISCH_THEN t (K ALL_TAC))
   [`&256 * dv:int = (wa * wb * wc) pow 2`;
    `&2 * cv:int = wa pow 2 + wb pow 2 + wc pow 2`] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l = p)
      ==> index l (num_of_int(abs(Ya:int))) =
          p * index l (num_of_int(abs(sa:int))) /\
          index l (num_of_int(abs(&2 pow (4 * p - 4) * Yb:int))) =
          p * index l (num_of_int(abs(sb:int))) /\
          index l (num_of_int(abs(Yc:int))) =
          p * index l (num_of_int(abs(sc:int)))`
  (LABEL_TAC "ord") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`iA = index l (num_of_int(abs(Ya:int)))`;
    `iB = index l (num_of_int(abs(Yb:int)))`;
    `iC = index l (num_of_int(abs(Yc:int)))`;
    `iG = index l (num_of_int(abs(gd:int)))`;
    `iS = index l (num_of_int(abs(s:int)))`;
    `ia = index l (num_of_int(abs(sa:int)))`;
    `ib = index l (num_of_int(abs(sb:int)))`;
    `ic = index l (num_of_int(abs(sc:int)))`;
    `iV = index l (num_of_int(abs(dv:int)))`;
    `iW = index l (num_of_int(abs(dw:int)))`] THEN
  SUBGOAL_THEN
   `((&l:int) divides Ya <=> ~(iA = 0)) /\
    ((&l:int) divides Yb <=> ~(iB = 0)) /\
    ((&l:int) divides Yc <=> ~(iC = 0)) /\
    ((&l:int) divides gd <=> ~(iG = 0)) /\
    ((&l:int) divides s <=> ~(iS = 0)) /\
    ((&l:int) divides sa <=> ~(ia = 0)) /\
    ((&l:int) divides sb <=> ~(ib = 0)) /\
    ((&l:int) divides sc <=> ~(ic = 0))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC
     ["iA"; "iB"; "iC"; "iG"; "iS"; "ia"; "ib"; "ic"] THEN
    ASM_SIMP_TAC[INT_INDEX_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `index l 256 + iV = 6 * iG + 2 * (iA + iB + iC)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `&256 * dv:int = gd pow 6 * (Ya * Yb * Yc) pow 2` THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x:int. index l (num_of_int(abs x))`) THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[INT_INDEX_MUL; INT_INDEX_POW; INT_ENTIRE; INT_POW_EQ_0;
                 INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `index l 256 + iW = 2 * (ia + ib + ic)` ASSUME_TAC THENL
   [UNDISCH_TAC `&256 * dw:int = (sa * sb * sc) pow 2` THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x:int. index l (num_of_int(abs x))`) THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[INT_INDEX_MUL; INT_INDEX_POW; INT_ENTIRE; INT_POW_EQ_0;
                 INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `index l (num_of_int(abs(((gd:int) pow 2 * s) pow 3))) =
    3 * (2 * iG + iS)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_INDEX_MUL; INT_INDEX_POW; INT_POW_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iA = 0 \/ iB = 0) /\ (iB = 0 \/ iC = 0) /\ (iC = 0 \/ iA = 0) /\
    (ia = 0 \/ ib = 0) /\ (ia = 0 \/ ic = 0) /\ (ib = 0 \/ ic = 0) /\
    (iS = 0 \/ iA = 0 /\ iB = 0 /\ iC = 0)`
  (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [MP_TAC(SPECL [`l:num`; `Ya:int`; `Yb:int`]
      INT_PRIME_NOT_DIVIDES_COPRIME) THEN
    MP_TAC(SPECL [`l:num`; `Yb:int`; `Yc:int`]
      INT_PRIME_NOT_DIVIDES_COPRIME) THEN
    MP_TAC(SPECL [`l:num`; `Yc:int`; `Ya:int`]
      INT_PRIME_NOT_DIVIDES_COPRIME) THEN
    MP_TAC(SPECL [`l:num`; `sa:int`; `sb:int`]
      INT_PRIME_NOT_DIVIDES_COPRIME) THEN
    MP_TAC(SPECL [`l:num`; `sa:int`; `sc:int`]
      INT_PRIME_NOT_DIVIDES_COPRIME) THEN
    MP_TAC(SPECL [`l:num`; `sb:int`; `sc:int`]
      INT_PRIME_NOT_DIVIDES_COPRIME) THEN
    MP_TAC(SPECL [`l:num`; `s:int`; `Ya * Yb * Yc:int`]
      INT_PRIME_NOT_DIVIDES_COPRIME) THEN
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `index l 256 = (if l = 2 then 8 else 0) /\
    index l (num_of_int(abs(&2 pow (4 * p - 4) * Yb:int))) =
    (4 * p - 4) * (if 2 = l then 1 else 0) + iB /\
    (l = 2 ==> ~(ib = 0)) /\ 2 <= p`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[INDEX_256];
      ASM_SIMP_TAC[INT_INDEX_MUL; INT_INDEX_POW; INT_POW_EQ_0;
                   INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_NUM; NUM_OF_INT_OF_NUM;
                   INDEX_PRIME; PRIME_2];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(&2:int) divides sb` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[PRIME_GE_2]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(&l:int) divides sa * sb * sc` THENL
   [REMOVE_THEN "mult" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ; INT_PRIME_DIVIDES_POW_EQ; ARITH_EQ;
                 DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(iA = 0 <=> ia = 0) /\ (iB = 0 <=> ib = 0) /\ (iC = 0 <=> ic = 0)`
    STRIP_ASSUME_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_iff o concl))) THEN
      UNDISCH_TAC `iG = 0` THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    MATCH_MP_TAC ISOGENY_TRIPLE_ORDERS_MULT THEN
    MAP_EVERY EXISTS_TAC [`index l 256`; `iV:num`; `iW:num`] THEN
    UNDISCH_TAC `l = 2 ==> ~(ib = 0)` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    ASM_CASES_TAC `l = 2` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ];
      POP_ASSUM(fun th -> ASSUME_TAC th THEN ASSUME_TAC(GSYM th)) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ]];
    SUBGOAL_THEN `ia = 0 /\ ib = 0 /\ ic = 0` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((&l:int) divides sa * sb * sc)` THEN
      ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(l = 2) /\ ~(2 = l)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `l = 2 ==> ~(ib = 0)` THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "good" (MP_TAC o SPECL [`l:num`; `iV:num`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INT_PRIMEPOW_DIVIDES_INDEX; LE_REFL]; ALL_TAC] THEN
    UNDISCH_TAC `index l 256 + iV = 6 * iG + 2 * (iA + iB + iC)` THEN
    UNDISCH_TAC `iS = 0 \/ iA = 0 /\ iB = 0 /\ iC = 0` THEN
    ASM_SIMP_TAC[INT_PRIMEPOW_DIVIDES_INDEX; INT_POW_EQ_0; INT_ENTIRE;
                 ARITH_EQ; MULT_CLAUSES; ADD_CLAUSES] THEN
    ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`gd:int`; `Ya:int`; `Yb:int`; `Yc:int`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[INT_MUL_SYM];
    ASM_REWRITE_TAC[INT_MUL_SYM];
    ASM_REWRITE_TAC[INT_MUL_SYM];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`p:num`; `Ya:int`; `(sa:int) pow p`]
      INT_ABS_EQ_UP_TO_PRIME_POWERS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_POW_EQ_0] THEN X_GEN_TAC `l:num` THEN
      STRIP_TAC THEN ASM_SIMP_TAC[INT_INDEX_POW] THEN
      USE_THEN "ord" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      REWRITE_TAC[INT_ABS_POW]];
    MP_TAC(SPECL [`p:num`; `&2 pow (4 * p - 4) * Yb:int`; `(sb:int) pow p`]
      INT_ABS_EQ_UP_TO_PRIME_POWERS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_POW_EQ_0; INT_ENTIRE; INT_OF_NUM_EQ; ARITH_EQ] THEN
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[INT_INDEX_POW] THEN
      USE_THEN "ord" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM;
                  GSYM INT_MUL_ASSOC]];
    MP_TAC(SPECL [`p:num`; `Yc:int`; `(sc:int) pow p`]
      INT_ABS_EQ_UP_TO_PRIME_POWERS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_POW_EQ_0] THEN X_GEN_TAC `l:num` THEN
      STRIP_TAC THEN ASM_SIMP_TAC[INT_INDEX_POW] THEN
      USE_THEN "ord" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      REWRITE_TAC[INT_ABS_POW]]]);;

the_interface := mg_frey_cofixed_arith_saved_interface;;
type_invention_error := mg_frey_cofixed_arith_saved_tie;;
