(* ========================================================================= *)
(* The j-invariant of an integral model with the j-invariant of Velu's       *)
(* quotient, at a good prime.                                                *)
(*                                                                           *)
(* EC_VELU_GOOD_PRIME_J_INTEGRAL: for an integral model over an algebraic    *)
(* closure of Q, a point Q of odd prime order p, a prime l not p that does   *)
(* not divide the discriminant, and an integral model B whose j-invariant    *)
(* is the one of Velu's quotient by Q: l^n | disc(B) gives l^n | c4(B)^3.    *)
(* Proof: at a place over l Velu's quotient by the group of Q has integral   *)
(* coefficients and a unit discriminant (EC_VELU_CYCLIC_VREDUCE,             *)
(* EC_VELU_QUOTIENT_SUMMING_SET), so its j-invariant lies in the valuation   *)
(* ring; QBAR_VALUATION_OF_INT and INT_PRIMEPOW_DIVIDES_INDEX turn this      *)
(* into the statement on integers.                                           *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)

let mg_frey_cofixed_good_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0moduli_velured.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_val.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_int.ml";;

let mg_frey_cofixed_good_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* At a good prime l not p, an integral model B with the j-invariant of      *)
(* Velu's quotient by a point Q of odd prime order p has an l-integral       *)
(* j-invariant: l^n | disc(B) gives l^n | c4(B)^3. Velu's quotient by <Q>    *)
(* has integral coefficients and a unit discriminant at a place over l       *)
(* (EC_VELU_CYCLIC_VREDUCE), so its j-invariant is integral there; then the  *)
(* valuation of the place on the integers (QBAR_VALUATION_OF_INT).           *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_GOOD_PRIME_J_INTEGRAL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 B1 B2 B3 B4 B6 p Q l n.
        algebraically_closed_field k /\ ring_char k = 0 /\
          galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
          ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
        prime l /\ ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        prime p /\ ~(p = 2) /\ ~(p = l) /\
        Q IN group_carrier(ec_group (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)) Q = p /\
        ring_div k (ring_pow k (ring_of_int k
          (ec_c4(integer_ring,B1,B2,B3,B4,B6))) 3) (ring_of_int k
          (ec_disc(integer_ring,B1,B2,B3,B4,B6))) =
        ring_div k (ring_pow k (ec_c4(ec_velu_quotient (k,ring_of_int k
          A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k
          A6) (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,ring_of_int
          k A3,ring_of_int k A4,ring_of_int k A6) Q ((p - 1) DIV 2)))) 3)
          (ec_disc(ec_velu_quotient (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
          (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) Q ((p - 1) DIV 2)))) /\
        (&l:int) pow n divides ec_disc(integer_ring,B1,B2,B3,B4,B6)
        ==> (&l:int) pow n divides ec_c4(integer_ring,B1,B2,B3,B4,B6) pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ASM_CASES_TAC `ec_c4(integer_ring,B1,B2,B3,B4,B6) = &0` THENL
   [ASM_REWRITE_TAC[INT_POW_ZERO; ARITH_EQ; INT_DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`]
    ALGEBRAICALLY_CLOSED_VALUATION_OVER_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) = ring_0 k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GXA_EC_DISC_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated k v) (ec_disc (k:A ring,ring_of_int k
     A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TWS_VAL_UNIT_EQ; GXA_EC_DISC_INT_EQ; IN_SUBRING_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Q IN ec_points (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `Q IN group_carrier(ec_group (k:A ring,ring_of_int k A1,ring_of_int k
       A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))` THEN
    ASM_SIMP_TAC[EC_GROUP; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k p IN (m:A->bool))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    ASM_REWRITE_TAC[GSYM num_divides] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN
    UNDISCH_TAC `~(p:num = l)` THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 * (p - 1) DIV 2 + 1 = p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `SUC(2 * r) - 1 = 2 * r`] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (k:A ring) v) m`; `k:A ring`;
    `v:A->bool`; `m:A->bool`; `I:(A->bool)->(A->bool)`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `Q:(A#A)option`; `p:num`]
   EC_VELU_CYCLIC_VREDUCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_ISOMORPHISM_I] THEN ASM_SIMP_TAC[IN_SUBRING_INT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:A` (X_CHOOSE_THEN `d2:A` (X_CHOOSE_THEN `d3:A`
   (X_CHOOSE_THEN `d4:A` (X_CHOOSE_THEN `d6:A` (fun th ->
      MAP_EVERY ASSUME_TAC (fst(chop_list 7 (CONJUNCTS th))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    EC_VELU_QUOTIENT_SUMMING_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INT]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_div (k:A ring) (ring_pow k (ring_of_int k
     (ec_c4(integer_ring,B1,B2,B3,B4,B6))) 3) (ring_of_int k
     (ec_disc(integer_ring,B1,B2,B3,B4,B6))) IN v`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ring_div"
       with Failure _ -> false))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_disc (k:A ring,d1,d2,d3,d4,d6)`] FRA_SUBRING_UNIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[ring_div] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_POW THEN
    ASM_REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
    (let rec in_tac g =
       (FIRST_ASSUM ACCEPT_TAC ORELSE
        (MATCH_MP_TAC IN_SUBRING_NUM THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
        ((MATCH_MP_TAC IN_SUBRING_SUB ORELSE MATCH_MP_TAC IN_SUBRING_ADD ORELSE
          MATCH_MP_TAC IN_SUBRING_MUL) THEN
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC THEN in_tac]) ORELSE
        (MATCH_MP_TAC IN_SUBRING_POW THEN
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; in_tac])) g in
     in_tac);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "wmul" (el 0 cs) THEN LABEL_TAC "wv" (el 1 cs) THEN
    LABEL_TAC "wm" (el 2 cs) THEN ASSUME_TAC(el 3 cs))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    QBAR_VALUATION_OF_INT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "wint")] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "wpow" (el 0 cs) THEN LABEL_TAC "wdv" (el 2 cs)) THEN
  ABBREV_TAC `cB = ring_of_int k (ec_c4(integer_ring,B1,B2,B3,B4,B6)):A` THEN
  ABBREV_TAC `dB = ring_of_int k (ec_disc(integer_ring,B1,B2,B3,B4,B6)):A` THEN
  SUBGOAL_THEN
   `((cB:A) IN ring_carrier k /\ dB IN ring_carrier k) /\
    (~(cB = ring_0 k) /\ ~(dB = ring_0 k)) /\
    (w:A->real) cB = &(index l
      (num_of_int(abs(ec_c4(integer_ring,B1,B2,B3,B4,B6))))) /\
    w dB = &(index l (num_of_int(abs(ec_disc(integer_ring,B1,B2,B3,B4,B6)))))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cB"; "dB"] THEN REWRITE_TAC[RING_OF_INT] THEN
    ASM_SIMP_TAC[RING_OF_INT_EQ_0; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k cB 3 IN ring_carrier k /\
    ~(ring_pow k cB 3 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN DISCH_TAC THEN
  UNDISCH_TAC `(&l:int) pow n divides ec_disc(integer_ring,B1,B2,B3,B4,B6)`
    THEN
  ASM_SIMP_TAC[INT_PRIMEPOW_DIVIDES_INDEX; INT_POW_EQ_0] THEN
  REWRITE_TAC[INT_ABS_POW] THEN SIMP_TAC[NUM_OF_INT_POW; INT_ABS_POS] THEN
  ASM_SIMP_TAC[INDEX_EXP] THEN
  POP_ASSUM MP_TAC THEN ARITH_TAC);;

the_interface := mg_frey_cofixed_good_saved_interface;;
type_invention_error := mg_frey_cofixed_good_saved_tie;;
