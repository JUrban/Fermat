(* ========================================================================= *)
(* The discriminant of an integral model with the j-invariant of Velu's      *)
(* quotient, at a multiplicative prime.                                      *)
(*                                                                           *)
(* QBAR_VALUATION_OF_INT: a real valuation w of a place over l of an         *)
(* algebraic closure of Q (MRE_VAL) with w(l) = 1 takes the value            *)
(* index l (num_of_int(abs n)) at a nonzero integer n.                       *)
(* EC_VELU_DISC_INDEX_ZERO_COMPONENT: for a point Q of odd prime order p in  *)
(* the zero component at a place over a multiplicative prime l not p, an     *)
(* integral model B whose j-invariant is the one of Velu's quotient by Q     *)
(* and whose c4 is prime to l has ord_l disc(B) = p ord_l disc: the          *)
(* criterion TATE_CUSP_CRITERION_JQUOT_VELU read through w.                  *)
(* General lemmas: INT_INDEX_NOT_DIVIDES, QBAR_VALUATION_OF_INT.             *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)

let mg_frey_cofixed_val_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/tatecuspvelu.ml";;

let mg_frey_cofixed_val_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The index of an integer not divisible by the prime, and the real          *)
(* valuation of a place over l on the integers.                              *)
(* ------------------------------------------------------------------------- *)

let INT_INDEX_NOT_DIVIDES = prove
 (`!l (x:int). ~(&l divides x) ==> index l (num_of_int(abs x)) = 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INDEX_ZERO THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
  REWRITE_TAC[num_divides] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS]);;

(* A valuation w of a place over l with w(l) = 1 takes the value index l n   *)
(* at a nonzero integer n.                                                   *)
let QBAR_VALUATION_OF_INT = prove
 (`!(k:A ring) l v m (w:A->real).
        field k /\ ring_char k = 0 /\ prime l /\
        valuation_lies_over k (v,m) l /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        w(ring_of_num k l) = &1
        ==> !n. ~(n = &0)
                ==> w(ring_of_int k n) = &(index l (num_of_int(abs n)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) [0;1;2;3;7]) THEN
    LABEL_TAC "wmul" (el 4 cs) THEN LABEL_TAC "wv" (el 5 cs) THEN
    LABEL_TAC "wm" (el 6 cs)) THEN
  X_GEN_TAC `n:int` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `n:int`] FRA_INT_INDEX_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `i = index l (num_of_int(abs(n:int)))` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_of_int k n:A =
    ring_mul k (ring_pow k (ring_of_num k l) i) (ring_of_int k e)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_POW; RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num k l = ring_0 (k:A ring)) /\
    ~(ring_of_int k e = ring_0 (k:A ring)) /\
    ~(ring_of_int k e IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; RING_OF_INT_EQ_0; DIVIDES_ZERO;
                    INT_DIVIDES_ZERO] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&l:int) divides &0)` THEN
    REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_of_num k l:A`; `i:num`]) THEN
  ASM_REWRITE_TAC[RING_OF_NUM; REAL_MUL_RID] THEN DISCH_TAC THEN
  USE_THEN "wmul" (MP_TAC o SPECL
   [`ring_pow k (ring_of_num k l) i:A`; `ring_of_int k e:A`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_OF_NUM; RING_OF_INT;
                 INTEGRAL_DOMAIN_POW_EQ_0];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "wv" (MP_TAC o SPEC `ring_of_int k e:A`) THEN
  REMOVE_THEN "wm" (MP_TAC o SPEC `ring_of_int k e:A`) THEN
  ASM_SIMP_TAC[RING_OF_INT; IN_SUBRING_INT] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The law at l in integers: for a point Q of odd prime order p in the zero  *)
(* component at a place over a multiplicative prime l not p, an integral     *)
(* model B with the j-invariant of Velu's quotient by Q and with c4 prime    *)
(* to l has ord_l disc(B) = p ord_l disc (TATE_CUSP_CRITERION_JQUOT_VELU     *)
(* read through a valuation of the place: QBAR_VALUATION_OF_INT).            *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_DISC_INDEX_ZERO_COMPONENT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 B1 B2 B3 B4 B6 p Q l v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
          galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
          ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
        prime l /\ (&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&l:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        ~((&l:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
        valuation_lies_over k (v,m) l /\ prime p /\ ~(p = 2) /\ ~(p = l) /\
        Q IN group_carrier(ec_group (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)) Q = p /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q /\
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
          A3,ring_of_int k A4,ring_of_int k A6) Q ((p - 1) DIV 2))))
        ==> index l (num_of_int(abs(ec_disc(integer_ring,B1,B2,B3,B4,B6)))) =
            p * index l
              (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `l:num`; `v:A->bool`; `m:A->bool`;
                 `p:num`; `Q:(A#A)option`]
    TATE_CUSP_CRITERION_JQUOT_VELU) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t ->
      is_const t && fst(dest_const t) = "ec_velu_quotient")) (concl th))) THEN
  SUBGOAL_THEN
   `~(ec_c4(integer_ring,A1,A2,A3,A4,A6) = &0) /\
     ~(ec_c4(integer_ring,B1,B2,B3,B4,B6) = &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~((&l:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`;
      UNDISCH_TAC `~((&l:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6))`]
        THEN
    ASM_REWRITE_TAC[INT_DIVIDES_0];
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
    LABEL_TAC "wpow" (el 0 cs) THEN LABEL_TAC "wdiv" (el 1 cs) THEN
    LABEL_TAC "wdv" (el 2 cs) THEN LABEL_TAC "wdm" (el 3 cs)) THEN
  ABBREV_TAC `cA = ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)):A` THEN
  ABBREV_TAC `dA = ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)):A` THEN
  ABBREV_TAC `cB = ring_of_int k (ec_c4(integer_ring,B1,B2,B3,B4,B6)):A` THEN
  ABBREV_TAC `dB = ring_of_int k (ec_disc(integer_ring,B1,B2,B3,B4,B6)):A` THEN
  SUBGOAL_THEN
   `((cA:A) IN ring_carrier k /\ dA IN ring_carrier k /\
     cB IN ring_carrier k /\ dB IN ring_carrier k) /\
    (~(cA = ring_0 k) /\ ~(dA = ring_0 k) /\ ~(cB = ring_0 k) /\
     ~(dB = ring_0 k)) /\
    (w:A->real) cA = &0 /\ w cB = &0 /\
    w dA = &(index l (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))))
      /\
    w dB = &(index l (num_of_int(abs(ec_disc(integer_ring,B1,B2,B3,B4,B6)))))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cA"; "dA"; "cB"; "dB"] THEN
    REWRITE_TAC[RING_OF_INT] THEN
    ASM_SIMP_TAC[RING_OF_INT_EQ_0; INT_DIVIDES_ZERO; INT_INDEX_NOT_DIVIDES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_pow k cA 3 IN ring_carrier k /\ ~(ring_pow k cA 3 = ring_0 k)) /\
    (ring_pow k cB 3 IN ring_carrier k /\ ~(ring_pow k cB 3 = ring_0 k)) /\
    (ring_div k (ring_pow k cA 3) dA IN ring_carrier k /\
     ~(ring_div k (ring_pow k cA 3) dA = ring_0 k)) /\
    (ring_div k (ring_pow k cB 3) dB IN ring_carrier k /\
     ~(ring_div k (ring_pow k cB 3) dB = ring_0 k)) /\
    ring_pow k (ring_div k (ring_pow k cA 3) dA) p IN ring_carrier k /\
    ~(ring_pow k (ring_div k (ring_pow k cA 3) dA) p = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_DIV; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_DIV_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  REAL_ARITH_TAC);;

the_interface := mg_frey_cofixed_val_saved_interface;;
type_invention_error := mg_frey_cofixed_val_saved_tie;;
