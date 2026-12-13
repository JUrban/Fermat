(* ========================================================================= *)
(* Formal power series operations: truncation (powser_trunc), composition of *)
(* a univariate series with a series (powser_compose), the partial           *)
(* derivative with respect to a variable (powser_pderiv) and setting a       *)
(* variable to zero (powser_zero_var), with general lemmas on them           *)
(* (composition is a ring homomorphism, the product and chain rules,         *)
(* truncation and its congruences, subrings and inverses of power series).   *)
(*                                                                           *)
(* Elliptic/formalgroup.ml loads this file.                                  *)
(*                                                                           *)
(* As in Elliptic/, the body runs under prioritize_real() and                *)
(* type_invention_error := true, with the caller's interface and flag        *)
(* restored at the end. The file needs only Library/ringtheory.ml.           *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file.                                                          *)
let ellport_powseries_iface = !the_interface;;
let ellport_powseries_tie = !type_invention_error;;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Power series operations: truncation, composition, the partial derivative  *)
(* with respect to a variable, and setting a variable to zero.               *)
(* ------------------------------------------------------------------------- *)

let powser_trunc = new_definition
 `powser_trunc (r:A ring) n (p:(V->num)->A) =
        \m:V->num. if monomial_deg m <= n then p m else ring_0 r`;;

(* Composition f(g) of a univariate power series f with a power series g; *)
(* it is the usual composition when g has zero constant term.             *)

let powser_compose = new_definition
 `powser_compose (r:A ring) (f:(1->num)->A) (g:(V->num)->A) =
        \m:V->num. ring_sum r (0..monomial_deg m)
                     (\n. ring_mul r (coeff n f)
                                     (ring_pow (powser_ring r (:V)) g n m))`;;

(* Partial derivative with respect to the variable v. *)

let powser_pderiv = new_definition
 `powser_pderiv (r:A ring) (v:V) (p:(V->num)->A) =
        \m:V->num. ring_mul r (ring_of_num r (m v + 1))
                              (p (\i. if i = v then m i + 1 else m i))`;;

(* Setting the variable v to zero. *)

let powser_zero_var = new_definition
 `powser_zero_var (r:A ring) (v:V) (p:(V->num)->A) =
        \m:V->num. if m v = 0 then p m else ring_0 r`;;

(* ------------------------------------------------------------------------- *)
(* Composition and truncation of power series.                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Powers in the power series ring.                                          *)
(* ------------------------------------------------------------------------- *)

let SVC_POW_IN_CARRIER = prove
 (`!(r:A ring) (g:(V->num)->A) n m.
        ring_pow (powser_ring r (:V)) g n m IN ring_carrier r`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ring_pow; POWSER_RING; poly_1; poly_const; poly_mul] THEN
  GEN_TAC THEN TRY COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1; RING_SUM]);;

let SVC_POWERSERIES_POW = prove
 (`!(r:A ring) (g:(V->num)->A) n.
        ring_powerseries r g
        ==> ring_powerseries r (ring_pow (powser_ring r (:V)) g n)`,
  REWRITE_TAC[GSYM poly_pow; RING_POWERSERIES_POW]);;

let SVC_POW_POWSER = prove
 (`!(r:A ring) s (g:(V->num)->A) n.
        g IN ring_carrier(powser_ring r s)
        ==> ring_pow (powser_ring r (:V)) g n IN
            ring_carrier(powser_ring r s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow (powser_ring r (:V)) (g:(V->num)->A) n =
                ring_pow (powser_ring r s) g n` SUBST1_TAC THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES]; ASM_SIMP_TAC[RING_POW]]);;

let SVC_POW_ORDER = prove
 (`!(r:A ring) (g:(V->num)->A) n m.
        ring_powerseries r g /\ g monomial_1 = ring_0 r /\
        monomial_deg m < n
        ==> ring_pow (powser_ring r (:V)) g n m = ring_0 r`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[LT] THEN
  X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  REWRITE_TAC[ring_pow; POWSER_RING; poly_mul] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN
  REWRITE_TAC[FORALL_IN_GSPEC; IMP_CONJ] THEN
  MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN DISCH_THEN(K ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_powerseries]) THEN
  ASM_CASES_TAC `FINITE(monomial_vars(m1:V->num))` THENL
   [ALL_TAC; ASM_SIMP_TAC[INFINITE; RING_MUL_LZERO; SVC_POW_IN_CARRIER]] THEN
  ASM_CASES_TAC `FINITE(monomial_vars(m2:V->num))` THENL
   [ALL_TAC;
    SUBGOAL_THEN `ring_pow (powser_ring r (:V)) (g:(V->num)->A) n m2 =
                  ring_0 r` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `g:(V->num)->A`; `n:num`]
        RING_POWERSERIES_POW) THEN
      ASM_REWRITE_TAC[poly_pow; ring_powerseries; INFINITE] THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO]]] THEN
  ASM_CASES_TAC `m1:V->num = monomial_1` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; SVC_POW_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `monomial_deg(m2:V->num) < n`
   (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO]) THEN
  UNDISCH_TAC `monomial_deg (monomial_mul m1 m2:V->num) = n \/
               monomial_deg (monomial_mul m1 m2:V->num) < n` THEN
  ASM_SIMP_TAC[MONOMIAL_DEG_MUL; MONOMIAL] THEN
  MP_TAC(ISPEC `m1:V->num` MONOMIAL_DEG_EQ_0_ALT) THEN
  ASM_REWRITE_TAC[MONOMIAL] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Truncation.                                                               *)
(* ------------------------------------------------------------------------- *)

let SVC_TRUNC_EQ = prove
 (`!(r:A ring) n (p:(V->num)->A) q.
        powser_trunc r n p = powser_trunc r n q <=>
        !m. monomial_deg m <= n ==> p m = q m`,
  REWRITE_TAC[FUN_EQ_THM; powser_trunc] THEN MESON_TAC[]);;

let SVC_EQ_TRUNC = prove
 (`!(r:A ring) (p:(V->num)->A) q.
        (!n. powser_trunc r n p = powser_trunc r n q) ==> p = q`,
  REWRITE_TAC[SVC_TRUNC_EQ; FUN_EQ_THM] THEN MESON_TAC[LE_REFL]);;

let SVC_TRUNC_TRUNC = prove
 (`!(r:A ring) n (p:(V->num)->A).
        powser_trunc r n (powser_trunc r n p) = powser_trunc r n p`,
  REWRITE_TAC[SVC_TRUNC_EQ] THEN REWRITE_TAC[powser_trunc] THEN SIMP_TAC[]);;

let SVC_COEFF_TRUNC = prove
 (`!(r:A ring) n i (f:(1->num)->A).
        coeff i (powser_trunc r n f) = if i <= n then coeff i f else ring_0 r`,
  REWRITE_TAC[coeff; powser_trunc; MONOMIAL_DEG_UNIVARIATE]);;

let SVC_TRUNC_POWERSERIES = prove
 (`!(r:A ring) n (p:(V->num)->A).
        ring_powerseries r p ==> ring_powerseries r (powser_trunc r n p)`,
  REWRITE_TAC[ring_powerseries; powser_trunc] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]);;

let POWSER_TRUNC_IN_CARRIER = prove
 (`!(r:A ring) n (p:(V->num)->A) s.
        p IN ring_carrier(powser_ring r s)
        ==> powser_trunc r n p IN ring_carrier(powser_ring r s) /\
            (FINITE s ==> powser_trunc r n p IN ring_carrier(poly_ring r s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_CARRIER_POWSER_RING; RING_CARRIER_POLY_RING; IN_ELIM_THM;
              powser_trunc] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    SIMP_TAC[] THEN DISCH_TAC THEN DISCH_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{m:V->num | (!i. i IN s ==> m i IN 0..n) /\
                          (!i. ~(i IN s) ==> m i = 0)}` THEN
  ASM_SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `m:V->num` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `monomial s (m:V->num)` MP_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[monomial] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`m:V->num`; `n:num`; `monomial_vars(m:V->num)`]
    NSUM_POS_BOUND) THEN
  ASM_REWRITE_TAC[GSYM monomial_deg] THEN
  UNDISCH_TAC `monomial_vars(m:V->num) SUBSET s` THEN
  REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  MESON_TAC[LE_0]);;

let POWSER_TRUNC_ADD = prove
 (`!(r:A ring) n (p:(V->num)->A) q.
        powser_trunc r n (poly_add r p q) =
        poly_add r (powser_trunc r n p) (powser_trunc r n q)`,
  REWRITE_TAC[FUN_EQ_THM; powser_trunc; poly_add] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SIMP_TAC[RING_ADD_LZERO; RING_0]);;

let POWSER_TRUNC_MUL = prove
 (`!(r:A ring) n (p:(V->num)->A) q.
        ring_powerseries r p /\ ring_powerseries r q
        ==> powser_trunc r n (poly_mul r p q) =
            powser_trunc r n
             (poly_mul r (powser_trunc r n p) (powser_trunc r n q))`,
  REWRITE_TAC[ring_powerseries; INFINITE] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SVC_TRUNC_EQ] THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  REWRITE_TAC[poly_mul] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[powser_trunc] THEN
  ASM_CASES_TAC `FINITE(monomial_vars(m1:V->num))` THENL
   [ASM_CASES_TAC `FINITE(monomial_vars(m2:V->num))` THENL
     [SUBGOAL_THEN
       `monomial_deg(m1:V->num) <= n /\ monomial_deg(m2:V->num) <= n`
       (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `monomial_deg(monomial_mul m1 m2:V->num) <= n` THEN
      ASM_SIMP_TAC[MONOMIAL_DEG_MUL; MONOMIAL] THEN ARITH_TAC;
      ASM_SIMP_TAC[COND_ID] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_0]];
    ASM_SIMP_TAC[COND_ID] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_0]]);;

let SVC_TRUNC_MUL_CONG = prove
 (`!(r:A ring) n (p:(V->num)->A) q p' q'.
        ring_powerseries r p /\ ring_powerseries r q /\
        ring_powerseries r p' /\ ring_powerseries r q' /\
        powser_trunc r n p = powser_trunc r n p' /\
        powser_trunc r n q = powser_trunc r n q'
        ==> powser_trunc r n (poly_mul r p q) =
            powser_trunc r n (poly_mul r p' q')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`; `p':(V->num)->A`; `q':(V->num)->A`]
    POWSER_TRUNC_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`; `p:(V->num)->A`; `q:(V->num)->A`]
    POWSER_TRUNC_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

let SVC_TRUNC_POW = prove
 (`!(r:A ring) n (g:(V->num)->A) k.
        ring_powerseries r g
        ==> powser_trunc r n (ring_pow (powser_ring r (:V)) g k) =
            powser_trunc r n
              (ring_pow (powser_ring r (:V)) (powser_trunc r n g) k)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ring_pow] THEN
  REWRITE_TAC[POWSER_RING] THEN MATCH_MP_TAC SVC_TRUNC_MUL_CONG THEN
  ASM_SIMP_TAC[SVC_TRUNC_TRUNC; SVC_TRUNC_POWERSERIES; SVC_POWERSERIES_POW]);;

(* ------------------------------------------------------------------------- *)
(* Composition: basic facts.                                                 *)
(* ------------------------------------------------------------------------- *)

let SVC_SUM_DELTA_MUL = prove
 (`!(r:A ring) s k a (h:num->A).
        a IN ring_carrier r /\ (!n. h n IN ring_carrier r)
        ==> ring_sum r s
              (\n. ring_mul r (if n = k then a else ring_0 r) (h n)) =
            if k IN s then ring_mul r a (h k) else ring_0 r`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\n. if n = k then ring_mul r a ((h:num->A) k)
                      else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

let SVC_COMPOSE_EXPAND = prove
 (`!(r:A ring) (f:(1->num)->A) (g:(V->num)->A) N.
        ring_powerseries r f /\
        ring_powerseries r g /\ g monomial_1 = ring_0 r /\
        (!i. N < i ==> coeff i f = ring_0 r)
        ==> powser_compose r f g =
            \m. ring_sum r (0..N)
                  (\i. ring_mul r (coeff i f)
                                  (ring_pow (powser_ring r (:V)) g i m))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; powser_compose] THEN
  X_GEN_TAC `m:V->num` THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (0..monomial_deg(m:V->num) + N)
     (\i. ring_mul r (coeff i (f:(1->num)->A))
           (ring_pow (powser_ring r (:V)) (g:(V->num)->A) i m))` THEN
  CONJ_TAC THENL [CONV_TAC SYM_CONV; ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_SUPERSET THEN
  REWRITE_TAC[SUBSET_NUMSEG; IN_NUMSEG; LE_0; NOT_LE] THEN
  (CONJ_TAC THENL [ARITH_TAC; ALL_TAC]) THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SVC_POW_ORDER; RING_MUL_RZERO; RING_MUL_LZERO;
               COEFF_IN_CARRIER; SVC_POW_IN_CARRIER]);;

let SVC_COMPOSE_POWERSERIES = prove
 (`!(r:A ring) (f:(1->num)->A) (g:(V->num)->A).
        ring_powerseries r f /\ ring_powerseries r g
        ==> ring_powerseries r (powser_compose r f g)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [ring_powerseries] THEN
  REWRITE_TAC[powser_compose; RING_SUM] THEN
  X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `g:(V->num)->A`; `i:num`]
    SVC_POWERSERIES_POW) THEN
  ASM_REWRITE_TAC[ring_powerseries] THEN
  DISCH_THEN(MP_TAC o SPEC `m:V->num` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; COEFF_IN_CARRIER]);;

let POWSER_COMPOSE_IN_CARRIER = prove
 (`!(r:A ring) (f:(1->num)->A) (g:(V->num)->A) s.
        f IN ring_carrier(powser_ring r (:1)) /\
        g IN ring_carrier(powser_ring r s) /\ g monomial_1 = ring_0 r
        ==> powser_compose r f g IN ring_carrier(powser_ring r s) /\
            powser_compose r f g monomial_1 = coeff 0 f`,
  REWRITE_TAC[GSYM RING_POWERSERIES] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; powser_compose;
                RING_SUM] THEN
    X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `g:(V->num)->A`; `i:num`]
      SVC_POW_POWSER) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `m:V->num` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; COEFF_IN_CARRIER];
    REWRITE_TAC[powser_compose; MONOMIAL_DEG_1; RING_SUM_CLAUSES_NUMSEG] THEN
    REWRITE_TAC[ring_pow; POWSER_RING; poly_1; poly_const] THEN
    ASM_SIMP_TAC[RING_MUL_RID; COEFF_IN_CARRIER; RING_MUL; RING_1]]);;

let POWSER_COMPOSE_CONST = prove
 (`!(r:A ring) c (g:(V->num)->A).
        c IN ring_carrier r
        ==> powser_compose r (poly_const r c) g = poly_const r c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; powser_compose; COEFF_POLY_CONST] THEN
  X_GEN_TAC `m:V->num` THEN
  ASM_SIMP_TAC[SVC_SUM_DELTA_MUL; SVC_POW_IN_CARRIER] THEN
  REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL; ring_pow; POWSER_RING; poly_1;
              poly_const] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]);;

let POWSER_COMPOSE_VAR = prove
 (`!(r:A ring) (g:(V->num)->A).
        g IN ring_carrier(powser_ring r (:V)) /\ g monomial_1 = ring_0 r
        ==> powser_compose r (poly_var r one) g = g`,
  REWRITE_TAC[GSYM RING_POWERSERIES] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_var r one:(1->num)->A`;
                 `g:(V->num)->A`; `1`] SVC_COMPOSE_EXPAND) THEN
  ASM_REWRITE_TAC[RING_POWERSERIES_VAR; COEFF_POLY_VAR] THEN
  ANTS_TAC THENL
   [SIMP_TAC[ARITH_RULE `1 < (i:num) ==> ~(i = 1)`];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  ASM_SIMP_TAC[SVC_SUM_DELTA_MUL; SVC_POW_IN_CARRIER; RING_1] THEN
  REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL] THEN
  ASM_SIMP_TAC[RING_MUL_LID; SVC_POW_IN_CARRIER] THEN
  ASM_SIMP_TAC[RING_POW_1; GSYM RING_POWERSERIES]);;

let POWSER_COMPOSE_NEG_ARG = prove
 (`!(r:A ring) (f:(1->num)->A) (g:(V->num)->A).
        f IN ring_carrier(powser_ring r (:1)) /\
        g IN ring_carrier(powser_ring r (:V))
        ==> ((!j. ODD j ==> coeff j f = ring_0 r)
             ==> powser_compose r f (poly_neg r g) = powser_compose r f g) /\
            ((!j. EVEN j ==> coeff j f = ring_0 r)
             ==> powser_compose r f (poly_neg r g) =
                 poly_neg r (powser_compose r f g))`,
  REWRITE_TAC[GSYM RING_POWERSERIES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ring_pow (powser_ring r (:V)) (poly_neg r g) n =
        if EVEN n then ring_pow (powser_ring r (:V)) g n
        else poly_neg r (ring_pow (powser_ring r (:V)) (g:(V->num)->A) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `poly_neg r (g:(V->num)->A) = ring_neg (powser_ring r (:V)) g`
    SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_NEG; GSYM RING_POWERSERIES] THEN
    REWRITE_TAC[POWSER_RING];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_THEN(LABEL_TAC "c") THEN
  REWRITE_TAC[FUN_EQ_THM; powser_compose] THEN X_GEN_TAC `m:V->num` THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `coeff n (f:(1->num)->A) = ring_0 r` SUBST1_TAC THENL
     [USE_THEN "c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM NOT_EVEN];
      REWRITE_TAC[poly_neg] THEN
      SIMP_TAC[RING_MUL_LZERO; RING_NEG; SVC_POW_IN_CARRIER]];
    REWRITE_TAC[poly_neg] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_NEG; FINITE_NUMSEG; RING_MUL;
                 COEFF_IN_CARRIER; SVC_POW_IN_CARRIER] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [SUBGOAL_THEN `coeff n (f:(1->num)->A) = ring_0 r` SUBST1_TAC THENL
       [USE_THEN "c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        SIMP_TAC[RING_MUL_LZERO; RING_NEG_0; SVC_POW_IN_CARRIER]];
      ASM_SIMP_TAC[RING_MUL_RNEG; COEFF_IN_CARRIER; SVC_POW_IN_CARRIER]]]);;

(* ------------------------------------------------------------------------- *)
(* Composition and truncation.                                               *)
(* ------------------------------------------------------------------------- *)

let SVC_COMPOSE_TRUNC_F = prove
 (`!(r:A ring) n (f:(1->num)->A) (g:(V->num)->A).
        powser_trunc r n (powser_compose r f g) =
        powser_trunc r n (powser_compose r (powser_trunc r n f) g)`,
  REWRITE_TAC[SVC_TRUNC_EQ; powser_compose; SVC_COEFF_TRUNC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let SVC_COMPOSE_TRUNC_G = prove
 (`!(r:A ring) n (f:(1->num)->A) (g:(V->num)->A).
        ring_powerseries r g
        ==> powser_trunc r n (powser_compose r f g) =
            powser_trunc r n (powser_compose r f (powser_trunc r n g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SVC_TRUNC_EQ; powser_compose] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`; `g:(V->num)->A`; `i:num`]
    SVC_TRUNC_POW) THEN
  ASM_REWRITE_TAC[SVC_TRUNC_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let POWSER_COMPOSE_TRUNC = prove
 (`!(r:A ring) n (f:(1->num)->A) (g:(V->num)->A).
        f IN ring_carrier(powser_ring r (:1)) /\
        g IN ring_carrier(powser_ring r (:V)) /\ g monomial_1 = ring_0 r
        ==> powser_trunc r n (powser_compose r f g) =
            powser_trunc r n
             (powser_compose r (powser_trunc r n f) (powser_trunc r n g))`,
  REWRITE_TAC[GSYM RING_POWERSERIES] THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [SVC_COMPOSE_TRUNC_F] THEN
  MATCH_MP_TAC SVC_COMPOSE_TRUNC_G THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Composition is a ring homomorphism.                                       *)
(* ------------------------------------------------------------------------- *)

let SVC_COMPOSE_ADD = prove
 (`!(r:A ring) (f1:(1->num)->A) f2 (g:(V->num)->A).
        ring_powerseries r f1 /\ ring_powerseries r f2
        ==> powser_compose r (poly_add r f1 f2) g =
            poly_add r (powser_compose r f1 g) (powser_compose r f2 g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; powser_compose; COEFF_POLY_ADD] THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[poly_add] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; COEFF_IN_CARRIER; SVC_POW_IN_CARRIER] THEN
  MATCH_MP_TAC RING_SUM_ADD THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; COEFF_IN_CARRIER;
               SVC_POW_IN_CARRIER]);;

let SVC_COMPOSE_POLY_EXTEND = prove
 (`!(r:A ring) (f:(1->num)->A) (g:(V->num)->A).
        f IN ring_carrier(poly_ring r (:1)) /\
        ring_powerseries r g /\ g monomial_1 = ring_0 r
        ==> powser_compose r f g =
            poly_extend (r,powser_ring r (:V)) (poly_const r) (\i. g) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `powser_ring (r:A ring) (:V)`;
                 `poly_const r:A->(V->num)->A`; `(\i:1. g):1->(V->num)->A`;
                 `f:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST; GSYM RING_POWERSERIES] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POWSER_SUM o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[POWSER_CONST] THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POWERSERIES; COEFF_IN_CARRIER_ALT;
                 RING_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[POWSER_RING] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST; COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL;
               SVC_POWERSERIES_POW] THEN
  MATCH_MP_TAC SVC_COMPOSE_EXPAND THEN
  ASM_SIMP_TAC[COEFF_ABOVE_DEG; RING_POLYNOMIAL;
               RING_POLYNOMIAL_IMP_POWERSERIES]);;

let SVC_COMPOSE_MUL_POLY = prove
 (`!(r:A ring) (f1:(1->num)->A) f2 (g:(V->num)->A).
        f1 IN ring_carrier(poly_ring r (:1)) /\
        f2 IN ring_carrier(poly_ring r (:1)) /\
        ring_powerseries r g /\ g monomial_1 = ring_0 r
        ==> powser_compose r (poly_mul r f1 f2) g =
            poly_mul r (powser_compose r f1 g) (powser_compose r f2 g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_mul r (f1:(1->num)->A) f2 IN ring_carrier(poly_ring r (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    MATCH_MP_TAC RING_POLYNOMIAL_MUL THEN ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ASM_SIMP_TAC[SVC_COMPOSE_POLY_EXTEND]] THEN
  MP_TAC(ISPECL [`r:A ring`; `powser_ring (r:A ring) (:V)`; `(:1)`;
                 `poly_const r:A->(V->num)->A`; `(\i:1. g):1->(V->num)->A`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST; GSYM RING_POWERSERIES] THEN
  DISCH_THEN(MP_TAC o SPECL [`f1:(1->num)->A`; `f2:(1->num)->A`] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING; POWSER_RING]);;

let SVC_COMPOSE_MUL = prove
 (`!(r:A ring) (f1:(1->num)->A) f2 (g:(V->num)->A).
        ring_powerseries r f1 /\ ring_powerseries r f2 /\
        ring_powerseries r g /\ g monomial_1 = ring_0 r
        ==> powser_compose r (poly_mul r f1 f2) g =
            poly_mul r (powser_compose r f1 g) (powser_compose r f2 g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `r:A ring` SVC_EQ_TRUNC) THEN
  X_GEN_TAC `n:num` THEN
  TRANS_TAC EQ_TRANS
   `powser_trunc r n
     (powser_compose r
       (poly_mul r (powser_trunc r n f1) (powser_trunc r n f2))
       (g:(V->num)->A))` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SVC_COMPOSE_TRUNC_F] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC POWSER_TRUNC_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_trunc r n (f1:(1->num)->A) IN ring_carrier(poly_ring r (:1)) /\
    powser_trunc r n (f2:(1->num)->A) IN ring_carrier(poly_ring r (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(MESON[POWSER_TRUNC_IN_CARRIER; FINITE_1]
     `p IN ring_carrier(powser_ring (r:A ring) (:1))
      ==> powser_trunc r n p IN ring_carrier(poly_ring r (:1))`) THEN
    ASM_REWRITE_TAC[GSYM RING_POWERSERIES];
    ASM_SIMP_TAC[SVC_COMPOSE_MUL_POLY]] THEN
  MATCH_MP_TAC SVC_TRUNC_MUL_CONG THEN
  ASM_SIMP_TAC[SVC_COMPOSE_POWERSERIES; RING_POLYNOMIAL_IMP_POWERSERIES;
               RING_POLYNOMIAL; GSYM SVC_COMPOSE_TRUNC_F]);;

let POWSER_COMPOSE_HOMOMORPHISM = prove
 (`!(r:A ring) (g:(V->num)->A) s.
        g IN ring_carrier(powser_ring r s) /\ g monomial_1 = ring_0 r
        ==> ring_homomorphism(powser_ring r (:1),powser_ring r s)
                             (\f. powser_compose r f g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries r (g:(V->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POWERSERIES; POWSER_RING_MONO; SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[POWSER_COMPOSE_IN_CARRIER];
    REWRITE_TAC[POWSER_RING; poly_1] THEN
    MATCH_MP_TAC POWSER_COMPOSE_CONST THEN REWRITE_TAC[RING_1];
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
    ASM_SIMP_TAC[SVC_COMPOSE_ADD];
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
    ASM_SIMP_TAC[SVC_COMPOSE_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Composition of polynomials and evaluation.                                *)
(* ------------------------------------------------------------------------- *)

let POWSER_COMPOSE_POLY_EVALUATE = prove
 (`!(r:A ring) (f:(1->num)->A) (g:(V->num)->A) s x.
        f IN ring_carrier(poly_ring r (:1)) /\
        g IN ring_carrier(poly_ring r s) /\ g monomial_1 = ring_0 r /\
        (!i. i IN s ==> x i IN ring_carrier r)
        ==> powser_compose r f g IN ring_carrier(poly_ring r s) /\
            poly_evaluate r (powser_compose r f g) x =
            poly_evaluate r f (\i:1. poly_evaluate r g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries r (g:(V->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[POLY_IN_POWSER_RING; RING_POWERSERIES; POWSER_RING_MONO;
                  SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_compose r f g =
    ring_sum (poly_ring r s) (0..poly_deg r f)
      (\i. ring_mul (poly_ring r s) (poly_const r (coeff i f))
                    (ring_pow (poly_ring r s) (g:(V->num)->A) i))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) POLY_SUM o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[POLY_CONST; RING_POW; COEFF_IN_CARRIER_ALT;
                   RING_POLYNOMIAL];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[POWSER_MUL_CONST; COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL;
                 RING_POWERSERIES_POW] THEN
    REWRITE_TAC[poly_pow] THEN MATCH_MP_TAC SVC_COMPOSE_EXPAND THEN
    ASM_SIMP_TAC[COEFF_ABOVE_DEG; RING_POLYNOMIAL;
                 RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `x:V->A`]
    RING_HOMOMORPHISM_POLY_EVALUATE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVALUATE_RING_SUM o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW; POLY_CONST;
                 COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM poly_eval] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_EXPAND o rand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_EVALUATE]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[POLY_CONST; RING_POW; COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL;
               POLY_EVALUATE_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Partial derivatives, and setting a variable to zero.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Basic facts about the partial derivative.                                 *)
(* ------------------------------------------------------------------------- *)

let SVD_MONOMIAL_SUCC = prove
 (`!(v:V) m. (\i. if i = v then m i + 1 else m i) =
             monomial_mul (monomial_var v) m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; monomial_mul; monomial_var] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC);;

let SVD_PDERIV_ALT = prove
 (`!(r:A ring) (v:V) p.
        powser_pderiv r v p =
        \m. ring_mul r (ring_of_num r (m v + 1))
                       (p (monomial_mul (monomial_var v) m))`,
  REWRITE_TAC[powser_pderiv; SVD_MONOMIAL_SUCC]);;

let POWSER_PDERIV_IN_CARRIER = prove
 (`!(r:A ring) (v:V) p s.
        p IN ring_carrier(powser_ring r s)
        ==> powser_pderiv r v p IN ring_carrier(powser_ring r s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; INFINITE;
              poly_vars; SVD_PDERIV_ALT] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
    X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:(V->num)->A) (monomial_mul (monomial_var v) m) =
                  ring_0 r` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[MONOMIAL_VARS_MUL; FINITE_UNION];
      SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM]];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `(u:V->bool) SUBSET s ==> t SUBSET u ==> t SUBSET s`)) THEN
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC `x:V` THEN
    DISCH_THEN(X_CHOOSE_THEN `m:V->num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `monomial_mul (monomial_var v) (m:V->num)` THEN
    ASM_REWRITE_TAC[MONOMIAL_VARS_MUL; IN_UNION] THEN
    ASM_MESON_TAC[RING_MUL_RZERO; RING_OF_NUM]]);;

let SVD_RING_POWERSERIES_PDERIV = prove
 (`!(r:A ring) (v:V) p.
        ring_powerseries r p ==> ring_powerseries r (powser_pderiv r v p)`,
  REWRITE_TAC[RING_POWERSERIES; POWSER_PDERIV_IN_CARRIER]);;

let SVD_POWERSERIES_IN = prove
 (`!(r:A ring) (p:(V->num)->A) m.
        ring_powerseries r p ==> p m IN ring_carrier r`,
  SIMP_TAC[ring_powerseries]);;

let POWSER_PDERIV_ADD = prove
 (`!(r:A ring) (v:V) p q.
        ring_powerseries r p /\ ring_powerseries r q
        ==> powser_pderiv r v (poly_add r p q) =
            poly_add r (powser_pderiv r v p) (powser_pderiv r v q)`,
  REWRITE_TAC[ring_powerseries; powser_pderiv; poly_add; FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_OF_NUM]);;

let POWSER_PDERIV_CONST = prove
 (`!(r:A ring) (v:V) c. powser_pderiv r v (poly_const r c) = poly_0 r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SVD_PDERIV_ALT; poly_const; POLY_0;
              MONOMIAL_MUL_EQ_1; MONOMIAL_VAR_1] THEN
  SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM]);;

let POWSER_PDERIV_VAR = prove
 (`!(r:A ring) (v:V) u.
        powser_pderiv r v (poly_var r u) =
        if u = v then poly_1 r else poly_0 r`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC; ALL_TAC] THEN
  REWRITE_TAC[SVD_PDERIV_ALT; poly_var; MONOMIAL_MUL_EQ_VAR;
              MONOMIAL_VAR_1; MONOMIAL_VAR_EQ] THEN
  REWRITE_TAC[poly_1; poly_const; POLY_0; FUN_EQ_THM] THEN
  X_GEN_TAC `m:V->num` THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM] THEN
    REWRITE_TAC[monomial_1; ADD_CLAUSES; RING_OF_NUM_1] THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    COND_CASES_TAC THENL
     [ASM_MESON_TAC[]; SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM]]]);;

(* ------------------------------------------------------------------------- *)
(* The product rule, via the Euler operator p |-> x_v * D_v p.               *)
(* ------------------------------------------------------------------------- *)

let SVD_MONOMIAL_DIV_MUL = prove
 (`!a m:V->num. monomial_div (monomial_mul a m) a = m`,
  MONOMIAL_TAC);;

let SVD_EULER_POWERSERIES = prove
 (`!(r:A ring) (v:V) p.
        ring_powerseries r p
        ==> ring_powerseries r (\m. ring_mul r (ring_of_num r (m v)) (p m))`,
  REWRITE_TAC[ring_powerseries] THEN
  SIMP_TAC[RING_MUL; RING_OF_NUM; RING_MUL_RZERO]);;

let SVD_RING_EULER = RING_RULE
 `!(r:A ring) a b x y.
        ring_mul r (ring_add r a b) (ring_mul r x y) =
        ring_add r (ring_mul r (ring_mul r a x) y)
                   (ring_mul r x (ring_mul r b y))`;;

let SVD_EULER_MUL = prove
 (`!(r:A ring) (v:V) p q.
        ring_powerseries r p /\ ring_powerseries r q
        ==> (\m. ring_mul r (ring_of_num r (m v)) (poly_mul r p q m)) =
            poly_add r
             (poly_mul r (\m. ring_mul r (ring_of_num r (m v)) (p m)) q)
             (poly_mul r p (\m. ring_mul r (ring_of_num r (m v)) (q m)))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[poly_add] THEN
  ASM_CASES_TAC `FINITE(monomial_vars(m:V->num))` THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_powerseries]) THEN
    REWRITE_TAC[poly_mul] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_LMUL; GSYM RING_SUM_ADD; RING_OF_NUM;
                 MONOMIAL_FINITE_DIVISORPAIRS; RING_MUL; FORALL_IN_GSPEC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[monomial_mul; RING_OF_NUM_ADD] THEN
    ASM_SIMP_TAC[SVD_RING_EULER; RING_OF_NUM];
    SUBGOAL_THEN `!h:(V->num)->A. ring_powerseries r h ==> h m = ring_0 r`
    MP_TAC THENL [ASM_SIMP_TAC[ring_powerseries; INFINITE]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `poly_mul r p q:(V->num)->A` th) THEN
      MP_TAC(SPEC `poly_mul r (\m. ring_mul r (ring_of_num r (m v)) (p m))
                     (q:(V->num)->A)` th) THEN
      MP_TAC(SPEC `poly_mul r (p:(V->num)->A)
                     (\m. ring_mul r (ring_of_num r (m v)) (q m))` th)) THEN
    ASM_SIMP_TAC[RING_POWERSERIES_MUL; SVD_EULER_POWERSERIES] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_ADD_LZERO; RING_0]]);;

let SVD_VAR_PDERIV = prove
 (`!(r:A ring) (v:V) p.
        ring_powerseries r p
        ==> poly_mul r (poly_var r v) (powser_pderiv r v p) =
            \m. ring_mul r (ring_of_num r (m v)) (p m)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[POWSER_VAR_MUL; SVD_RING_POWERSERIES_PDERIV] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[SVD_PDERIV_ALT; MONOMIAL_VAR_DIVIDES] THEN
  REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `monomial_mul (monomial_var v) (monomial_div m (monomial_var v)) =
      (m:V->num) /\
      monomial_div m (monomial_var v) v + 1 = m v`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[FUN_EQ_THM; monomial_mul; monomial_div; monomial_var] THEN
      CONJ_TAC THENL [GEN_TAC; ALL_TAC] THEN
      REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_powerseries]) THEN
    ASM_SIMP_TAC[RING_OF_NUM_0; RING_MUL_LZERO]]);;

let SVD_VAR_MUL_CANCEL = prove
 (`!(r:A ring) (v:V) p q.
        ring_powerseries r p /\ ring_powerseries r q /\
        poly_mul r (poly_var r v) p = poly_mul r (poly_var r v) q
        ==> p = q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[POWSER_VAR_MUL] THEN REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `m:V->num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `monomial_mul (monomial_var v) (m:V->num)`) THEN
  SIMP_TAC[MONOMIAL_DIVIDES_RMUL; MONOMIAL_DIVIDES_REFL;
           SVD_MONOMIAL_DIV_MUL]);;

let SVD_RING_LEIBNIZ = RING_RULE
 `!(r:A ring) x a b p q.
        ring_mul r x (ring_add r (ring_mul r a q) (ring_mul r p b)) =
        ring_add r (ring_mul r (ring_mul r x a) q)
                   (ring_mul r p (ring_mul r x b))`;;

let POWSER_PDERIV_MUL = prove
 (`!(r:A ring) (v:V) p q.
        ring_powerseries r p /\ ring_powerseries r q
        ==> powser_pderiv r v (poly_mul r p q) =
            poly_add r (poly_mul r (powser_pderiv r v p) q)
                       (poly_mul r p (powser_pderiv r v q))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `v:V`] SVD_VAR_MUL_CANCEL) THEN
  ASM_SIMP_TAC[RING_POWERSERIES_MUL; RING_POWERSERIES_ADD;
               SVD_RING_POWERSERIES_PDERIV] THEN
  MP_TAC(ISPEC `powser_ring r (:V):((V->num)->A) ring` SVD_RING_LEIBNIZ) THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[th; RING_POWERSERIES_VAR; RING_POWERSERIES_MUL;
                 SVD_RING_POWERSERIES_PDERIV]) THEN
  ASM_SIMP_TAC[SVD_VAR_PDERIV; RING_POWERSERIES_MUL; SVD_EULER_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The chain rule.                                                           *)
(* ------------------------------------------------------------------------- *)

let SVD_RING_POW_STEP = RING_RULE
 `!(r:A ring) g p d c.
        ring_add r (ring_mul r d (ring_mul r g p))
         (ring_mul r g (ring_mul r (ring_add r c (ring_1 r))
                                   (ring_mul r p d))) =
        ring_mul r (ring_add r (ring_add r c (ring_1 r)) (ring_1 r))
                   (ring_mul r (ring_mul r g p) d)`;;

let SVD_PDERIV_POW = prove
 (`!(r:A ring) (v:V) g n.
        g IN ring_carrier(powser_ring r (:V))
        ==> powser_pderiv r v (ring_pow (powser_ring r (:V)) g (SUC n)) =
            ring_mul (powser_ring r (:V))
             (ring_of_num (powser_ring r (:V)) (SUC n))
             (ring_mul (powser_ring r (:V))
               (ring_pow (powser_ring r (:V)) g n) (powser_pderiv r v g))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `R = powser_ring r (:V):((V->num)->A) ring` THEN
  SUBGOAL_THEN
   `(!h. h IN ring_carrier (R:((V->num)->A) ring)
         ==> powser_pderiv r v h IN ring_carrier R) /\
    (!p q. p IN ring_carrier R /\ q IN ring_carrier R
           ==> powser_pderiv r v (ring_mul R p q) =
               ring_add R (ring_mul R (powser_pderiv r v p) q)
                          (ring_mul R p (powser_pderiv r (v:V) q)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[POWSER_PDERIV_IN_CARRIER] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; GSYM RING_POWERSERIES] THEN
    REWRITE_TAC[POWSER_PDERIV_MUL];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; ring_of_num] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_MUL_RID th]) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_LZERO; RING_1];
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ring_pow] THEN
    ASM_SIMP_TAC[RING_POW] THEN REWRITE_TAC[ring_pow; ring_of_num] THEN
    MATCH_MP_TAC SVD_RING_POW_STEP THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM]]);;

let SVD_PDERIV_POW_COEFF = prove
 (`!(r:A ring) (v:V) g k m.
        ring_powerseries r g
        ==> ring_mul r (ring_of_num r (m v + 1))
             (poly_pow r g (k + 1) (monomial_mul (monomial_var v) m)) =
            ring_mul r (ring_of_num r (k + 1))
             (poly_mul r (poly_pow r g k) (powser_pderiv r v g) m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `v:V`; `g:(V->num)->A`; `k:num`]
    SVD_PDERIV_POW) THEN
  ASM_REWRITE_TAC[GSYM RING_POWERSERIES] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; RING_OF_NUM_POWSER_RING; ADD1] THEN
  DISCH_THEN(MP_TAC o C AP_THM `m:V->num`) THEN
  REWRITE_TAC[ISPECL [`r:A ring`; `v:V`; `poly_pow r (g:(V->num)->A) (k + 1)`]
                SVD_PDERIV_ALT] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST; RING_OF_NUM; RING_POWERSERIES_MUL;
               RING_POWERSERIES_POW; SVD_RING_POWERSERIES_PDERIV]);;

let SVD_COMPOSE_RANGE = prove
 (`!(r:A ring) (f:(1->num)->A) (g:(V->num)->A) m N.
        ring_powerseries r f /\ ring_powerseries r g /\
        g monomial_1 = ring_0 r /\
        FINITE(monomial_vars m) /\ monomial_deg m <= N
        ==> powser_compose r f g m =
            ring_sum r (0..N) (\n. ring_mul r (coeff n f) (poly_pow r g n m))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_compose; POWSER_RING_CLAUSES] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_NUMSEG] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_NUMSEG; LE_0; NOT_LE] THEN X_GEN_TAC `n:num` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `g:(V->num)->A`; `n:num`; `m:V->num`]
    SVC_POW_ORDER) THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; COEFF_IN_CARRIER]);;

let SVD_RING_SUM_SHIFT = prove
 (`!(r:A ring) f n.
        f 0 = ring_0 r
        ==> ring_sum r (0..n+1) f = ring_sum r (0..n) (\i. f(i + 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:num->A`; `1..n+1`; `0..n+1`]
    RING_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_NUMSEG] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM(SPECL [`1`; `r:A ring`; `f:num->A`; `0`; `n:num`]
                       RING_SUM_OFFSET); ADD_CLAUSES]]);;

let SVD_POLY_MUL_LOCAL = prove
 (`!(r:A ring) (p:(V->num)->A) p' q m.
        (!m1. monomial_divides m1 m ==> p m1 = p' m1)
        ==> poly_mul r p q m = poly_mul r p' q m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_mul] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[MONOMIAL_DIVIDES_EXISTS]);;

let SVD_RING_POWERSERIES_CMUL = prove
 (`!(r:A ring) c (p:(V->num)->A).
        c IN ring_carrier r /\ ring_powerseries r p
        ==> ring_powerseries r (\m. ring_mul r c (p m))`,
  REWRITE_TAC[ring_powerseries] THEN SIMP_TAC[RING_MUL; RING_MUL_RZERO]);;

let SVD_POLY_MUL_CMUL = prove
 (`!(r:A ring) c (p:(V->num)->A) q.
        c IN ring_carrier r /\ ring_powerseries r p /\ ring_powerseries r q
        ==> poly_mul r (\m. ring_mul r c (p m)) q =
            \m. ring_mul r c (poly_mul r p q m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A`; `p:(V->num)->A`] POWSER_MUL_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM POLY_MUL_ASSOC; RING_POWERSERIES_CONST] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST; RING_POWERSERIES_MUL]);;

let SVD_POLY_MUL_SUM = prove
 (`!(r:A ring) (a:K->(V->num)->A) q t.
        FINITE t /\ (!k. k IN t ==> ring_powerseries r (a k)) /\
        ring_powerseries r q
        ==> poly_mul r (\m. ring_sum r t (\k. a k m)) q =
            \m. ring_sum r t (\k. poly_mul r (a k) q m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(:V)`; `a:K->(V->num)->A`; `t:K->bool`]
    POWSER_SUM) THEN
  ASM_SIMP_TAC[GSYM RING_POWERSERIES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`powser_ring r (:V):((V->num)->A) ring`;
                 `a:K->(V->num)->A`; `q:(V->num)->A`; `t:K->bool`]
    RING_SUM_RMUL) THEN
  ASM_SIMP_TAC[GSYM RING_POWERSERIES; POWSER_RING_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `(:V)`; `\k. poly_mul r ((a:K->(V->num)->A) k) q`;
                 `t:K->bool`] POWSER_SUM) THEN
  ASM_SIMP_TAC[GSYM RING_POWERSERIES; RING_POWERSERIES_MUL;
               POWSER_RING_CLAUSES]);;

let SVD_RING_LCOMM = RING_RULE
 `!(r:A ring) a c x.
        ring_mul r c (ring_mul r a x) = ring_mul r a (ring_mul r c x)`;;

let SVD_RING_LASSOC = RING_RULE
 `!(r:A ring) a c x.
        ring_mul r a (ring_mul r c x) = ring_mul r (ring_mul r c a) x`;;

let POWSER_PDERIV_COMPOSE = prove
 (`!(r:A ring) (v:V) (f:(1->num)->A) g.
        f IN ring_carrier(powser_ring r (:1)) /\
        g IN ring_carrier(powser_ring r (:V)) /\ g monomial_1 = ring_0 r
        ==> powser_pderiv r v (powser_compose r f g) =
            poly_mul r (powser_compose r (poly_deriv r f) g)
                       (powser_pderiv r v g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_deriv r (f:(1->num)->A) IN ring_carrier(powser_ring r (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POWSER_DERIV_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `g:(V->num)->A`; `(:V)`]
    POWSER_COMPOSE_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_deriv r (f:(1->num)->A)`; `g:(V->num)->A`;
                 `(:V)`] POWSER_COMPOSE_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POWERSERIES]) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  ASM_CASES_TAC `FINITE(monomial_vars(m:V->num))` THENL
   [ALL_TAC;
    SUBGOAL_THEN `!h:(V->num)->A. ring_powerseries r h ==> h m = ring_0 r`
    MP_TAC THENL [ASM_SIMP_TAC[ring_powerseries; INFINITE]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `powser_pderiv r v (powser_compose r f g):(V->num)->A`
                  th) THEN
      MP_TAC(SPEC `poly_mul r (powser_compose r (poly_deriv r f) g)
                     (powser_pderiv r v g):(V->num)->A` th)) THEN
    ASM_SIMP_TAC[RING_POWERSERIES_MUL; SVD_RING_POWERSERIES_PDERIV]] THEN
  SUBGOAL_THEN
   `(!n m. poly_pow r g n m IN ring_carrier r) /\
    (!n. coeff n (f:(1->num)->A) IN ring_carrier r) /\
    (!n. coeff n (poly_deriv r f) IN ring_carrier r) /\
    (!m. powser_pderiv r v g (m:V->num) IN ring_carrier r) /\
    (!n m. poly_mul r (poly_pow r g n) (powser_pderiv r v g) (m:V->num) IN
           ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SVD_POWERSERIES_IN; RING_POWERSERIES_POW; COEFF_IN_CARRIER;
                 SVD_RING_POWERSERIES_PDERIV; RING_POWERSERIES_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `d = monomial_deg(m:V->num)` THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (0..d)
     (\k. ring_mul r (coeff (k + 1) (f:(1->num)->A))
           (ring_mul r (ring_of_num r (k + 1))
             (poly_mul r (poly_pow r g k) (powser_pderiv r v g)
                       (m:V->num))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ISPECL [`r:A ring`; `v:V`;
      `powser_compose r (f:(1->num)->A) (g:(V->num)->A)`] SVD_PDERIV_ALT] THEN
    MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `g:(V->num)->A`;
                   `monomial_mul (monomial_var v) (m:V->num)`; `d + 1`]
      SVD_COMPOSE_RANGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MONOMIAL_VARS_MUL; MONOMIAL_VARS_VAR; FINITE_UNION;
                      FINITE_SING] THEN
      MP_TAC(ISPECL [`monomial_var (v:V)`; `m:V->num`] MONOMIAL_DEG_MUL) THEN
      ASM_REWRITE_TAC[MONOMIAL; MONOMIAL_VARS_VAR; FINITE_SING;
                      MONOMIAL_DEG_VAR] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG; RING_MUL; RING_OF_NUM] THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) SVD_RING_SUM_SHIFT
                                  (lhand w))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[POLY_POW; poly_1; poly_const; MONOMIAL_MUL_EQ_1;
                  MONOMIAL_VAR_1] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `v:V`; `g:(V->num)->A`; `k:num`; `m:V->num`]
      SVD_PDERIV_POW_COEFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SVD_RING_LCOMM THEN ASM_SIMP_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `poly_mul r (\m1. ring_sum r (0..d)
                      (\k. ring_mul r (coeff k (poly_deriv r f))
                                      (poly_pow r g k m1)))
               (powser_pderiv r (v:V) g) (m:V->num):A` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `\k (m1:V->num). ring_mul r (coeff k (poly_deriv r (f:(1->num)->A)))
                                  (poly_pow r (g:(V->num)->A) k m1)`;
      `powser_pderiv r v (g:(V->num)->A)`; `0..d`] SVD_POLY_MUL_SUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; SVD_RING_POWERSERIES_PDERIV;
                   SVD_RING_POWERSERIES_CMUL; RING_POWERSERIES_POW; ETA_AX];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SVD_POLY_MUL_CMUL; RING_POWERSERIES_POW;
                 SVD_RING_POWERSERIES_PDERIV; ETA_AX] THEN
    REWRITE_TAC[COEFF_POLY_DERIV] THEN
    MATCH_MP_TAC SVD_RING_LASSOC THEN ASM_SIMP_TAC[RING_OF_NUM];
    MATCH_MP_TAC SVD_POLY_MUL_LOCAL THEN X_GEN_TAC `m1:V->num` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SVD_COMPOSE_RANGE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[MONOMIAL_VARS_DIVISOR; FINITE_SUBSET];
      MP_TAC(ISPECL [`m1:V->num`; `m:V->num`] MONOMIAL_DEG_LE) THEN
      ASM_REWRITE_TAC[MONOMIAL]]]);;

(* ------------------------------------------------------------------------- *)
(* Setting a variable to zero.                                               *)
(* ------------------------------------------------------------------------- *)

let POWSER_ZERO_VAR_VAR = prove
 (`!(r:A ring) (v:V) u.
        powser_zero_var r v (poly_var r u) =
        if u = v then poly_0 r else poly_var r u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[powser_zero_var; poly_var; POLY_0] THEN
  REWRITE_TAC[FUN_EQ_THM; COND_RATOR] THEN X_GEN_TAC `m:V->num` THEN
  ASM_CASES_TAC `m = monomial_var (u:V)` THEN ASM_REWRITE_TAC[COND_ID] THEN
  REWRITE_TAC[monomial_var] THEN
  REPEAT COND_CASES_TAC THEN ASM_SMT_TAC[ARITH_RULE `~(1 = 0)`]);;

let POWSER_ZERO_VAR_CONST = prove
 (`!(r:A ring) (v:V) c.
        powser_zero_var r v (poly_const r c) = poly_const r c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[powser_zero_var; poly_const] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  ASM_CASES_TAC `m = monomial_1:V->num` THEN ASM_REWRITE_TAC[COND_ID] THEN
  REWRITE_TAC[monomial_1]);;

let POWSER_ZERO_VAR_HOMOMORPHISM = prove
 (`!(r:A ring) (v:V) s.
        ring_homomorphism(powser_ring r s,powser_ring r s)
                         (powser_zero_var r v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_HOMOMORPHISM] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; POWSER_RING; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:(V->num)->A` THEN
    REWRITE_TAC[ring_powerseries; poly_vars; powser_zero_var] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `x:V` THEN REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:V->num` MP_TAC) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
      EXISTS_TAC `m:V->num` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[poly_1; POWSER_ZERO_VAR_CONST];
    MAP_EVERY X_GEN_TAC [`p:(V->num)->A`; `q:(V->num)->A`] THEN
    REWRITE_TAC[ring_powerseries] THEN STRIP_TAC THEN
    REWRITE_TAC[powser_zero_var; poly_add] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_ADD_LZERO; RING_0];
    MAP_EVERY X_GEN_TAC [`p:(V->num)->A`; `q:(V->num)->A`] THEN
    REWRITE_TAC[ring_powerseries] THEN STRIP_TAC THEN
    REWRITE_TAC[powser_zero_var; poly_mul] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[monomial_mul; ADD_EQ_0]) THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN DISCH_THEN(K ALL_TAC) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[monomial_mul; ADD_EQ_0; DE_MORGAN_THM]) THEN
      REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0] THEN
      ASM_MESON_TAC[]]]);;

let POWSER_ZERO_VAR_COMPOSE = prove
 (`!(r:A ring) (v:V) (f:(1->num)->A) g.
        f IN ring_carrier(powser_ring r (:1)) /\
        g IN ring_carrier(powser_ring r (:V)) /\ g monomial_1 = ring_0 r
        ==> powser_zero_var r v (powser_compose r f g) =
            powser_compose r f (powser_zero_var r v g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `v:V`; `(:V)`] POWSER_ZERO_VAR_HOMOMORPHISM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  DISCH_THEN(MP_TAC o SPEC `g:(V->num)->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[powser_compose; GSYM th]) THEN
  REWRITE_TAC[powser_zero_var] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POWERSERIES]) THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; COEFF_IN_CARRIER; RING_SUM_0]);;

(* ------------------------------------------------------------------------- *)
(* In characteristic 0, a series with D_v p = 0 does not involve v.          *)
(* ------------------------------------------------------------------------- *)

let POWSER_PDERIV_EQ_0 = prove
 (`!(r:A ring) (v:V) p.
        integral_domain r /\ ring_char r = 0 /\
        p IN ring_carrier(powser_ring r (:V)) /\
        powser_pderiv r v p = poly_0 r
        ==> p = powser_zero_var r v p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM RING_POWERSERIES; ring_powerseries] THEN
  REWRITE_TAC[SVD_PDERIV_ALT; POLY_0; powser_zero_var] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `monomial_div m (monomial_var (v:V))`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `monomial_mul (monomial_var v) (monomial_div m (monomial_var v)) =
    (m:V->num) /\
    monomial_div m (monomial_var v) v + 1 = m v`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; monomial_mul; monomial_div; monomial_var] THEN
    CONJ_TAC THENL [GEN_TAC; ALL_TAC] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0;
                 DIVIDES_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let SVW_CONST_HOM = prove
 (`!(k:A ring) (s:V->bool).
        ring_homomorphism(powser_ring k s,k) (\p. p monomial_1)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `\p:(V->num)->A. poly_evaluate k p (\i. ring_0 k)` THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POWSER_EVALUATE_AT_0] THEN
  SIMP_TAC[POWSER_RING; IN_ELIM_THM; POWSER_EVALUATE_AT_0]);;

let SVW_POWSER1_CARRIER = prove
 (`!(k:A ring) (p:(1->num)->A).
        p IN ring_carrier(powser_ring k (:1)) <=>
        !i. coeff i p IN ring_carrier k`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; RING_POWERSERIES_COEFF]);;

let SVW_COEFF_IN_CARRIER = prove
 (`!(k:A ring) (p:(1->num)->A) i.
        p IN ring_carrier(powser_ring k (:1)) ==> coeff i p IN ring_carrier k`,
  SIMP_TAC[SVW_POWSER1_CARRIER]);;

let SVW_MONOMIAL_1_CLAUSES = prove
 (`(!(k:A ring) (s:V->bool) p q.
        p IN ring_carrier(powser_ring k s) /\
        q IN ring_carrier(powser_ring k s)
        ==> ring_add (powser_ring k s) p q monomial_1 =
            ring_add k (p monomial_1) (q monomial_1) /\
            ring_sub (powser_ring k s) p q monomial_1 =
            ring_sub k (p monomial_1) (q monomial_1) /\
            ring_mul (powser_ring k s) p q monomial_1 =
            ring_mul k (p monomial_1) (q monomial_1)) /\
   (!(k:A ring) (s:V->bool) p n.
        p IN ring_carrier(powser_ring k s)
        ==> ring_pow (powser_ring k s) p n monomial_1 =
            ring_pow k (p monomial_1) n) /\
   (!(k:A ring) (s:V->bool).
        ring_1 (powser_ring k s) monomial_1 = ring_1 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:V->bool`] SVW_CONST_HOM) THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJ (MATCH_MP RING_HOMOMORPHISM_ADD th)
           (CONJ (MATCH_MP RING_HOMOMORPHISM_SUB th)
             (CONJ (MATCH_MP RING_HOMOMORPHISM_MUL th)
               (CONJ (MATCH_MP RING_HOMOMORPHISM_POW th)
                     (MATCH_MP RING_HOMOMORPHISM_1 th)))))) THEN
  ASM_SIMP_TAC[]);;

let SVW_COEFF_MUL_ORDER = prove
 (`!(k:A ring) (p:(1->num)->A) q m n.
        p IN ring_carrier(powser_ring k (:1)) /\
        q IN ring_carrier(powser_ring k (:1)) /\
        (!i. i < m ==> coeff i p = ring_0 k) /\
        (!i. i < n ==> coeff i q = ring_0 k)
        ==> !i. i < m + n
                ==> coeff i (ring_mul (powser_ring k (:1)) p q) = ring_0 k`,
  REWRITE_TAC[SVW_POWSER1_CARRIER] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_CASES_TAC `j:num < m` THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  SUBGOAL_THEN `i - j < n:num` (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO])
  THEN ASM_ARITH_TAC);;

let SVW_GRADED_SUBRING = prove
 (`!(k:A ring) (S:num->A->bool).
        (!i. S i SUBSET ring_carrier k) /\ (!i. ring_0 k IN S i) /\
        ring_1 k IN S 0 /\
        (!i x. x IN S i ==> ring_neg k x IN S i) /\
        (!i x y. x IN S i /\ y IN S i ==> ring_add k x y IN S i) /\
        (!i j x y. x IN S i /\ y IN S j ==> ring_mul k x y IN S (i + j))
        ==> {p | !i. coeff i p IN S i} subring_of powser_ring k (:1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM; SVW_POWSER1_CARRIER] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_0; COEFF_POLY_1;
              COEFF_POLY_NEG; COEFF_POLY_ADD; COEFF_POLY_MUL] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(REWRITE_RULE[]
     (ISPECL [`k:A ring`; `\x:A. x IN S(i:num)`] RING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = j + (i - j):num` (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
    THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]);;

let SVW_EVEN_SUBRING = prove
 (`!k:A ring.
        {p | p IN ring_carrier(powser_ring k (:1)) /\
             !i. ODD i ==> coeff i p = ring_0 k}
        subring_of powser_ring k (:1)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
     `\i:num. if ODD i then {ring_0 k} else ring_carrier(k:A ring)`]
     SVW_GRADED_SUBRING) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[ODD] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[SING_SUBSET; SUBSET_REFL; RING_0];
      GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[IN_SING; RING_0];
      REWRITE_TAC[RING_1];
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN
      SIMP_TAC[IN_SING; RING_NEG_0; RING_NEG];
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN
      SIMP_TAC[IN_SING; RING_ADD_LZERO; RING_0; RING_ADD];
      REPEAT GEN_TAC THEN REWRITE_TAC[ODD_ADD] THEN
      MAP_EVERY ASM_CASES_TAC [`ODD i`; `ODD j`] THEN
      ASM_REWRITE_TAC[IN_SING] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL; RING_0]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; SVW_POWSER1_CARRIER] THEN
    X_GEN_TAC `p:(1->num)->A` THEN REWRITE_TAC[GSYM FORALL_AND_THM] THEN
    AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[RING_0]]);;

let SVW_EVEN_BASIC = prove
 (`!(k:A ring) x.
        x IN ring_carrier k
        ==> poly_const k x IN
            {p | p IN ring_carrier(powser_ring k (:1)) /\
                 !i. ODD i ==> coeff i p = ring_0 k} /\
            ring_pow (powser_ring k (:1)) (poly_var k one) 2 IN
            {p | p IN ring_carrier(powser_ring k (:1)) /\
                 !i. ODD i ==> coeff i p = ring_0 k}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[POWSER_CONST; RING_POW; POWSER_VAR_UNIV] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_CONST; COEFF_POLY_VARPOW] THEN
  CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ARITH]);;

let SVW_INTEGRAL_SUBRING = prove
 (`!(k:A ring) S.
        S subring_of k
        ==> {p | !i. coeff i p IN S} subring_of powser_ring k (:1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\i:num. (S:A->bool)`] SVW_GRADED_SUBRING) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG; IN_SUBRING_ADD;
               IN_SUBRING_MUL] THEN
  ASM_MESON_TAC[subring_of]);;

let SVW_UNIT_CANCEL = prove
 (`!(R:B ring) x e.
        x IN ring_carrier R /\ e IN ring_carrier R /\
        ring_unit R (ring_sub R (ring_1 R) e) /\ ring_mul R x e = x
        ==> x = ring_0 R`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`R:B ring`; `ring_sub R (ring_1 R) e:B`] THEN
  ASM_SIMP_TAC[RING_UNIT_IMP_REGULAR; RING_0] THEN
  UNDISCH_TAC `ring_mul R x e:B = x` THEN RING_TAC);;

let SVF_COMPOSE_VAR = prove
 (`!(k:A ring) (f:(1->num)->A) (v:V).
        ring_powerseries k f
        ==> powser_compose k f (poly_var k v) =
            \m. if !i. ~(i = v) ==> m i = 0 then coeff (m v) f
                else ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_compose; FUN_EQ_THM] THEN
  X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[POWSER_RING_CLAUSES;
              REWRITE_RULE[POLY_RING_CLAUSES] POLY_RING_VAR_POW] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `!n. (m:V->num) = (\j. if j = v then n else 0) <=> n = m v`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN EQ_TAC THENL
       [DISCH_THEN(MP_TAC o SPEC `v:V`) THEN REWRITE_TAC[] THEN
        DISCH_THEN(ACCEPT_TAC o SYM);
        DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `x:V` THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `monomial_deg (m:V->num) = m v` SUBST1_TAC THENL
     [REWRITE_TAC[MONOMIAL_DEG] THEN
      TRANS_TAC EQ_TRANS
       `nsum (:V) (\j. if j = v then (m:V->num) v else 0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
        BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[NSUM_DELTA; IN_UNIV]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (0..(m:V->num) v)
        (\n. if n = m v then coeff (m v) (f:(1->num)->A) else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; COEFF_IN_CARRIER];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; LE_REFL;
                   COEFF_IN_CARRIER]];
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `~((m:V->num) = (\j. if j = v then n else 0))`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO; COEFF_IN_CARRIER]) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Subrings of power series and inverses.                                    *)
(* ------------------------------------------------------------------------- *)

let SVF_POWSER_SUBRING = prove
 (`!(r:A ring) (s:V->bool) t.
        s SUBSET t
        ==> ring_carrier(powser_ring r s) subring_of powser_ring r t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[subring_of] THEN
  MP_TAC(ISPEC `powser_ring (r:A ring) (s:V->bool)` RING_0) THEN
  MP_TAC(ISPEC `powser_ring (r:A ring) (s:V->bool)` RING_1) THEN
  MP_TAC(ISPEC `powser_ring (r:A ring) (s:V->bool)` RING_NEG) THEN
  MP_TAC(ISPEC `powser_ring (r:A ring) (s:V->bool)` RING_ADD) THEN
  MP_TAC(ISPEC `powser_ring (r:A ring) (s:V->bool)` RING_MUL) THEN
  REWRITE_TAC[POWSER_RING_CLAUSES] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  ASM SET_TAC[]);;

let SVF_INV_CARRIER = prove
 (`!(r:A ring) (s:V->bool) t p.
        s SUBSET t /\ p IN ring_carrier(powser_ring r s) /\
        ring_unit r (p monomial_1)
        ==> ring_unit (powser_ring r t) p /\
            ring_inv (powser_ring r t) p IN ring_carrier(powser_ring r s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (powser_ring r s) (p:(V->num)->A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_UNIT_POWSER_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:(V->num)->A) IN ring_carrier(powser_ring r t)`
  ASSUME_TAC THENL [ASM_MESON_TAC[POWSER_RING_MONO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
  SUBGOAL_THEN
   `ring_inv (powser_ring r t) (p:(V->num)->A) =
    ring_inv (powser_ring r s) p`
  SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_INV]] THEN
  MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[POWSER_RING_MONO; RING_INV]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
  REWRITE_TAC[POWSER_RING_CLAUSES]);;

let SVF_INV_SUBRING = prove
 (`!(r:A ring) S (p:(V->num)->A).
        S subring_of r /\ p IN ring_carrier(powser_ring r (:V)) /\
        (!m. p m IN S) /\ p monomial_1 = ring_1 r
        ==> !m. ring_inv (powser_ring r (:V)) p m IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:(V->num)->A) IN
    ring_carrier(powser_ring (subring_generated r S) (:V))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_CARRIER_POWSER_SUBRING_GENERATED; IN_INTER] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (powser_ring (subring_generated r S) (:V)) (p:(V->num)->A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
    MP_TAC(ISPEC `subring_generated (r:A ring) S` RING_UNIT_1) THEN
    REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) S`; `r:A ring`;
                 `\x:A. x`; `(:V)`] RING_HOMOMORPHISM_POWSER_RINGS) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
  DISCH_THEN(MP_TAC o SPEC `p:(V->num)->A`) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`powser_ring (subring_generated (r:A ring) S) (:V)`;
                 `p:(V->num)->A`] RING_INV) THEN
  ASM_SIMP_TAC[RING_CARRIER_POWSER_SUBRING_GENERATED; IN_INTER] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let SVF_SUBRING_TAC =
  REPEAT(FIRST
   [CONJ_TAC;
    MATCH_MP_TAC IN_SUBRING_ADD; MATCH_MP_TAC IN_SUBRING_SUB;
    MATCH_MP_TAC IN_SUBRING_MUL; MATCH_MP_TAC IN_SUBRING_NEG;
    MATCH_MP_TAC IN_SUBRING_POW; MATCH_MP_TAC IN_SUBRING_1;
    MATCH_MP_TAC IN_SUBRING_0]) THEN
  ASM_REWRITE_TAC[];;

let SVF_LOW_MUL = prove
 (`!(r:A ring) n (p:(V->num)->A) q.
        p IN ring_carrier(powser_ring r (:V)) /\
        q IN ring_carrier(powser_ring r (:V)) /\
        (!m. monomial_deg m <= n ==> p m = ring_0 r)
        ==> !m. monomial_deg m <= n
                ==> ring_mul (powser_ring r (:V)) p q m = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`; `p:(V->num)->A`; `q:(V->num)->A`]
    POWSER_TRUNC_MUL) THEN
  ASM_REWRITE_TAC[RING_POWERSERIES] THEN
  SUBGOAL_THEN `powser_trunc r n (p:(V->num)->A) = poly_0 r` SUBST1_TAC THENL
   [REWRITE_TAC[powser_trunc; POLY_0; FUN_EQ_THM] THEN
    X_GEN_TAC `m':V->num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries r (powser_trunc r n (q:(V->num)->A))`
   (fun th -> SIMP_TAC[th; POWSER_MUL_0])
  THENL [ASM_SIMP_TAC[SVC_TRUNC_POWERSERIES; RING_POWERSERIES]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `m:V->num`) THEN
  ASM_REWRITE_TAC[powser_trunc; POLY_0; POWSER_RING_CLAUSES]);;

let SVF_TRUNC_VAR = prove
 (`!(r:A ring) n (v:V).
        1 <= n ==> powser_trunc r n (poly_var r v) = poly_var r v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_trunc; poly_var] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  ASM_CASES_TAC `m = monomial_var (v:V)` THEN
  ASM_REWRITE_TAC[MONOMIAL_DEG_VAR; COND_ID]);;

(* ------------------------------------------------------------------------- *)
(* Inverses of power series with constant term 1.                           *)
(* ------------------------------------------------------------------------- *)

let SVL_POWSER_INV_COEFF = prove
 (`!(k:A ring) p.
        p IN ring_carrier(powser_ring k (:1)) /\ coeff 0 p = ring_1 k
        ==> ring_unit (powser_ring k (:1)) p /\
            ring_inv (powser_ring k (:1)) p
              IN ring_carrier(powser_ring k (:1)) /\
            poly_mul k p (ring_inv (powser_ring k (:1)) p) = poly_1 k /\
            coeff 0 (ring_inv (powser_ring k (:1)) p) = ring_1 k /\
            (!j. 1 <= j
                 ==> coeff j (ring_inv (powser_ring k (:1)) p) =
                     ring_neg k
                      (ring_sum k (1..j)
                        (\i. ring_mul k (coeff i p)
                              (coeff (j - i)
                                (ring_inv (powser_ring k (:1)) p)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (powser_ring k (:1)) (p:(1->num)->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[COEFF_0] o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`; `p:(1->num)->A`]
    RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`; `p:(1->num)->A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv (powser_ring k (:1)) (p:(1->num)->A)`,
           `u:(1->num)->A`) THEN
  GEN_TAC THEN REWRITE_TAC[CONJUNCT2 POWSER_RING] THEN
  DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j. ring_add k (coeff j (u:(1->num)->A))
          (ring_sum k (1..j) (\i. ring_mul k (coeff i p) (coeff (j - i) u))) =
        if j = 0 then ring_1 k else ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `coeff j:((1->num)->A)->A`) THEN
    REWRITE_TAC[COEFF_POLY_MUL; COEFF_POLY_1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MATCH_MP RING_SUM_CLAUSES_LEFT (SPEC `j:num` LE_0)] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POWERSERIES]) THEN
    ASM_SIMP_TAC[COEFF_IN_CARRIER; RING_MUL; RING_MUL_LID; ADD_CLAUSES;
                 SUB_0];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POWERSERIES]) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[NUMSEG_CLAUSES; ARITH_RULE `~(1 = 0)`; RING_SUM_CLAUSES] THEN
    ASM_SIMP_TAC[COEFF_IN_CARRIER; RING_ADD_RZERO];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= j ==> ~(j = 0)`] THEN
    MATCH_MP_TAC(RING_RULE
     `(x:A) IN ring_carrier r /\ s IN ring_carrier r
      ==> ring_add r x s = ring_0 r ==> x = ring_neg r s`) THEN
    ASM_SIMP_TAC[COEFF_IN_CARRIER; RING_SUM]]);;

let SVL_POWSER_INV_EVEN = prove
 (`!(k:A ring) p.
        p IN ring_carrier(powser_ring k (:1)) /\ coeff 0 p = ring_1 k /\
        (!j. ODD j ==> coeff j p = ring_0 k)
        ==> !j. ODD j
                ==> coeff j (ring_inv (powser_ring k (:1)) p) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] SVL_POWSER_INV_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv (powser_ring k (:1)) (p:(1->num)->A)`,
           `u:(1->num)->A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POWERSERIES]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= j` ASSUME_TAC THENL
   [ASM_CASES_TAC `j = 0` THENL
     [UNDISCH_TAC `ODD j` THEN ASM_REWRITE_TAC[ODD]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC(MESON[RING_NEG_0]
   `(x:A) = ring_0 r ==> ring_neg r x = ring_0 r`) THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ODD i` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; COEFF_IN_CARRIER] THEN
  SUBGOAL_THEN `coeff (j - i) (u:(1->num)->A) = ring_0 k` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(i:num = j)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~ODD i` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `i:num < j` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`i:num <= j`; `~(i:num = j)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `j - i:num`) THEN
    ASM_REWRITE_TAC[ODD_SUB] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`1 <= i`; `i:num < j`] THEN ARITH_TAC;
    ASM_SIMP_TAC[RING_MUL_RZERO; COEFF_IN_CARRIER]]);;

let SVL_POWSER_INV_SUBRING = prove
 (`!(k:A ring) p S.
        S subring_of k /\
        p IN ring_carrier(powser_ring k (:1)) /\ coeff 0 p = ring_1 k /\
        (!j. coeff j p IN S)
        ==> !j. coeff j (ring_inv (powser_ring k (:1)) p) IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] SVL_POWSER_INV_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv (powser_ring k (:1)) (p:(1->num)->A)`,
           `u:(1->num)->A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j = 0` THEN ASM_SIMP_TAC[IN_SUBRING_1] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(j = 0) ==> 1 <= j`] THEN
  MATCH_MP_TAC IN_SUBRING_NEG THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let SVL_PDERIV_DERIVATION = prove
 (`!(k:A ring) (v:V).
        (!x y. x IN ring_carrier(powser_ring k (:V)) /\
               y IN ring_carrier(powser_ring k (:V))
               ==> powser_pderiv k v (ring_add (powser_ring k (:V)) x y) =
                   ring_add (powser_ring k (:V))
                    (powser_pderiv k v x) (powser_pderiv k v y)) /\
        (!x y. x IN ring_carrier(powser_ring k (:V)) /\
               y IN ring_carrier(powser_ring k (:V))
               ==> powser_pderiv k v (ring_mul (powser_ring k (:V)) x y) =
                   ring_add (powser_ring k (:V))
                    (ring_mul (powser_ring k (:V)) (powser_pderiv k v x) y)
                    (ring_mul (powser_ring k (:V)) x (powser_pderiv k v y))) /\
        (!x. x IN ring_carrier(powser_ring k (:V))
             ==> powser_pderiv k v x IN ring_carrier(powser_ring k (:V)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT2 POWSER_RING] THEN
  SIMP_TAC[POWSER_PDERIV_IN_CARRIER] THEN
  REWRITE_TAC[GSYM RING_POWERSERIES] THEN
  SIMP_TAC[POWSER_PDERIV_ADD; POWSER_PDERIV_MUL]);;

let SVL_PDERIV_NEG = prove
 (`!(k:A ring) (v:V) p.
        p IN ring_carrier(powser_ring k (:V))
        ==> powser_pderiv k v (ring_neg (powser_ring k (:V)) p) =
            ring_neg (powser_ring k (:V)) (powser_pderiv k v p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONJUNCT2 POWSER_RING] THEN
  REWRITE_TAC[powser_pderiv; poly_neg; FUN_EQ_THM] THEN
  X_GEN_TAC `m:V->num` THEN MATCH_MP_TAC RING_MUL_RNEG THEN
  REWRITE_TAC[RING_OF_NUM] THEN
  ASM_MESON_TAC[POWSER_MONOMIAL_IN_CARRIER]);;

let SVL_POLY_CONST_NUM_MUL = prove
 (`!(k:A ring) (s:V->bool) n x.
        x IN ring_carrier k
        ==> poly_const k (ring_mul k (ring_of_num k n) x) =
            ring_mul (powser_ring k s) (ring_of_num (powser_ring k s) n)
                     (poly_const k x)`,
  SIMP_TAC[RING_OF_NUM_POWSER_RING; CONJUNCT2 POWSER_RING;
           POLY_CONST_MUL; RING_OF_NUM]);;

let SVL_POWSER_NONZERO = prove
 (`!(k:A ring) (s:V->bool) p m.
        ~(p m = ring_0 k) ==> ~(p = ring_0 (powser_ring k s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[POWSER_RING; POLY_0] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[]);;

let SVL_COMPOSE_IN = prove
 (`!(r:A ring) (f:(1->num)->A) (g:(V->num)->A) s.
        f IN ring_carrier(powser_ring r (:1)) /\
        g IN ring_carrier(powser_ring r s) /\ g monomial_1 = ring_0 r
        ==> powser_compose r f g IN ring_carrier(powser_ring r s)`,
  SIMP_TAC[POWSER_COMPOSE_IN_CARRIER]);;

let SVL_PDERIV_VARS = prove
 (`!(k:A ring).
        powser_pderiv k 0 (poly_var k 0) = ring_1 (powser_ring k (:num)) /\
        powser_pderiv k 0 (poly_var k 1) = ring_0 (powser_ring k (:num))`,
  REWRITE_TAC[POWSER_PDERIV_VAR; POWSER_RING; ARITH_EQ]);;

let SVL_COMPOSE_ZERO = prove
 (`!(r:A ring) (f:(1->num)->A).
        f IN ring_carrier(powser_ring r (:1)) /\ coeff 0 f = ring_0 r
        ==> powser_compose r f (poly_0 r:(V->num)->A) = poly_0 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_compose; FUN_EQ_THM] THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[POWSER_CLAUSES; RING_POW_ZERO] THEN
  REWRITE_TAC[POWSER_RING; POLY_0] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC RING_MUL_LZERO THEN REWRITE_TAC[poly_1; poly_const] THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    MATCH_MP_TAC RING_MUL_RZERO THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POWERSERIES]) THEN
    ASM_SIMP_TAC[COEFF_IN_CARRIER]]);;

let SVL_PDERIV_SUB = prove
 (`!(k:A ring) (v:V) x y.
        x IN ring_carrier(powser_ring k (:V)) /\
        y IN ring_carrier(powser_ring k (:V))
        ==> powser_pderiv k v (ring_sub (powser_ring k (:V)) x y) =
            ring_sub (powser_ring k (:V)) (powser_pderiv k v x)
                                          (powser_pderiv k v y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:V`] SVL_PDERIV_DERIVATION) THEN
  ASM_SIMP_TAC[RING_NEG; SVL_PDERIV_NEG]);;

let SVV_POLY_MONOMIAL = prove
 (`!(k:A ring) (p:(V->num)->A) s m.
        p IN ring_carrier(poly_ring k s) /\ ~(p m = ring_0 k)
        ==> FINITE(monomial_vars m) /\ monomial_vars m SUBSET s`,
  REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; GSYM monomial] THEN
  MESON_TAC[]);;

let SVB_SUBRING_CONST = prove
 (`!(r:A ring) h c.
        h subring_of r /\ c IN h ==> !m:V->num. poly_const r c m IN h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_const] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0]);;

let SVB_SUBRING_1 = prove
 (`!(r:A ring) h. h subring_of r ==> !m:V->num. poly_1 r m IN h`,
  SIMP_TAC[poly_1; SVB_SUBRING_CONST; IN_SUBRING_1]);;

let SVB_SUBRING_VAR = prove
 (`!(r:A ring) h (v:V). h subring_of r ==> !m. poly_var r v m IN h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_var] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1]);;

let SVB_SUBRING_NEG = prove
 (`!(r:A ring) h (p:(V->num)->A).
        h subring_of r /\ (!m. p m IN h) ==> !m. poly_neg r p m IN h`,
  SIMP_TAC[poly_neg; IN_SUBRING_NEG]);;

let SVB_SUBRING_ADD = prove
 (`!(r:A ring) h (p:(V->num)->A) q.
        h subring_of r /\ (!m. p m IN h) /\ (!m. q m IN h)
        ==> !m. poly_add r p q m IN h`,
  SIMP_TAC[poly_add; IN_SUBRING_ADD]);;

let SVB_SUBRING_SUB = prove
 (`!(r:A ring) h (p:(V->num)->A) q.
        h subring_of r /\ (!m. p m IN h) /\ (!m. q m IN h)
        ==> !m. poly_sub r p q m IN h`,
  SIMP_TAC[poly_sub; IN_SUBRING_SUB]);;

let SVB_SUBRING_MUL = prove
 (`!(r:A ring) h (p:(V->num)->A) q.
        h subring_of r /\ (!m. p m IN h) /\ (!m. q m IN h)
        ==> !m. poly_mul r p q m IN h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_mul] THEN
  MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]);;

let SVB_SUBRING_POW = prove
 (`!(r:A ring) h (p:(V->num)->A) n.
        h subring_of r /\ (!m. p m IN h) ==> !m. poly_pow r p n m IN h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[POLY_POW] THEN
  ASM_SIMP_TAC[SVB_SUBRING_1; SVB_SUBRING_MUL]);;

let SVB_SUBRING_TRUNC = prove
 (`!(r:A ring) h n (p:(V->num)->A).
        h subring_of r /\ (!m. p m IN h)
        ==> !m. powser_trunc r n p m IN h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_trunc] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0]);;

let SVB_SUBRING_COMPOSE = prove
 (`!(r:A ring) h (f:(1->num)->A) (g:(V->num)->A).
        h subring_of r /\ (!m. f m IN h) /\ (!m. g m IN h)
        ==> !m. powser_compose r f g m IN h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_compose; GSYM poly_pow] THEN
  MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
  ASM_SIMP_TAC[COEFF; SVB_SUBRING_POW]);;

(* SVB_INT_TAC proves goals !m. E m IN h for polynomial expressions E,       *)
(* given h subring_of r and facts about the atoms among the assumptions.     *)

let SVB_INT_TAC : tactic =
  REPEAT(FIRST
   [FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_MP_TAC SVB_SUBRING_ADD THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC SVB_SUBRING_SUB THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC SVB_SUBRING_MUL THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC SVB_SUBRING_NEG THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC SVB_SUBRING_POW THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC SVB_SUBRING_TRUNC THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC SVB_SUBRING_COMPOSE THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC SVB_SUBRING_CONST THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC SVB_SUBRING_VAR;
    MATCH_MP_TAC SVB_SUBRING_1]);;

let SVB_TRUNC_0 = prove
 (`!(r:A ring) n. powser_trunc r n (poly_0 r:(V->num)->A) = poly_0 r`,
  REWRITE_TAC[powser_trunc; poly_0; poly_const; FUN_EQ_THM; COND_ID]);;

let SVB_TRUNC_NEG = prove
 (`!(r:A ring) n (p:(V->num)->A).
        powser_trunc r n (poly_neg r p) = poly_neg r (powser_trunc r n p)`,
  REWRITE_TAC[powser_trunc; poly_neg; FUN_EQ_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_NEG_0]);;

let SVB_CONG_ADD = prove
 (`!(r:A ring) n (p:(V->num)->A) q p' q'.
        powser_trunc r n p = powser_trunc r n p' /\
        powser_trunc r n q = powser_trunc r n q'
        ==> powser_trunc r n (poly_add r p q) =
            powser_trunc r n (poly_add r p' q')`,
  SIMP_TAC[POWSER_TRUNC_ADD]);;

let SVB_CONG_NEG = prove
 (`!(r:A ring) n (p:(V->num)->A) p'.
        powser_trunc r n p = powser_trunc r n p'
        ==> powser_trunc r n (poly_neg r p) =
            powser_trunc r n (poly_neg r p')`,
  SIMP_TAC[SVB_TRUNC_NEG]);;

let SVB_CONG_SUB = prove
 (`!(r:A ring) n (p:(V->num)->A) q p' q'.
        powser_trunc r n p = powser_trunc r n p' /\
        powser_trunc r n q = powser_trunc r n q'
        ==> powser_trunc r n (poly_sub r p q) =
            powser_trunc r n (poly_sub r p' q')`,
  SIMP_TAC[POLY_SUB; POWSER_TRUNC_ADD; SVB_TRUNC_NEG]);;

let SVB_CONG_POW = prove
 (`!(r:A ring) n (p:(V->num)->A) p' e.
        ring_powerseries r p /\ ring_powerseries r p' /\
        powser_trunc r n p = powser_trunc r n p'
        ==> powser_trunc r n (poly_pow r p e) =
            powser_trunc r n (poly_pow r p' e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`e:num`,`e:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[POLY_POW] THEN
  MATCH_MP_TAC SVC_TRUNC_MUL_CONG THEN ASM_SIMP_TAC[RING_POWERSERIES_POW]);;

(* SVB_PSER_TAC proves ring_powerseries goals for polynomial expressions,    *)
(* SVB_CONG_TAC proves powser_trunc r n E = powser_trunc r n E' for E, E'    *)
(* of the same shape, from congruences of the atoms among the assumptions.   *)

let SVB_PSER_TAC : tactic =
  REPEAT(FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_ACCEPT_TAC RING_POWERSERIES_VAR;
    MATCH_ACCEPT_TAC RING_POWERSERIES_1;
    MATCH_ACCEPT_TAC RING_POWERSERIES_0;
    MATCH_MP_TAC RING_POWERSERIES_ADD THEN CONJ_TAC;
    MATCH_MP_TAC RING_POWERSERIES_SUB THEN CONJ_TAC;
    MATCH_MP_TAC RING_POWERSERIES_MUL THEN CONJ_TAC;
    MATCH_MP_TAC RING_POWERSERIES_NEG;
    MATCH_MP_TAC RING_POWERSERIES_POW;
    GEN_REWRITE_TAC I [RING_POWERSERIES_CONST] THEN RING_CARRIER_TAC]);;

let rec SVB_CONG_TAC : tactic =
  fun g ->
   (REFL_TAC ORELSE
    FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
    FIRST (map (fun th -> MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
                          (fun g' -> if is_eq(snd g') then SVB_CONG_TAC g'
                                     else SVB_PSER_TAC g'))
               [SVB_CONG_ADD; SVB_CONG_SUB; SVB_CONG_NEG; SVC_TRUNC_MUL_CONG;
                SVB_CONG_POW])) g;;

let SVB_POWSER_UNIV = prove
 (`!(r:A ring) s (p:(V->num)->A).
        p IN ring_carrier(powser_ring r s)
        ==> p IN ring_carrier(powser_ring r (:V))`,
  SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let SVB_POLY_UNIV = prove
 (`!(r:A ring) s (p:(V->num)->A).
        p IN ring_carrier(poly_ring r s)
        ==> p IN ring_carrier(poly_ring r (:V))`,
  SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let SVA_POWSER_POW_SUBRING = prove
 (`!(r:A ring) S s (g:(V->num)->A) n.
        S subring_of r /\ (!m. g m IN S)
        ==> !m. ring_pow (powser_ring r s) g n m IN S`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow; POWSER_RING] THENL
   [REWRITE_TAC[poly_1; poly_const] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1];
    MATCH_MP_TAC SVB_SUBRING_MUL THEN ASM_REWRITE_TAC[]]);;

let SVA_TRUNC_APPLY = prove
 (`!(r:A ring) n (p:(V->num)->A) m.
        monomial_deg m <= n ==> powser_trunc r n p m = p m`,
  SIMP_TAC[powser_trunc]);;

let SVA_POLY_RING_ADD_SUB = prove
 (`!(r:A ring) (s:V->bool) p q.
        p IN ring_carrier(poly_ring r s) /\ q IN ring_carrier(poly_ring r s)
        ==> poly_add r p q IN ring_carrier(poly_ring r s) /\
            poly_sub r p q IN ring_carrier(poly_ring r s)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`; `p:(V->num)->A`;
                   `q:(V->num)->A`] RING_ADD);
    MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`; `p:(V->num)->A`;
                   `q:(V->num)->A`] RING_SUB)] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_sub; POLY_RING; POLY_SUB]);;

let SVA_POLY_RING_POLYNOMIAL = prove
 (`!(r:A ring) (s:V->bool) p.
        p IN ring_carrier(poly_ring r s) ==> ring_polynomial r p`,
  SIMP_TAC[POLY_RING; IN_ELIM_THM]);;

let SVA_MONOMIAL_VAR_ONE = prove
 (`!m:1->num. m = monomial_var one <=> m one = 1`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM; monomial_var]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_powseries_iface;;
type_invention_error := ellport_powseries_tie;;
