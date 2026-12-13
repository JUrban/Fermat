(* ========================================================================= *)
(* Divisibility, degrees and leading coefficients of the division            *)
(* polynomials of a Weierstrass curve, and the roots of prePsi.              *)
(*                                                                           *)
(* The normalised EDS ec_preeds and prePsi are divisibility sequences over   *)
(* any ring (EC_PREEDS_DIVIDES, EC_PREPSI_DIVIDES). Degree bounds and top    *)
(* coefficients of prePsi_n, PsiSq_n and Phi_n over any ring (EC_PREPSI_DEG, *)
(* EC_PSISQ_DEG, EC_BIGPHI_DEG) and the exact degree of Phi_n - c PsiSq_n    *)
(* over a nontrivial ring (EC_BIGPHI_SUB_PSISQ_DEG).                         *)
(*                                                                           *)
(* Roots of prePsi_n over a field: x is a root iff some point (x,y) has      *)
(* order dividing n but not 2 (EC_PREPSI_ROOT_IFF), and over an              *)
(* algebraically closed field such a point exists (EC_PREPSI_ROOT_POINT);    *)
(* prePsi_n is separable (EC_PREPSI_SEPARABLE_ODD, EC_PREPSI_SEPARABLE_EVEN); *)
(* over an integrally closed domain such points are integral                 *)
(* (EC_PREPSI_ROOT_INTEGRAL).                                                *)
(*                                                                           *)
(* An explicit Bezout identity for Psi3 and its derivative over any ring     *)
(* (EC_PSI3_DERIV_BEZOUT), and finite n-torsion over a field in which n is   *)
(* nonzero (EC_TORSION_FINITE_OF_NUM_NONZERO).                               *)
(*                                                                           *)
(* After EC_PREPSI_ROOT_INTEGRAL: the coordinates of an n-torsion point of   *)
(* the base change of an elliptic curve over a field k to a field over k, n  *)
(* nonzero in k, are integral over k (EC_TORSION_COORDS_INTEGRAL).           *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 48 theorems of this file are kept.  *)

needs "FLT/ecdivtors.ml";;

(* ------------------------------------------------------------------------- *)
(* Degrees and leading coefficients of prePsi, PsiSq and Phi.                *)
(* ------------------------------------------------------------------------- *)

(* Degree / leading-index arithmetic of division polynomials at 2j+1, 2j+2. *)

let EC_DIVPOLY_DEG_ODD = prove
 (`!j. ((2 * j + 1) EXP 2 - (if EVEN (2 * j + 1) then 4 else 1)) DIV 2 =
       2 * j * j + 2 * j`,
  GEN_TAC THEN REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN; EXP_2] THEN
  SUBGOAL_THEN `(2 * j + 1) * (2 * j + 1) - 1 = 2 * (2 * j * j + 2 * j)`
   SUBST1_TAC THENL [ARITH_TAC; SIMP_TAC[DIV_MULT; ARITH_EQ]]);;

let EC_DIVPOLY_DEG_EVEN = prove
 (`!j. ((2 * j + 2) EXP 2 - (if EVEN (2 * j + 2) then 4 else 1)) DIV 2 =
       2 * j * j + 4 * j`,
  GEN_TAC THEN REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN; EXP_2] THEN
  SUBGOAL_THEN `(2 * j + 2) * (2 * j + 2) - 4 = 2 * (2 * j * j + 4 * j)`
   SUBST1_TAC THENL [ARITH_TAC; SIMP_TAC[DIV_MULT; ARITH_EQ]]);;

let EC_DIVPOLY_LEAD_ODD = prove
 (`!j. (if EVEN (2 * j + 1) then (2 * j + 1) DIV 2 else 2 * j + 1) =
       2 * j + 1`,
  REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN]);;

let EC_DIVPOLY_LEAD_EVEN = prove
 (`!j. (if EVEN (2 * j + 2) then (2 * j + 2) DIV 2 else 2 * j + 2) = j + 1`,
  GEN_TAC THEN REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
  REWRITE_TAC[ARITH_RULE `2 * j + 2 = 2 * (j + 1)`] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ]);;

let RING_SUB_OF_NUM = prove
 (`!(r:A ring) (a:num) (b:num) (c:num).
     a = b + c
     ==> ring_sub r (ring_of_num r a) (ring_of_num r b) = ring_of_num r c`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_OF_NUM_ADD] THEN
  SIMP_TAC[RING_OF_NUM;
           RING_RULE `ring_sub (r:A ring) (ring_add r x y) x = y`]);;

let POLY_LEAD_IMP = prove
 (`!(r:A ring) (m:num) (p:(1->num)->A) (a:A).
     poly_lead r m p a ==> poly_deg r p <= m /\ coeff m p = a`,
  SIMP_TAC[poly_lead]);;

(* poly_lead automation. *)

let POLY_LEAD_SUM_RULE atoms n =
  let degree th = rand(rator(rator(concl th))) in
  let lift th =
    let m = degree th in
    try CONV_RULE(RATOR_CONV(RATOR_CONV(RAND_CONV
          (K(ARITH_RULE(mk_eq(m,n))))))) th
    with Failure _ ->
      MATCH_MP POLY_LEAD_LT (CONJ th (ARITH_RULE(mk_binary "<" (m,n)))) in
  let rec sumrule tm =
    match tm with
      Comb(Comb(Comb(Const("ring_add",_),_),x),y) ->
        MATCH_MP POLY_LEAD_ADD (CONJ (sumrule x) (sumrule y))
    | _ -> lift (POLY_LEAD_RULE atoms tm) in
  sumrule;;

let POLY_LEAD_FIX_RULE n th =
  let m = rand(rator(rator(concl th))) and a = rand(concl th) in
  let eqa = (REWRITE_CONV[GSYM RING_OF_NUM_0; GSYM RING_OF_NUM_1;
                          GSYM RING_OF_NUM_EXP; GSYM RING_OF_NUM_MUL;
                          GSYM RING_OF_NUM_ADD] THENC NUM_REDUCE_CONV) a in
  MATCH_MP POLY_LEAD_EQ (CONJ th (CONJ (ARITH_RULE(mk_eq(m,n))) eqa));;

let POLY_LEAD_GOAL_TAC =
  let is_poly_lead tm =
    match tm with
      Comb(Comb(Comb(Comb(Const("poly_lead",_),_),_),_),_) -> true
    | _ -> false in
  let POLY_LEAD_RAISE_RULE n th =
    let m = rand(rator(rator(concl th))) in
    if m = n then th else
    try CONV_RULE(RATOR_CONV(RATOR_CONV(RAND_CONV
          (K(ARITH_RULE(mk_eq(m,n))))))) th
    with Failure _ ->
      MATCH_MP POLY_LEAD_LT (CONJ th (ARITH_RULE(mk_binary "<" (m,n)))) in
  let rec POLY_LEAD_AT_RULE atoms n tm =
    match tm with
      Comb(Comb(Comb(Const("ring_add",_),_),x),y) ->
        MATCH_MP POLY_LEAD_ADD
          (CONJ (POLY_LEAD_AT_RULE atoms n x) (POLY_LEAD_AT_RULE atoms n y))
    | Comb(Comb(Comb(Const("ring_sub",_),_),x),y) ->
        MATCH_MP POLY_LEAD_SUB
          (CONJ (POLY_LEAD_AT_RULE atoms n x) (POLY_LEAD_AT_RULE atoms n y))
    | Comb(Const("ring_0",_),p) -> ISPECL [rand(rator p); n] POLY_LEAD_0
    | _ -> POLY_LEAD_RAISE_RULE n (POLY_LEAD_RULE atoms tm) in
  let POLY_LEAD_GOAL_TAC (vtac:tactic) : tactic = fun (asl,w as g) ->
    let r = rand(rator(rator(rator w))) in
    let n = rand(rator(rator w)) and tm = rand(rator w) in
    let atoms = ISPEC r POLY_LEAD_1 :: ISPECL [r; `0`] POLY_LEAD_0 ::
                map (ASSUME o concl)
                  (filter (is_poly_lead o concl) (map snd asl)) in
    let th = POLY_LEAD_AT_RULE atoms n tm in
    let a = rand(concl th) in
    let th' = itlist DISCH (hyp th) th in
    (MATCH_MP_TAC POLY_LEAD_EQ THEN MAP_EVERY EXISTS_TAC [n; a] THEN
     REPEAT CONJ_TAC THENL
      [MP_TAC th' THEN ASM_REWRITE_TAC[]; REFL_TAC; vtac]) g in
  POLY_LEAD_GOAL_TAC;;

let RING_OF_NUM_ARITH_TAC : tactic =
  REWRITE_TAC[GSYM RING_OF_NUM_0; GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_EXP;
              GSYM RING_OF_NUM_MUL] THEN
  (MATCH_MP_TAC RING_SUB_OF_NUM ORELSE AP_TERM_TAC) THEN ARITH_TAC;;

let EC_PREEDS_LEAD = prove
 (`!(r:A ring) (b:(1->num)->A) (c:(1->num)->A) (d:(1->num)->A).
     poly_lead r 6 b (ring_of_num r 16) /\
     poly_lead r 4 c (ring_of_num r 3) /\
     poly_lead r 6 d (ring_of_num r 2)
     ==> !n. poly_lead r ((n EXP 2 - (if EVEN n then 4 else 1)) DIV 2)
               (ec_preeds (poly_ring r (:1)) (b,c,d) n)
               (ring_of_num r (if EVEN n then n DIV 2 else n))`,
  let POLY_LEAD_NUM_TAC : tactic =
    let is_poly_lead tm =
      match tm with
        Comb(Comb(Comb(Comb(Const("poly_lead",_),_),_),_),_) -> true
      | _ -> false in
    fun (asl,w as g) ->
      let atoms = filter (is_poly_lead o concl) (map snd asl) in
      let th = POLY_LEAD_RULE atoms (rand(rator w)) in
      let n = rand(rator(rator(concl th))) and a = rand(concl th) in
      let th' =
        itlist DISCH (filter (fun h -> not(is_poly_lead h)) (hyp th)) th in
      (MATCH_MP_TAC POLY_LEAD_EQ THEN MAP_EVERY EXISTS_TAC [n;a] THEN
       REPEAT CONJ_TAC THENL
        [MP_TAC th' THEN ASM_SIMP_TAC[];
         ARITH_TAC;
         REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_EXP;
                     GSYM RING_OF_NUM_MUL] THEN
         MATCH_MP_TAC RING_SUB_OF_NUM THEN ARITH_TAC]) g in
  let EC_PREEDS_IH_TAC t =
    FIRST_ASSUM(fun th ->
      let th1 = SPEC t th in
      MP_TAC(MP th1 (ARITH_RULE(lhand(concl th1))))) THEN
    REWRITE_TAC[EC_DIVPOLY_DEG_ODD; EC_DIVPOLY_LEAD_ODD; EC_DIVPOLY_DEG_EVEN;
                EC_DIVPOLY_LEAD_EVEN] THEN
    DISCH_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  DISJ_CASES_TAC(SPEC `n:num` EC_PREEDS_CASES) THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
     `(n:num) <= 4 ==> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4`)) THEN
    ASM_REWRITE_TAC[EC_PREEDS_SMALL] THEN
    REWRITE_TAC[ARITH_EVEN] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[POLY_LEAD_0; POLY_LEAD_1; RING_OF_NUM_0; RING_OF_NUM_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
   (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS; ADD1] (SPEC `m:num` EVEN_OR_ODD)) THEN
  ONCE_REWRITE_TAC[EC_PREEDS_STEP] THENL
   [REWRITE_TAC[ARITH_RULE
     `2 * (k:num) + 3 = 2 * (k + 1) + 1 /\ 2 * k + 4 = 2 * (k + 1) + 2 /\
      2 * (2 * k) + 5 = 2 * (2 * k + 2) + 1`] THEN
    REWRITE_TAC[EC_DIVPOLY_DEG_ODD; EC_DIVPOLY_LEAD_ODD] THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
    MAP_EVERY EC_PREEDS_IH_TAC
     [`2 * (k:num) + 1`; `2 * (k:num) + 2`; `2 * ((k:num) + 1) + 1`;
      `2 * ((k:num) + 1) + 2`] THEN
    POLY_LEAD_NUM_TAC;
    REWRITE_TAC[ARITH_RULE
     `(2 * (k:num) + 1) + 4 = 2 * (k + 2) + 1 /\
      (2 * k + 1) + 2 = 2 * (k + 1) + 1 /\ (2 * k + 1) + 1 = 2 * k + 2 /\
      (2 * k + 1) + 3 = 2 * (k + 1) + 2 /\
      2 * (2 * k + 1) + 5 = 2 * (2 * k + 3) + 1`] THEN
    REWRITE_TAC[EC_DIVPOLY_DEG_ODD; EC_DIVPOLY_LEAD_ODD] THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
    MAP_EVERY EC_PREEDS_IH_TAC
     [`2 * (k:num) + 2`; `2 * ((k:num) + 1) + 1`; `2 * ((k:num) + 1) + 2`;
      `2 * ((k:num) + 2) + 1`] THEN
    POLY_LEAD_NUM_TAC;
    REWRITE_TAC[ARITH_RULE
     `2 * (k:num) + 3 = 2 * (k + 1) + 1 /\ 2 * k + 4 = 2 * (k + 1) + 2 /\
      2 * k + 5 = 2 * (k + 2) + 1 /\
      2 * (2 * k) + 6 = 2 * (2 * k + 2) + 2`] THEN
    REWRITE_TAC[EC_DIVPOLY_DEG_EVEN; EC_DIVPOLY_LEAD_EVEN] THEN
    MAP_EVERY EC_PREEDS_IH_TAC
     [`2 * (k:num) + 1`; `2 * (k:num) + 2`; `2 * ((k:num) + 1) + 1`;
      `2 * ((k:num) + 1) + 2`; `2 * ((k:num) + 2) + 1`] THEN
    POLY_LEAD_NUM_TAC;
    REWRITE_TAC[ARITH_RULE
     `(2 * (k:num) + 1) + 1 = 2 * k + 2 /\
      (2 * k + 1) + 2 = 2 * (k + 1) + 1 /\
      (2 * k + 1) + 3 = 2 * (k + 1) + 2 /\
      (2 * k + 1) + 4 = 2 * (k + 2) + 1 /\
      (2 * k + 1) + 5 = 2 * (k + 2) + 2 /\
      2 * (2 * k + 1) + 6 = 2 * (2 * k + 3) + 2`] THEN
    REWRITE_TAC[EC_DIVPOLY_DEG_EVEN; EC_DIVPOLY_LEAD_EVEN] THEN
    MAP_EVERY EC_PREEDS_IH_TAC
     [`2 * (k:num) + 2`; `2 * ((k:num) + 1) + 1`; `2 * ((k:num) + 1) + 2`;
      `2 * ((k:num) + 2) + 1`; `2 * ((k:num) + 2) + 2`] THEN
    POLY_LEAD_NUM_TAC]);;

let EC_PREEDS_SEEDS_TAC : tactic = fun (asl,w as g) ->
  let pe = find_term (fun t -> match t with
      Comb(Comb(Comb(Const("ec_preeds",_),_),_),_) -> true | _ -> false) w in
  let b,cd = dest_pair(rand(rator pe)) in
  let c,d = dest_pair cd in
  let s2 = rand(rator b) in
  let thb = POLY_LEAD_FIX_RULE `6`
    (MATCH_MP (SPEC `2` (ISPEC `r:A ring` POLY_LEAD_POW))
              (POLY_LEAD_SUM_RULE [] `3` s2)) in
  let thc = POLY_LEAD_FIX_RULE `4` (POLY_LEAD_SUM_RULE [] `4` c) in
  let thd = POLY_LEAD_FIX_RULE `6` (POLY_LEAD_SUM_RULE [] `6` d) in
  let th = MATCH_MP EC_PREEDS_LEAD (CONJ thb (CONJ thc thd)) in
  let th' = itlist DISCH (hyp th) th in
  (MP_TAC th' THEN ASM_REWRITE_TAC[]) g;;

let EC_PREPSI_DEG = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:num).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> poly_deg r (ec_prepsi (r,a1,a2,a3,a4,a6) (&n)) <=
        (n EXP 2 - (if EVEN n then 4 else 1)) DIV 2 /\
        coeff ((n EXP 2 - (if EVEN n then 4 else 1)) DIV 2)
              (ec_prepsi (r,a1,a2,a3,a4,a6) (&n)) =
        ring_of_num r (if EVEN n then n DIV 2 else n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_B_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_prepsi] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
  EC_PREEDS_SEEDS_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[poly_lead] THEN
  STRIP_TAC THEN ASM_CASES_TAC `(n:num) = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[INT_SGN; INT_LT_REFL; RING_OF_INT_0; EC_PREEDS_SMALL] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_0] THEN
    REWRITE_TAC[ARITH_EVEN] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0; COEFF_POLY_0; RING_OF_NUM_0;
                LE_REFL];
    ASM_REWRITE_TAC[INT_SGN; INT_OF_NUM_LT; LT_NZ; RING_OF_INT_1] THEN
    ASM_SIMP_TAC[RING_MUL_LID]]);;

let EC_PREPSI_LEAD_NUM = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:num).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> poly_lead r ((n EXP 2 - (if EVEN n then 4 else 1)) DIV 2)
         (ec_prepsi (r,a1,a2,a3,a4,a6) (&n))
         (ring_of_num r (if EVEN n then n DIV 2 else n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[poly_lead] THEN
  ASM_SIMP_TAC[EC_PREPSI_DEG; EC_PREPSI_IN_POLY]);;

let EC_PREPSI_0 = prove
 (`!(r:A ring) a1 a2 a3 a4 a6.
     ec_prepsi (r,a1,a2,a3,a4,a6) (&0) = ring_0 (poly_ring r (:1))`,
  REWRITE_TAC[ec_prepsi] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[INT_SGN; INT_LT_REFL; RING_OF_INT_0; INT_ABS_NUM;
              NUM_OF_INT_OF_NUM; EC_PREEDS_SMALL] THEN
  SIMP_TAC[RING_MUL_LZERO; RING_0]);;

let EC_PREPSI_1 = prove
 (`!(r:A ring) a1 a2 a3 a4 a6.
     ec_prepsi (r,a1,a2,a3,a4,a6) (&1) = ring_1 (poly_ring r (:1))`,
  REWRITE_TAC[ec_prepsi] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[INT_SGN; INT_LT_01; RING_OF_INT_1; INT_ABS_NUM;
              NUM_OF_INT_OF_NUM; EC_PREEDS_SMALL] THEN
  SIMP_TAC[RING_MUL_LID; RING_1]);;

let EC_PREPSI_NEG = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> ec_prepsi (r,a1,a2,a3,a4,a6) (--n) =
        ring_neg (poly_ring r (:1)) (ec_prepsi (r,a1,a2,a3,a4,a6) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_B_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_prepsi] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[INT_ABS_NEG; INT_SGN_NEG; RING_OF_INT_NEG] THEN
  EC_PREEDS_SEEDS_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[poly_lead] o
    SPEC `num_of_int(int_abs(n:int))`) THEN
  SIMP_TAC[RING_MUL_LNEG; RING_OF_INT]);;

let EC_PSISQ_NEG = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> ec_psisq (r,a1,a2,a3,a4,a6) (--n) = ec_psisq (r,a1,a2,a3,a4,a6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_psisq] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[EC_PREPSI_NEG; INT_ABS_NEG; EC_PREPSI_IN_POLY;
    RING_RULE `ring_pow (r:A ring) (ring_neg r x) 2 = ring_pow r x 2`]);;

let EC_BIGPHI_NEG = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> ec_bigphi (r,a1,a2,a3,a4,a6) (--n) = ec_bigphi (r,a1,a2,a3,a4,a6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_bigphi] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[EC_PSISQ_NEG; INT_ABS_NEG] THEN
  REWRITE_TAC[INT_ARITH `--(n:int) + &1 = --(n - &1) /\
                         --(n:int) - &1 = --(n + &1)`] THEN
  ASM_SIMP_TAC[EC_PREPSI_NEG; EC_PREPSI_IN_POLY;
    RING_RULE `ring_mul (r:A ring) (ring_neg r x) (ring_neg r y) =
               ring_mul r y x`]);;

let EC_PSISQ_FACTOR_LEAD_TAC : tactic = fun (asl,w as g) ->
  let cnd = find_term is_cond w in
  let s2 = rand(rator cnd) in
  let th = POLY_LEAD_FIX_RULE `3` (POLY_LEAD_SUM_RULE [] `3` s2) in
  let th2 = CONJ th (CONJUNCT1(GEN_REWRITE_RULE I [poly_lead] th)) in
  (MP_TAC(itlist DISCH (hyp th2) th2) THEN ASM_REWRITE_TAC[]) g;;

let EC_PSISQ_0 = prove
 (`!(r:A ring) a1 a2 a3 a4 a6.
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> ec_psisq (r,a1,a2,a3,a4,a6) (&0) = ring_0 (poly_ring r (:1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_B_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_psisq] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  EC_PSISQ_FACTOR_LEAD_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[EC_PREPSI_0; INT_ABS_NUM; NUM_OF_INT_OF_NUM; ARITH_EVEN;
              RING_POW_ZERO; ARITH_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO]);;

let EC_PSISQ_LEAD_NUM = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (m:num).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> poly_lead r (m EXP 2 - 1) (ec_psisq (r,a1,a2,a3,a4,a6) (&m))
         (ring_of_num r (m EXP 2))`,
  let num_cases = prove
   (`!m. ~(m = 0) ==> ?k. m = 2 * k + 1 \/ m = 2 * k + 2`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `m:num` EVEN_OR_ODD) THEN
    REWRITE_TAC[EVEN_EXISTS; ODD_EXISTS] THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_TAC `j:num`)) THENL
     [EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC;
      EXISTS_TAC `j:num` THEN ASM_ARITH_TAC]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_SIMP_TAC[EC_PSISQ_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[RING_OF_NUM_0; POLY_LEAD_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_B_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k:num` (DISJ_CASES_THEN SUBST_ALL_TAC) o
    MATCH_MP num_cases) THEN
  W(fun (asl,w) ->
    let t = rand(rand(rand(rator w))) in
    MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; t]
      EC_PREPSI_LEAD_NUM)) THEN
  ASM_REWRITE_TAC[EC_DIVPOLY_DEG_ODD; EC_DIVPOLY_LEAD_ODD; EC_DIVPOLY_DEG_EVEN;
                  EC_DIVPOLY_LEAD_EVEN] THEN DISCH_TAC THEN
  REWRITE_TAC[ec_psisq] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
  EC_PSISQ_FACTOR_LEAD_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
  POLY_LEAD_GOAL_TAC RING_OF_NUM_ARITH_TAC);;

let EC_BIGPHI_LEAD_NUM = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (m:num).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> poly_lead r (m EXP 2) (ec_bigphi (r,a1,a2,a3,a4,a6) (&m)) (ring_1 r)`,
  let num_cases2 = prove
   (`!m. ~(m = 0) /\ ~(m = 1) ==> ?k. m = 2 * k + 2 \/ m = 2 * k + 3`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `m:num` EVEN_OR_ODD) THEN
    REWRITE_TAC[EVEN_EXISTS; ODD_EXISTS] THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_TAC `j:num`)) THEN
    EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_bigphi] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
  ASM_CASES_TAC `m = 0` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[INT_ADD_LID; INT_SUB_LZERO; ARITH_EVEN] THEN
    ASM_SIMP_TAC[EC_PSISQ_0; EC_PREPSI_NEG; EC_PREPSI_1;
                 RING_MUL_RZERO; POLY_VAR_UNIV] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SIMP_TAC[RING_RULE
     `ring_sub (r:A ring) (ring_0 r)
        (ring_mul r (ring_mul r (ring_1 r) (ring_neg r (ring_1 r)))
                    (ring_1 r)) = ring_1 r`; POLY_LEAD_1];
    ALL_TAC] THEN
  ASM_CASES_TAC `m = 1` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[ARITH_EVEN;
                INT_ARITH `(&1:int) + &1 = &2 /\ (&1:int) - &1 = &0`] THEN
    ASM_SIMP_TAC[EC_PREPSI_0; RING_MUL_RZERO; RING_MUL_LZERO;
                 EC_PREPSI_IN_POLY; EC_PSISQ_IN_POLY] THEN
    MP_TAC(CONV_RULE NUM_REDUCE_CONV
      (ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `1`]
         EC_PSISQ_LEAD_NUM)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN POLY_LEAD_GOAL_TAC RING_OF_NUM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `m:num` num_cases2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN] THENL
   [SUBGOAL_THEN `(&(2 * k + 2):int) + &1 = &(2 * (k + 1) + 1) /\
                  (&(2 * k + 2):int) - &1 = &(2 * k + 1)`
      (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[INT_EQ_SUB_RADD; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; t]
        EC_PREPSI_LEAD_NUM) THEN
      ASM_REWRITE_TAC[EC_DIVPOLY_DEG_ODD; EC_DIVPOLY_LEAD_ODD] THEN DISCH_TAC)
     [`2 * (k + 1) + 1`; `2 * k + 1`] THEN
    MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `2 * k + 2`] EC_PSISQ_LEAD_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    POLY_LEAD_GOAL_TAC RING_OF_NUM_ARITH_TAC;
    SUBGOAL_THEN `(&(2 * k + 3):int) + &1 = &(2 * (k + 1) + 2) /\
                  (&(2 * k + 3):int) - &1 = &(2 * k + 2)`
      (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[INT_EQ_SUB_RADD; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; t]
        EC_PREPSI_LEAD_NUM) THEN
      ASM_REWRITE_TAC[EC_DIVPOLY_DEG_EVEN; EC_DIVPOLY_LEAD_EVEN] THEN DISCH_TAC)
     [`2 * (k + 1) + 2`; `2 * k + 2`] THEN
    MAP_EVERY (fun t ->
      MP_TAC(CONV_RULE NUM_REDUCE_CONV
        (ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; t]
           EC_PSISQ_LEAD_NUM)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC)
     [`2 * k + 3`; `2`] THEN
    POLY_LEAD_GOAL_TAC RING_OF_NUM_ARITH_TAC]);;

let EC_PSISQ_LEAD = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> poly_lead r (num_of_int(int_abs n) EXP 2 - 1)
         (ec_psisq (r,a1,a2,a3,a4,a6) n) (ring_of_int r (n pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
    (SPEC `n:int` INT_IMAGE) THEN
  ASM_SIMP_TAC[EC_PSISQ_NEG; INT_ABS_NEG; INT_ABS_NUM;
               NUM_OF_INT_OF_NUM; INT_POW_NEG; ARITH_EVEN; INT_OF_NUM_POW;
               RING_OF_INT_OF_NUM; EC_PSISQ_LEAD_NUM]);;

let EC_BIGPHI_LEAD = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> poly_lead r (num_of_int(int_abs n) EXP 2)
         (ec_bigphi (r,a1,a2,a3,a4,a6) n) (ring_1 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
    (SPEC `n:int` INT_IMAGE) THEN
  ASM_SIMP_TAC[EC_BIGPHI_NEG; INT_ABS_NEG; INT_ABS_NUM;
               NUM_OF_INT_OF_NUM; EC_BIGPHI_LEAD_NUM]);;

let EC_PSISQ_DEG = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> poly_deg r (ec_psisq (r,a1,a2,a3,a4,a6) n) <=
        num_of_int(abs n) EXP 2 - 1 /\
        coeff (num_of_int(abs n) EXP 2 - 1) (ec_psisq (r,a1,a2,a3,a4,a6) n) =
        ring_of_int r (n pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC POLY_LEAD_IMP THEN
  MATCH_MP_TAC EC_PSISQ_LEAD THEN ASM_REWRITE_TAC[]);;

let EC_BIGPHI_DEG = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:int).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> poly_deg r (ec_bigphi (r,a1,a2,a3,a4,a6) n) <=
        num_of_int(abs n) EXP 2 /\
        coeff (num_of_int(abs n) EXP 2) (ec_bigphi (r,a1,a2,a3,a4,a6) n) =
        ring_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC POLY_LEAD_IMP THEN
  MATCH_MP_TAC EC_BIGPHI_LEAD THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Roots of prePsi: torsion, counting, separability, integrality.            *)
(* ------------------------------------------------------------------------- *)

let EC_PREPSI_DEG_EQ = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (n:num).
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
    ~(ring_of_num r n = ring_0 r)
    ==> poly_deg r (ec_prepsi (r,a1,a2,a3,a4,a6) (&n)) =
        (n EXP 2 - (if EVEN n then 4 else 1)) DIV 2 /\
        ~(ec_prepsi (r,a1,a2,a3,a4,a6) (&n) = ring_0 (poly_ring r (:1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(p:(1->num)->A) (d:num).
      ring_polynomial r p /\ poly_deg r p <= d /\ ~(coeff d p = ring_0 r)
      ==> poly_deg r p = d /\ ~(p = ring_0 (poly_ring r (:1)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN MATCH_MP_TAC POLY_DEG_GE_COEFF THEN
      EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[LE_REFL];
      DISCH_TAC THEN UNDISCH_TAC `~(coeff d (p:(1->num)->A) = ring_0 r)` THEN
      ASM_REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (r:A ring) (if EVEN n then n DIV 2 else n) = ring_0 r)`
  ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
      REWRITE_RULE[EVEN_EXISTS]) THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[RING_OF_NUM_MUL; CONTRAPOS_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_PREPSI_LEAD_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP POLY_LEAD_IMP) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[EC_PREPSI_IN_POLY; IN_POLY_RING_CARRIER]);;

let EC_PREPSI_MAP_EVAL = prove
 (`!(r:A ring) (s:B ring) (h:A->B) a1 a2 a3 a4 a6 (n:int) (z:B).
    ring_homomorphism(r,s) h /\
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ z IN ring_carrier s
    ==> poly_eval s (h o ec_prepsi (r,a1,a2,a3,a4,a6) n) z =
        poly_eval s (ec_prepsi (s,h a1,h a2,h a3,h a4,h a6) n) z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_eval] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(\v:1. z):1->B`;
                 `ec_prepsi (r:A ring,a1,a2,a3,a4,a6) n`]
    POLY_EXTEND_EVALUATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[EC_PREPSI_EXTEND] THEN REWRITE_TAC[poly_eval]);;

let EC_TORSION_IMP_PREPSI_ROOT = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (n:num) (x:A) (y:A).
    field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
    ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
    group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) n = NONE /\
    ~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 = NONE)
    ==> poly_eval f (ec_prepsi (f,a1,a2,a3,a4,a6) (&n)) x = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `&n:int`] EC_ZPOW_EQ_NONE_PSI) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `&2:int`] EC_ZPOW_EQ_NONE_PSI) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN
  ASM_SIMP_TAC[EC_PSI_AT_PREPSI] THEN
  REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; ARITH] THEN
  SUBGOAL_THEN
   `poly_eval f (ec_prepsi (f,a1,a2,a3,a4,a6) (&n)) (x:A) IN ring_carrier f /\
    poly_eval f (ec_prepsi (f,a1,a2,a3,a4,a6) (&2)) (x:A) IN ring_carrier f /\
    ring_add f (ring_add f (ring_mul f (ring_of_num f (2:num)) y)
                           (ring_mul f a1 x)) a3 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POLY_EVAL] THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID] THEN
  ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                RING_MUL_RZERO]);;

let EC_PREPSI_ROOT_IMP_TORSION = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (n:num) (x:A) (y:A).
    field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
    ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
    poly_eval f (ec_prepsi (f,a1,a2,a3,a4,a6) (&n)) x = ring_0 f
    ==> group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) n = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `&n:int`] EC_ZPOW_EQ_NONE_PSI) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EC_PSI_AT_PREPSI] THEN
  REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC RING_MUL_LZERO THEN
  RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]);;

let EC_CURVE_X_FIBRE =
  let lemma = prove
   (`!(s:(A#A)option->bool) a b. s SUBSET {a,b} ==> FINITE s /\ CARD s <= 2`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE {a:(A#A)option,b}` ASSUME_TAC THENL
     [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    TRANS_TAC LE_TRANS `CARD {a:(A#A)option,b}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[];
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
      COND_CASES_TAC THEN ARITH_TAC]) in
  prove
   (`!(f:A ring) a1 a2 a3 a4 a6 (x:A).
      integral_domain f /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f
      ==> FINITE {p | ?y. p = SOME(x,y) /\ ec_curve(f,a1,a2,a3,a4,a6) p} /\
          CARD {p | ?y. p = SOME(x,y) /\ ec_curve(f,a1,a2,a3,a4,a6) p} <= 2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `?y0:A. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y0))` THENL
     [FIRST_X_ASSUM(X_CHOOSE_TAC `y0:A`) THEN
      SUBGOAL_THEN
       `!y:A. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
              ==> y = y0 \/
                  y = ring_neg f
                       (ring_add f y0 (ring_add f (ring_mul f a1 x) a3))`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y0))` THEN
        REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN INTEGRAL_DOMAIN_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC lemma THEN
      EXISTS_TAC `SOME(x:A,y0:A)` THEN
      EXISTS_TAC
       `SOME(x:A,ring_neg (f:A ring)
               (ring_add f y0 (ring_add f (ring_mul f a1 x) a3)))`
      THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `y:A` (fun th ->
        ASSUME_TAC(CONJUNCT2 th) THEN SUBST_ALL_TAC(CONJUNCT1 th))) THEN
      REWRITE_TAC[option_INJ; PAIR_EQ] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `{p | ?y:A. p = SOME(x:A,y) /\ ec_curve(f,a1,a2,a3,a4,a6) p} = {}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; NOT_EXISTS_THM] THEN
        REPEAT GEN_TAC THEN
        DISCH_THEN(fun th ->
          ASSUME_TAC(CONJUNCT2 th) THEN SUBST_ALL_TAC(CONJUNCT1 th)) THEN
        ASM_MESON_TAC[];
        REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES] THEN ARITH_TAC]]);;

let EC_PREPSI_ROOT_COUNT =
  let parity_lemma = prove
   (`!(n:num). 2 * ((n EXP 2 - (if EVEN n then 4 else 1)) DIV 2) =
               n EXP 2 - (if EVEN n then 4 else 1)`,
    GEN_TAC THEN
    SUBGOAL_THEN `EVEN((n:num) EXP 2 - (if EVEN n then 4 else 1))` MP_TAC THENL
     [REWRITE_TAC[EVEN_SUB; EVEN_EXP] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[ARITH];
      REWRITE_TAC[EVEN_EXISTS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[DIV_MULT; ARITH_EQ]]) in
  let count_lemma = prove
   (`!(l:A ring) a1 a2 a3 a4 a6 (n:num).
      algebraically_closed_field l /\
      a1 IN ring_carrier l /\ a2 IN ring_carrier l /\ a3 IN ring_carrier l /\
      a4 IN ring_carrier l /\ a6 IN ring_carrier l /\
      ~(ec_disc(l,a1,a2,a3,a4,a6) = ring_0 l) /\ ~(ring_of_num l n = ring_0 l)
      ==> FINITE {p | ec_curve(l,a1,a2,a3,a4,a6) p /\
                      group_pow (ec_group(l,a1,a2,a3,a4,a6)) p n = NONE /\
                      ~(group_pow (ec_group(l,a1,a2,a3,a4,a6)) p 2 = NONE)} /\
          CARD {p | ec_curve(l,a1,a2,a3,a4,a6) p /\
                    group_pow (ec_group(l,a1,a2,a3,a4,a6)) p n = NONE /\
                    ~(group_pow (ec_group(l,a1,a2,a3,a4,a6)) p 2 = NONE)} =
          n EXP 2 - (if EVEN n then 4 else 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (l:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[algebraically_closed_field]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. group_pow (ec_group(l:A ring,a1,a2,a3,a4,a6)) NONE k = NONE`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`l:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_GROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 th))]) THEN
      REWRITE_TAC[GROUP_POW_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. ec_curve(l:A ring,a1,a2,a3,a4,a6) p
          ==> group_mul (ec_group(l,a1,a2,a3,a4,a6)) p NONE = p /\
              p IN group_carrier (ec_group(l,a1,a2,a3,a4,a6))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_GROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 th))]) THEN
      ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; IN; GROUP_MUL_RID];
      ALL_TAC] THEN
    ABBREV_TAC `G = ec_group(l:A ring,a1,a2,a3,a4,a6)` THEN
    MP_TAC(SPECL [`l:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
      EC_TORSION_CARD) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{p | ec_curve(l,a1,a2,a3,a4,a6) p /\
           group_pow G p n = NONE /\
           ~(group_pow G p 2 = NONE)} =
      {p | ec_curve(l,a1,a2,a3,a4,a6) p /\ group_pow G p n = NONE} DIFF
      {p | ec_curve(l:A ring,a1,a2,a3,a4,a6) p /\ group_pow G p n = NONE /\
           group_pow G p 2 = NONE}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM] THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{p | ec_curve(l:A ring,a1,a2,a3,a4,a6) p /\
           group_pow G p n = NONE /\
           group_pow G p 2 = NONE} SUBSET
      {p | ec_curve(l,a1,a2,a3,a4,a6) p /\ group_pow G p n = NONE}`
    ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_DIFF; CARD_DIFF] THEN AP_TERM_TAC THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
        REWRITE_RULE[EVEN_EXISTS]) THEN
      SUBGOAL_THEN
       `{p | ec_curve(l:A ring,a1,a2,a3,a4,a6) p /\
             group_pow G p (2 * (m:num)) = NONE /\
             group_pow G p 2 = NONE} =
        {p | ec_curve(l,a1,a2,a3,a4,a6) p /\ group_pow G p 2 = NONE}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
        X_GEN_TAC `p:(A#A)option` THEN
        ASM_CASES_TAC `ec_curve(l:A ring,a1,a2,a3,a4,a6) p` THEN
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `group_pow G (p:(A#A)option) 2 = NONE` THEN
        ASM_SIMP_TAC[GROUP_POW_MUL];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_of_num (l:A ring) 2 = ring_0 l)` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          free_in `m:num` (concl th) && is_neg (concl th))) THEN
        REWRITE_TAC[RING_OF_NUM_MUL; CONTRAPOS_THM] THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_OF_NUM];
        ALL_TAC] THEN
      MP_TAC(SPECL [`l:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                    `2:num`] EC_TORSION_CARD) THEN
      ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
        REWRITE_RULE[NOT_EVEN; ODD_EXISTS]) THEN
      SUBGOAL_THEN
       `{p | ec_curve(l:A ring,a1,a2,a3,a4,a6) p /\
             group_pow G p (SUC(2 * (m:num))) = NONE /\
             group_pow G p 2 = NONE} = {NONE}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `p:(A#A)option` THEN EQ_TAC THENL
         [STRIP_TAC THEN
          UNDISCH_TAC
           `group_pow G (p:(A#A)option) (SUC(2 * (m:num))) = NONE` THEN
          ASM_SIMP_TAC[group_pow; GROUP_POW_MUL];
          DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ec_curve]];
        REWRITE_TAC[CARD_SING]]]) in
  let roots_lemma = prove
   (`!(f:A ring) a1 a2 a3 a4 a6 (s:A->bool).
      integral_domain f /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ FINITE s
      ==> FINITE {p | ?x y. x IN s /\ p = SOME(x,y) /\
                            ec_curve(f,a1,a2,a3,a4,a6) p} /\
          CARD {p | ?x y. x IN s /\ p = SOME(x,y) /\
                          ec_curve(f,a1,a2,a3,a4,a6) p} <= 2 * CARD s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{p | ?x y. x IN s /\ p = SOME(x,y) /\
                 ec_curve(f:A ring,a1,a2,a3,a4,a6) p} =
      UNIONS {{p | ?y. p = SOME(x,y) /\ ec_curve(f,a1,a2,a3,a4,a6) p} |
              (x:A) IN s}`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIONS_GSPEC; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[FINITE_IMAGE; EC_CURVE_X_FIBRE];
      MATCH_MP_TAC(ARITH_RULE
       `(c:num) <= CARD (s:A->bool) * 2 ==> c <= 2 * CARD s`) THEN
      MATCH_MP_TAC CARD_UNIONS_LE THEN
      ASM_SIMP_TAC[HAS_SIZE; EC_CURVE_X_FIBRE]]) in
  prove
   (`!(l:A ring) a1 a2 a3 a4 a6 (n:num).
      algebraically_closed_field l /\
      a1 IN ring_carrier l /\ a2 IN ring_carrier l /\ a3 IN ring_carrier l /\
      a4 IN ring_carrier l /\ a6 IN ring_carrier l /\
      ~(ec_disc(l,a1,a2,a3,a4,a6) = ring_0 l) /\ ~(ring_of_num l n = ring_0 l)
      ==> CARD {x | x IN ring_carrier l /\
                    poly_eval l (ec_prepsi (l,a1,a2,a3,a4,a6) (&n)) x =
                    ring_0 l} =
          poly_deg l (ec_prepsi (l,a1,a2,a3,a4,a6) (&n)) /\
          !x y. ec_curve(l,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                poly_eval l (ec_prepsi (l,a1,a2,a3,a4,a6) (&n)) x = ring_0 l
                ==> ~(group_pow (ec_group(l,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 =
                      NONE)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (l:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[algebraically_closed_field]; ALL_TAC] THEN
    SUBGOAL_THEN `integral_domain (l:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    MP_TAC(SPECL [`l:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
      EC_PREPSI_DEG_EQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`l:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
      count_lemma) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `ec_prepsi (l:A ring,a1,a2,a3,a4,a6) (&n)`]
      POLY_ROOT_BOUND) THEN
    ASM_SIMP_TAC[EC_PREPSI_IN_POLY] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `{x | x IN ring_carrier l /\
            poly_eval l (ec_prepsi (l:A ring,a1,a2,a3,a4,a6) (&n)) x =
            ring_0 l}`] roots_lemma) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC `n:num` parity_lemma) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{p | ec_curve(l:A ring,a1,a2,a3,a4,a6) p /\
           group_pow (ec_group(l,a1,a2,a3,a4,a6)) p n = NONE /\
           ~(group_pow (ec_group(l,a1,a2,a3,a4,a6)) p 2 = NONE)} SUBSET
      {p | ?x y. x IN {x | x IN ring_carrier l /\
                           poly_eval l (ec_prepsi (l,a1,a2,a3,a4,a6) (&n)) x =
                           ring_0 l} /\
                 p = SOME(x,y) /\ ec_curve(l,a1,a2,a3,a4,a6) p}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`l:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
          EC_GROUP) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 th))]) THEN
        REWRITE_TAC[GROUP_POW_ID];
        MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
        MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [UNDISCH_TAC `ec_curve(l:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
          REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
          MATCH_MP_TAC EC_TORSION_IMP_PREPSI_ROOT THEN
          EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CARD_SUBSET)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[CARD_SUBSET_LE]
     `!a b:(A#A)option->bool.
        a SUBSET b ==> FINITE b ==> CARD b <= CARD a ==> a = b`)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `ec_curve(l:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
      REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x:A,y:A)` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

let EC_PREPSI_ROOT_IFF = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (n:num) (x:A) (y:A).
    field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
    ~(ring_of_num f n = ring_0 f) /\
    ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
    ==> (poly_eval f (ec_prepsi (f,a1,a2,a3,a4,a6) (&n)) x = ring_0 f <=>
         group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) n = NONE /\
         ~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 = NONE))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN MATCH_MP_TAC EC_TORSION_IMP_PREPSI_ROOT THEN
    EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_PREPSI_ROOT_IMP_TORSION THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)ring` (X_CHOOSE_THEN `h:A->A#num`
    MP_TAC)) THEN
  REWRITE_TAC[algebraic_extension; field_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(f,l) (h:A->A#num)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN ring_carrier f ==> (h:A->A#num) z IN ring_carrier l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier f /\ (h:A->A#num) z = ring_0 l ==> z = ring_0 f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism; RING_HOMOMORPHISM_0; RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_disc(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN RING_CARRIER_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval l (ec_prepsi (l,h a1,h a2,h a3,h a4,h a6) (&n))
     ((h:A->A#num) x) = ring_0 l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`; `a1:A`; `a2:A`;
      `a3:A`; `a4:A`; `a6:A`; `&n:int`; `(h:A->A#num) x`]
      EC_PREPSI_MAP_EVAL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `l:(A#num)ring`; `x:A`; `h:A->A#num`;
      `ec_prepsi (f:A ring,a1,a2,a3,a4,a6) (&n)`]
      POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[EC_PREPSI_IN_POLY] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(l,h a1,h a2,h a3,h a4,h a6) (SOME((h:A->A#num) x,h y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`; `a1:A`; `a2:A`;
      `a3:A`; `a4:A`; `a6:A`; `SOME(x:A,y:A)`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[ec_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6))
     (SOME((h:A->A#num) x,h y)) 2 = NONE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`; `a1:A`; `a2:A`;
      `a3:A`; `a4:A`; `a6:A`] EC_MAP_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`SOME(x:A,y:A)`; `2:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; IN]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ec_map] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
    `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`; `n:num`]
    EC_PREPSI_ROOT_COUNT) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`; `a1:A`; `a2:A`;
      `a3:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
    MP_TAC(ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_OF_NUM];
    DISCH_THEN(MP_TAC o SPECL [`(h:A->A#num) x`; `(h:A->A#num) y`] o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

let EC_PREPSI_SEPARABLE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (n:num).
    field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ring_mul f (ring_of_num f n) (ec_disc(f,a1,a2,a3,a4,a6)) = ring_0 f)
    ==> poly_separable f (ec_prepsi (f,a1,a2,a3,a4,a6) (&n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_disc(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN RING_CARRIER_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (f:A ring) n = ring_0 f) /\
    ~(ec_disc(f:A ring,a1,a2,a3,a4,a6) = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)ring` (X_CHOOSE_THEN `h:A->A#num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `field_extension (f,l) (h:A->A#num)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(f,l) (h:A->A#num)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN ring_carrier f ==> (h:A->A#num) z IN ring_carrier l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier f /\ (h:A->A#num) z = ring_0 l ==> z = ring_0 f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism; RING_HOMOMORPHISM_0;
                  RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) = ring_0 l) /\
    ~(ring_of_num l n = ring_0 (l:(A#num)ring))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`; `a1:A`; `a2:A`;
      `a3:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
    MP_TAC(ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->A#num`; `f:A ring`; `l:(A#num)ring`;
    `ec_prepsi (f:A ring,a1,a2,a3,a4,a6) (&n)`]
    POLY_SEPARABLE_ROOT_COUNT_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_PREPSI_DEG_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[POLY_RING_CLAUSES]) THEN
  ASM_SIMP_TAC[EC_PREPSI_IN_POLY] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier l /\
         poly_eval l ((h:A->A#num) o ec_prepsi (f,a1,a2,a3,a4,a6) (&n)) x =
         ring_0 l} =
    {x | x IN ring_carrier l /\
         poly_eval l (ec_prepsi (l,h a1,h a2,h a3,h a4,h a6) (&n)) x =
         ring_0 l}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:A#num` THEN
    ASM_CASES_TAC `(z:A#num) IN ring_carrier l` THEN
    ASM_SIMP_TAC[EC_PREPSI_MAP_EVAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
    `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`; `n:num`]
    EC_PREPSI_ROOT_COUNT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
    `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`; `n:num`]
    EC_PREPSI_DEG_EQ) THEN
  ASM_SIMP_TAC[]);;
