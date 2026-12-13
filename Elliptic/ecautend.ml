(* ========================================================================= *)
(* Automorphisms of an elliptic curve and the endomorphisms [m] + [n] c.     *)
(*                                                                           *)
(* Let k be algebraically closed and c an automorphism of E, that is a       *)
(* change of variables (u,r,s,t) that fixes E. On the parameter t = x/y at   *)
(* O a change of variables is the multiplication by u up to terms of order   *)
(* at least 2 (EC_COV_FORMAL). So the point b = [m] xi + [n] c(xi) of E over *)
(* the function field (xi the generic point) has t(b) = (m + n u) t(xi) up   *)
(* to order 2 (EC_AUT_COMBINATION_FORMAL), and when m + n u is not 0 in k    *)
(* the substitution map of b keeps orders at O and then, by translation, at  *)
(* every point: ord_p (z o b) = ord_(b p) z (EC_AUT_COMBINATION_PULL_ORD).   *)
(* If c satisfies c^2 - tr c + 1 = 0 on the points then u^2 - tr u + 1 = 0   *)
(* in k (EC_AUT_TANGENT_CHAR_EQ), and m + n u is not 0 as soon as            *)
(* m^2 + tr m n + n^2 is not 0 in k.                                         *)
(*                                                                           *)
(* The point c(xi) is an endomorphism of degree 1 (EC_AUT_FENDO), so c       *)
(* satisfies c^2 - t c + 1 = 0 on the points with t^2 <= 4, where t = 2      *)
(* only for the identity and t = -2 only for the negation (EC_AUT_CHAR_EQ).  *)
(* If u^2 + t u v + v^2 is not 0 in k, the endomorphism b = [u] + [v] c is   *)
(* onto with a finite kernel K of u^2 + t u v + v^2 elements, and b is the   *)
(* quotient map of E by K followed by a change of variables from E/K to E    *)
(* (EC_AUT_COMBINATION_VELU).                                                *)
(* ========================================================================= *)

needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/isogkernel.ml";;
needs "Elliptic/veluquot.ml";;

let ecautend_saved_interface = !the_interface;;
let ecautend_saved_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviation for elements of the function field, removed at the      *)
(* end of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* Two ring identities for a change of variables.                            *)
(* ------------------------------------------------------------------------- *)

let EC_COV_FORMAL_ID1 = prove
 (`!K y s x r t:A.
        y IN ring_carrier K /\ s IN ring_carrier K /\ x IN ring_carrier K /\
        r IN ring_carrier K /\ t IN ring_carrier K
        ==> ring_sub K (ring_sub K y (ring_mul K s (ring_sub K x r))) t =
            ring_add K y
              (ring_neg K (ring_add K (ring_mul K s (ring_sub K x r)) t))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_COV_FORMAL_ID2 = prove
 (`!K u r s t x y q1 q2 x' y':A.
        u IN ring_carrier K /\ r IN ring_carrier K /\ s IN ring_carrier K /\
        t IN ring_carrier K /\ x IN ring_carrier K /\ y IN ring_carrier K /\
        q1 IN ring_carrier K /\ q2 IN ring_carrier K /\
        x' IN ring_carrier K /\ y' IN ring_carrier K /\
        ring_mul K q1 y' = x' /\ ring_mul K q2 y = x /\
        ring_mul K x' (ring_pow K u 2) = ring_sub K x r /\
        ring_mul K y' (ring_pow K u 3) =
        ring_sub K (ring_sub K y (ring_mul K s (ring_sub K x r))) t
        ==> ring_mul K (ring_sub K q1 (ring_mul K u q2))
              (ring_mul K
                (ring_sub K (ring_sub K y (ring_mul K s (ring_sub K x r))) t)
                y) =
            ring_mul K u
              (ring_add K
                (ring_sub K (ring_mul K s (ring_mul K x (ring_sub K x r)))
                            (ring_mul K r y))
                (ring_mul K t x))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A change of variables at a point with a pole of x, over a valued field:   *)
(* the new point has a pole of x, and x'/y' = u x/y up to twice the order    *)
(* of x/y.                                                                   *)
(* ------------------------------------------------------------------------- *)

let EC_COV_FORMAL_ABS = prove
 (`!K (v:A->int) b1 b2 b3 b4 b6 u r s t x y.
        (field K /\ v(ring_1 K) = &0 /\
         (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
                ~(z = ring_0 K) /\ ~(w = ring_0 K)
                ==> v(ring_mul K z w) = v z + v w) /\
         (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
                ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
                ~(ring_add K z w = ring_0 K)
                ==> min (v z) (v w) <= v(ring_add K z w)) /\
         (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
              ==> v(ring_neg K z) = v z)) /\
        b1 IN ring_carrier K /\ b2 IN ring_carrier K /\ b3 IN ring_carrier K /\
        b4 IN ring_carrier K /\ b6 IN ring_carrier K /\
        (b1 = ring_0 K \/ &0 <= v b1) /\ (b2 = ring_0 K \/ &0 <= v b2) /\
        (b3 = ring_0 K \/ &0 <= v b3) /\ (b4 = ring_0 K \/ &0 <= v b4) /\
        (b6 = ring_0 K \/ &0 <= v b6) /\
        u IN ring_carrier K /\ ~(u = ring_0 K) /\ v u = &0 /\
        r IN ring_carrier K /\ s IN ring_carrier K /\ t IN ring_carrier K /\
        (r = ring_0 K \/ &0 <= v r) /\ (s = ring_0 K \/ &0 <= v s) /\
        (t = ring_0 K \/ &0 <= v t) /\
        ec_curve(K,b1,b2,b3,b4,b6) (SOME(x,y)) /\
        ~(x = ring_0 K) /\ v x < &0
        ==> ?x' y'. ec_cov_point K (u,r,s,t) (SOME(x,y)) = SOME(x',y') /\
                    x' IN ring_carrier K /\ y' IN ring_carrier K /\
                    ~(x' = ring_0 K) /\ v x' < &0 /\
                    (ring_sub K (ring_div K x' y')
                                (ring_mul K u (ring_div K x y)) = ring_0 K \/
                     &2 * v(ring_div K x y) <=
                     v(ring_sub K (ring_div K x' y')
                                  (ring_mul K u (ring_div K x y))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "V") MP_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  USE_THEN "V" STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `x IN ring_carrier K /\ (y:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(K,b1,b2,b3,b4,b6) (SOME(x:A,y))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                 `b6:A`; `x:A`; `y:A`] FGA_POINT_ABS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `N:int = &n` THEN
  SUBGOAL_THEN `&1 <= N:int` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_REWRITE_TAC[INT_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= N:int` (LABEL_TAC "N") THENL
   [UNDISCH_TAC `&1 <= N:int` THEN INT_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun b -> SUBGOAL_THEN (FGA_OB_TERM b `&0:int`) ASSUME_TAC THENL
                       [ASM_REWRITE_TAC[INT_MUL_LZERO]; ALL_TAC])
    [`r:A`; `s:A`; `t:A`] THEN
  SUBGOAL_THEN (FGA_OB_TERM `x:A` `--(&2):int`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM `y:A` `--(&3):int`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM
    `ring_add K
       (ring_sub K (ring_mul K s (ring_mul K x (ring_sub K x r)))
                   (ring_mul K r y))
       (ring_mul K t x):A` `--(&4):int`)
  ASSUME_TAC THENL [FGA_OB_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM
    `ring_neg K (ring_add K (ring_mul K s (ring_sub K x r)) t):A`
    `--(&2):int`)
  ASSUME_TAC THENL [FGA_OB_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM `ring_neg K r:A` `&0:int`) ASSUME_TAC THENL
   [FGA_OB_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub K x r IN ring_carrier K /\
    ring_sub K (ring_sub K y (ring_mul K s (ring_sub K x r))) t:A IN
    ring_carrier K`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `x:A`; `ring_neg K r:A`]
    FGA_V_ADD_LT) THEN
  ASM_SIMP_TAC[RING_NEG] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o check (fun th ->
      is_conj(concl th) && lhand(lhand(concl th)) = `ring_neg K r:A`)) THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
    UNDISCH_TAC `&1 <= N:int` THEN INT_ARITH_TAC;
    REWRITE_TAC[GSYM ring_sub] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `y:A`;
    `ring_neg K (ring_add K (ring_mul K s (ring_sub K x r)) t):A`]
    FGA_V_ADD_LT) THEN
  ASM_SIMP_TAC[RING_NEG; RING_ADD; RING_MUL; RING_SUB] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o check (fun th ->
      is_conj(concl th) &&
      lhand(lhand(concl th)) =
      `ring_neg K (ring_add K (ring_mul K s (ring_sub K x r)) t):A`)) THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
    UNDISCH_TAC `&1 <= N:int` THEN INT_ARITH_TAC;
    MP_TAC(ISPECL [`K:A ring`; `y:A`; `s:A`; `x:A`; `r:A`; `t:A`]
      EC_COV_FORMAL_ID1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `u:A`] FGA_V_POW) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN DISCH_TAC THEN
  USE_THEN "V" (fun vth ->
    MP_TAC(SPECL [`ring_sub K x r:A`; `ring_pow K u 2:A`]
                 (MATCH_MP FGA_V_DIV vth)) THEN
    MP_TAC(SPECL
     [`ring_sub K (ring_sub K y (ring_mul K s (ring_sub K x r))) t:A`;
      `ring_pow K u 3:A`] (MATCH_MP FGA_V_DIV vth))) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW; INT_SUB_RZERO] THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_sub K x r:A`; `ring_pow K u 2:A`]
    FIELD_DIV_RMUL) THEN
  MP_TAC(ISPECL
   [`K:A ring`;
    `ring_sub K (ring_sub K y (ring_mul K s (ring_sub K x r))) t:A`;
    `ring_pow K u 3:A`] FIELD_DIV_RMUL) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW] THEN
  ABBREV_TAC `x' = ring_div K (ring_sub K x r) (ring_pow K u 2):A` THEN
  ABBREV_TAC
   `y' = ring_div K
          (ring_sub K (ring_sub K y (ring_mul K s (ring_sub K x r))) t)
          (ring_pow K u 3):A` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MAP_EVERY EXISTS_TAC [`x':A`; `y':A`] THEN
  ASM_REWRITE_TAC[ec_cov_point] THEN
  CONJ_TAC THENL [UNDISCH_TAC `&1 <= N:int` THEN INT_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "V" (fun vth ->
    MP_TAC(SPECL [`x':A`; `y':A`] (MATCH_MP FGA_V_DIV vth))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`K:A ring`; `x':A`; `y':A`] FIELD_DIV_RMUL) THEN
  MP_TAC(ISPECL [`K:A ring`; `x:A`; `y:A`] FIELD_DIV_RMUL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_div K x y:A IN ring_carrier K` MP_TAC THENL
   [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  ABBREV_TAC `q1 = ring_div K x' y':A` THEN
  ABBREV_TAC `q2 = ring_div K x y:A` THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `u:A`; `r:A`; `s:A`; `t:A`; `x:A`; `y:A`;
                 `q1:A`; `q2:A`; `x':A`; `y':A`] EC_COV_FORMAL_ID2) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Yn = ring_sub K (ring_sub K y (ring_mul K s (ring_sub K x r))) t:A` THEN
  ABBREV_TAC
   `M = ring_add K
         (ring_sub K (ring_mul K s (ring_mul K x (ring_sub K x r)))
                     (ring_mul K r y))
         (ring_mul K t x):A` THEN
  ABBREV_TAC `D = ring_sub K q1 (ring_mul K u q2):A` THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `D:A = ring_0 K` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(D:A) IN ring_carrier K /\ (Yn:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "Yn"] THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(M:A = ring_0 K)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul K D (ring_mul K Yn y):A = ring_mul K u (ring_0 K)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `v:A->int` o check (fun th ->
    is_eq(concl th) &&
    lhand(concl th) = `ring_mul K D (ring_mul K Yn y):A`)) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o check (fun th ->
    is_conj(concl th) && lhand(lhand(concl th)) = `M:A`)) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&1 <= N:int` THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same over the function field, for a change of variables with          *)
(* constant coefficients: on t = x/y at O it is the multiplication by u up   *)
(* to twice the order of t.                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_COV_FORMAL = prove
 (`!f a1 a2 a3 a4 a6:A u r s t x y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
        ~(x = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_ford(f,a1,a2,a3,a4,a6) NONE x < &0
        ==> ?x' y'.
              ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (SOME(x,y)) = SOME(x',y') /\
              x' IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
              y' IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
              ~(x' = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
              ec_ford(f,a1,a2,a3,a4,a6) NONE x' < &0 /\
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x' y')
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u))
                    (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y)) =
               ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
               &2 * ec_ford(f,a1,a2,a3,a4,a6) NONE
                      (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y) <=
               ec_ford(f,a1,a2,a3,a4,a6) NONE
                 (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x' y')
                    (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u))
                       (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f r)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f s)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f t)`;
    `x:ecL`; `y:ecL`] EC_COV_FORMAL_ABS) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    FGA_FFIELD_VAL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VOR_QCONST) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `u:A`] EC_FORD_CONST) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve] THEN
  DISCH_THEN(MP_TAC o SPEC `u:A` o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0) o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))` THEN
  REWRITE_TAC[ec_fcurve] THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The negative of a point is its image under the change of variables        *)
(* (-1,0,-a1,-a3); so t(-P) = -t(P) up to twice the order of t(P).           *)
(* ------------------------------------------------------------------------- *)

let EC_NEG_AS_COV = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        field f /\ a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f
              (ring_neg f (ring_1 f),ring_0 f,ring_neg f a1,ring_neg f a3)
              (SOME(x,y)) =
            ec_neg (f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov_point; ec_neg; option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN
   `ring_pow f (ring_neg f (ring_1 f)) 2 = ring_1 f:A /\
    ring_pow f (ring_neg f (ring_1 f)) 3 = ring_neg f (ring_1 f)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; RING_INV_NEG; RING_INV_1; RING_1] THEN
  CONJ_TAC THEN RING_TAC);;

let EC_NEG_FORMAL_ID = prove
 (`!K q1 q2:A.
        q1 IN ring_carrier K /\ q2 IN ring_carrier K
        ==> ring_sub K q1 (ring_mul K (ring_neg K (ring_1 K)) q2) =
            ring_add K q1 q2`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_NEG_FORMAL_ABS = prove
 (`!K (v:A->int) b1 b2 b3 b4 b6 x y.
        (field K /\ v(ring_1 K) = &0 /\
         (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
                ~(z = ring_0 K) /\ ~(w = ring_0 K)
                ==> v(ring_mul K z w) = v z + v w) /\
         (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
                ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
                ~(ring_add K z w = ring_0 K)
                ==> min (v z) (v w) <= v(ring_add K z w)) /\
         (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
              ==> v(ring_neg K z) = v z)) /\
        b1 IN ring_carrier K /\ b2 IN ring_carrier K /\ b3 IN ring_carrier K /\
        b4 IN ring_carrier K /\ b6 IN ring_carrier K /\
        (b1 = ring_0 K \/ &0 <= v b1) /\ (b2 = ring_0 K \/ &0 <= v b2) /\
        (b3 = ring_0 K \/ &0 <= v b3) /\ (b4 = ring_0 K \/ &0 <= v b4) /\
        (b6 = ring_0 K \/ &0 <= v b6) /\
        ec_curve(K,b1,b2,b3,b4,b6) (SOME(x,y)) /\
        ~(x = ring_0 K) /\ v x < &0
        ==> ?y'. ec_neg(K,b1,b2,b3,b4,b6) (SOME(x,y)) = SOME(x,y') /\
                 y' IN ring_carrier K /\
                 (ring_add K (ring_div K x y') (ring_div K x y) = ring_0 K \/
                  &2 * v(ring_div K x y) <=
                  v(ring_add K (ring_div K x y') (ring_div K x y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "V") MP_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  USE_THEN "V" STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier K /\ (y:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(K,b1,b2,b3,b4,b6) (SOME(x:A,y))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_neg K b1:A = ring_0 K \/ &0 <= (v:A->int)(ring_neg K b1)) /\
    (ring_neg K b3:A = ring_0 K \/ &0 <= (v:A->int)(ring_neg K b3))`
  ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_CASES_TAC `b1:A = ring_0 K` THENL
       [DISJ1_TAC THEN ASM_REWRITE_TAC[RING_NEG_0];
        DISJ2_TAC THEN
        USE_THEN "V" (fun vth ->
          MP_TAC(SPEC `b1:A` (el 4 (CONJUNCTS vth)))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_disj(concl th) && lhand(lhand(concl th)) = `b1:A`)) THEN
        ASM_REWRITE_TAC[]];
      ASM_CASES_TAC `b3:A = ring_0 K` THENL
       [DISJ1_TAC THEN ASM_REWRITE_TAC[RING_NEG_0];
        DISJ2_TAC THEN
        USE_THEN "V" (fun vth ->
          MP_TAC(SPEC `b3:A` (el 4 (CONJUNCTS vth)))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_disj(concl th) && lhand(lhand(concl th)) = `b3:A`)) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                 `b6:A`; `ring_neg K (ring_1 K):A`; `ring_0 K:A`;
                 `ring_neg K b1:A`; `ring_neg K b3:A`; `x:A`; `y:A`]
    EC_COV_FORMAL_ABS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_0; RING_1; RING_NEG_EQ_0; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `x:A`; `y:A`] EC_NEG_AS_COV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':A` (X_CHOOSE_THEN `y':A` (fun th ->
    MP_TAC(CONJUNCT2 th) THEN
    CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC (CONJUNCT1 th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "d"))))) THEN
  EXISTS_TAC `y':A` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "d" MP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_div K x y':A`; `ring_div K x y:A`]
    EC_NEG_FORMAL_ID) THEN
  ASM_SIMP_TAC[RING_DIV] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let EC_NEG_FORMAL = prove
 (`!f a1 a2 a3 a4 a6:A x y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
        ~(x = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_ford(f,a1,a2,a3,a4,a6) NONE x < &0
        ==> ?y'. ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) =
                 SOME(x,y') /\
                 y' IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                 (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y')
                    (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y) =
                  ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                  &2 * ec_ford(f,a1,a2,a3,a4,a6) NONE
                         (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y) <=
                  ec_ford(f,a1,a2,a3,a4,a6) NONE
                    (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y')
                       (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y)))`,
  REWRITE_TAC[ec_fcurve] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
    `x:ecL`; `y:ecL`] EC_NEG_FORMAL_ABS) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    FGA_FFIELD_VAL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VOR_QCONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integer multiples of the generic point: t(j xi) = j t(xi) up to       *)
(* order 2, for every integer j other than 0.                                *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_GE_SUB = prove
 (`!f a1 a2 a3 a4 a6:A p m z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         m <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        (w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         m <= ec_ford(f,a1,a2,a3,a4,a6) p w)
        ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            m <= ec_ford(f,a1,a2,a3,a4,a6) p
                   (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[ring_sub] THEN MATCH_MP_TAC VIN_FORD_GE_ADD THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN
  ASM_CASES_TAC `w = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[EC_FORD_NEG] THEN ASM_SMT_TAC[]);;

let EC_GENERIC_ZPOW_FORMAL_ID = prove
 (`!K t' t kk tt:A.
        t' IN ring_carrier K /\ t IN ring_carrier K /\
        kk IN ring_carrier K /\ tt IN ring_carrier K
        ==> ring_sub K t' (ring_mul K (ring_neg K kk) tt) =
            ring_sub K (ring_add K t' t) (ring_sub K t (ring_mul K kk tt))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_GENERIC_ZPOW_FORMAL = prove
 (`!f a1 a2 a3 a4 a6:A j.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(j = &0)
        ==> ?x y. group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                    (ec_generic(f,a1,a2,a3,a4,a6)) j = SOME(x,y) /\
                  ~(x = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                  ec_ford(f,a1,a2,a3,a4,a6) NONE x < &0 /\
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y)
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) j)
                        (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))) =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                   &2 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                     (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y)
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) j)
                          (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
    (SPEC `j:int` INT_IMAGE)
  THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `k:num`] FGB_GENERIC_FORMAL) THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_POW; RING_OF_INT_OF_NUM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `~(&k:int = &0)` THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= k` ASSUME_TAC THENL
   [UNDISCH_TAC `~(-- &k:int = &0)` THEN
    REWRITE_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `k:num`] FGB_GENERIC_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:ecL` (X_CHOOSE_THEN `y:ecL`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pos")))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                   `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `k:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))` THEN
    REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_NEG_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y':ecL`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "neg")))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_FORMAL_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`x:ecL`; `y':ecL`] THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW; RING_OF_INT_NEG; RING_OF_INT_OF_NUM] THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y'`;
    `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y`;
    `ring_of_num (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) k`;
    `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`]
   EC_GENERIC_ZPOW_FORMAL_ID) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_OF_NUM]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC EC_FORD_GE_SUB THEN
  ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV; RING_OF_NUM; RING_ADD;
               RING_SUB; RING_MUL] THEN
  USE_THEN "neg" MP_TAC THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= n` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A change of variables commutes with a monomorphism of fields; so an       *)
(* automorphism of E is one of E over its function field.                    *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_FCURVE = prove
 (`!f a1 a2 a3 a4 a6:A u r s t.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) IN
            ec_aut(ec_fcurve(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_AUT; IN_EC_COVS; ec_fcurve] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_COV_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[IN_EC_COVS] THEN SIMP_TAC[]);;

let EC_AUT_FPOINT_HOM = prove
 (`!f a1 a2 a3 a4 a6:A u r s t.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> group_homomorphism
              (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FCURVE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_fcurve; IN_EC_AUT; IN_EC_COVS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f r)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f s)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f t)`]
   EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The integer multiples of c(xi): t = j u t(xi) up to order 2.              *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_GE_CMUL = prove
 (`!f a1 a2 a3 a4 a6:A p m c z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        c IN ring_carrier f /\ ~(c = ring_0 f) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         m <= ec_ford(f,a1,a2,a3,a4,a6) p z)
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) z =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
            m <= ec_ford(f,a1,a2,a3,a4,a6) p
                   (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
  DISJ2_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `c:A` o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `c:A`] EC_FORD_CONST) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                 `z:ecL`] EC_FORD_MUL) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SMT_TAC[INT_ADD_LID]);;

let EC_AUT_ZPOW_FORMAL_ID = prove
 (`!K t' t0 ku nn tt:A.
        t' IN ring_carrier K /\ t0 IN ring_carrier K /\
        ku IN ring_carrier K /\ nn IN ring_carrier K /\ tt IN ring_carrier K
        ==> ring_sub K t' (ring_mul K (ring_mul K nn ku) tt) =
            ring_add K (ring_sub K t' (ring_mul K ku t0))
                       (ring_mul K ku (ring_sub K t0 (ring_mul K nn tt)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_AUT_ZPOW_FORMAL = prove
 (`!f a1 a2 a3 a4 a6:A u r s t j.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\ ~(j = &0)
        ==> ?x y. group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                    (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                      (ec_generic(f,a1,a2,a3,a4,a6))) j = SOME(x,y) /\
                  ~(x = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                  ec_ford(f,a1,a2,a3,a4,a6) NONE x < &0 /\
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y)
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                           (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) j)
                           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u)))
                        (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))) =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                   &2 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                     (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y)
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                             (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) j)
                             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u)))
                          (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FPOINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
  REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `j:int`] EC_GENERIC_ZPOW_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:ecL` (X_CHOOSE_THEN `y0:ecL`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gen")))))) THEN
  SUBGOAL_THEN `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x0,y0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                   `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `j:int`]
      GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x0 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y0 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x0,y0))` THEN
    REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `x0:ecL`; `y0:ecL`]
    EC_COV_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':ecL` (X_CHOOSE_THEN `y':ecL`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cov")))))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:ecL`; `y0:ecL`] EC_FORMAL_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x' y' IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x0 y0 IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x0 y0)
      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) j)
         (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
            (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_INT]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x':ecL`; `y':ecL`] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `j:int`] o
   MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x' y'`;
    `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x0 y0`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)`;
    `ring_of_int (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) j`;
    `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`]
   EC_AUT_ZPOW_FORMAL_ID) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_OF_INT]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VIN_FORD_GE_ADD THEN
  ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV; RING_OF_INT; RING_SUB;
               RING_MUL] THEN
  CONJ_TAC THENL
   [USE_THEN "cov" MP_TAC THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= n` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
    MATCH_MP_TAC EC_FORD_GE_CMUL THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV; RING_OF_INT; RING_SUB;
                 RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The point [m] xi + [n] c(xi): t = (m + n u) t(xi) up to order 2.          *)
(* ------------------------------------------------------------------------- *)

let EC_FCURVE_ADD_NONE = prove
 (`(!f a1 a2 a3 a4 a6:A q.
        ec_add(ec_fcurve(f,a1,a2,a3,a4,a6)) NONE q = q) /\
   (!f a1 a2 a3 a4 a6:A p.
        ec_add(ec_fcurve(f,a1,a2,a3,a4,a6)) p NONE = p)`,
  REWRITE_TAC[ec_fcurve; ec_add]);;

let EC_AUT_COMBINATION_FORMAL_ID = prove
 (`!K t t1 t2 mm nn ku tt:A.
        t IN ring_carrier K /\ t1 IN ring_carrier K /\ t2 IN ring_carrier K /\
        mm IN ring_carrier K /\ nn IN ring_carrier K /\
        ku IN ring_carrier K /\ tt IN ring_carrier K
        ==> ring_sub K t
              (ring_mul K (ring_add K mm (ring_mul K nn ku)) tt) =
            ring_add K (ring_sub K t (ring_add K t1 t2))
              (ring_add K (ring_sub K t1 (ring_mul K mm tt))
                          (ring_sub K t2 (ring_mul K (ring_mul K nn ku) tt)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_AUT_COMBINATION_FORMAL = prove
 (`!f a1 a2 a3 a4 a6:A u r s t m n x y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_generic(f,a1,a2,a3,a4,a6)) m)
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_generic(f,a1,a2,a3,a4,a6))) n) = SOME(x,y)
        ==> ~(x = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE x < &0 /\
            (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y)
               (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) m)
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) n)
                        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u))))
                  (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                     (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))) =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &2 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y)
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) m)
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) n)
                          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u))))
                    (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier f` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A,r:A,s:A,t:A) IN ec_aut(f,a1,a2,a3,a4,a6)` THEN
    REWRITE_TAC[IN_EC_AUT; IN_EC_COVS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FPOINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `SOME(x:ecL,y:ecL)`)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `n:int = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_0; EC_FCURVE_ADD_NONE] THEN
    ASM_CASES_TAC `m:int = &0` THENL
     [ASM_REWRITE_TAC[GROUP_ZPOW_0; EC_FCURVE_ADD_NONE; option_DISTINCT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `m:int`] EC_GENERIC_ZPOW_FORMAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:ecL` (X_CHOOSE_THEN `y0:ecL`
     (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN DISCH_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_conj o concl)) THEN
    ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO; RING_ADD_RZERO; RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `n:int`] EC_AUT_ZPOW_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:ecL` (X_CHOOSE_THEN `y2:ecL`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "two")))))) THEN
  ASM_CASES_TAC `m:int = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_0; EC_FCURVE_ADD_NONE; option_INJ;
                    PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    USE_THEN "two" MP_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT_0; RING_ADD_LZERO; RING_MUL; RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m:int`] EC_GENERIC_ZPOW_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:ecL` (X_CHOOSE_THEN `y1:ecL`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "one")))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x1,y1)) /\
    ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x2,y2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                     `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `m:int`]
        GROUP_ZPOW) THEN
      ASM_REWRITE_TAC[IN];
      MP_TAC(ISPECL
       [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
        `ec_cov_point (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
          (ec_generic(f,a1,a2,a3,a4,a6))`; `n:int`] GROUP_ZPOW) THEN
      ASM_REWRITE_TAC[IN] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_REWRITE_TAC[IN] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x1 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y1 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    x2 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y2 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x1,y1))`;
      `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x2,y2))`] THEN
    REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:ecL`; `y1:ecL`; `x2:ecL`; `y2:ecL`; `x:ecL`; `y:ecL`]
    EC_FORMAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "add"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:ecL`; `y1:ecL`] EC_FORMAL_POINT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x2:ecL`; `y2:ecL`] EC_FORMAL_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n1:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                   `SOME(x1:ecL,y1:ecL)`; `SOME(x2:ecL,y2:ecL)`]
      GROUP_MUL) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))` THEN
    REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x1 y1 IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x2 y2 IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y)
      (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x1 y1)
         (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x2 y2)) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x1 y1)
      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) m)
         (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
            (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x2 y2)
      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
            (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) n)
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u)))
         (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
            (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(FIRST [MATCH_MP_TAC RING_SUB; MATCH_MP_TAC RING_ADD;
                  MATCH_MP_TAC RING_MUL; CONJ_TAC]) THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y`;
    `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x1 y1`;
    `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x2 y2`;
    `ring_of_int (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) m`;
    `ring_of_int (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) n`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)`;
    `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`]
   EC_AUT_COMBINATION_FORMAL_ID) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_OF_INT]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VIN_FORD_GE_ADD THEN
  ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV; RING_OF_INT; RING_SUB;
               RING_ADD; RING_MUL] THEN
  CONJ_TAC THENL
   [USE_THEN "add" MP_TAC THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`1 <= n1`; `1 <= n2`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
    MATCH_MP_TAC VIN_FORD_GE_ADD THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV; RING_OF_INT; RING_SUB;
                 RING_ADD; RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* If m + n u is not 0 in the ground field, [m] xi + [n] c(xi) = (x,y) has   *)
(* ord_O x = -2 and ord_O y = -3.                                            *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_COMBINATION_FORD = prove
 (`!f a1 a2 a3 a4 a6:A u r s t m n x y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ~(ring_add f (ring_of_int f m) (ring_mul f (ring_of_int f n) u) =
          ring_0 f) /\
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_generic(f,a1,a2,a3,a4,a6)) m)
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_generic(f,a1,a2,a3,a4,a6))) n) = SOME(x,y)
        ==> ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
            x IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            y IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(x = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ~(y = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE x = --(&2) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE y = --(&3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `m:int`; `n:int`;
                 `x:ecL`; `y:ecL`] EC_AUT_COMBINATION_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "form"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier f` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A,r:A,s:A,t:A) IN ec_aut(f,a1,a2,a3,a4,a6)` THEN
    REWRITE_TAC[IN_EC_AUT; IN_EC_COVS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FPOINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `SOME(x:ecL,y:ecL)`)) THEN
    MP_TAC(ISPEC `ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`
      GROUP_MUL) THEN
    MP_TAC(ISPEC `ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`
      GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[IN] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))` THEN
    REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ~(ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
    ec_ford(f,a1,a2,a3,a4,a6) NONE
     (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))) = &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FORD_GENERIC_NONE) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`]
      EC_FORD_DIV) THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV; FIELD_DIV_EQ_0] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
      (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) m)
      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) n)
         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u))) =
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
      (poly_const f
        (ring_add f (ring_of_int f m) (ring_mul f (ring_of_int f n) u)))`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`]
      RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_OF_INT; RING_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = ring_add f (ring_of_int f m) (ring_mul f (ring_of_int f n) u):A` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f w) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
    ec_ford(f,a1,a2,a3,a4,a6) NONE
      (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f w)) = &0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `w:A` o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `w:A`] EC_FORD_CONST) THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve];
    ALL_TAC] THEN
  ABBREV_TAC
   `uu = ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f w))
          (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))` THEN
  SUBGOAL_THEN
   `uu IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ~(uu = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))) /\
    ec_ford(f,a1,a2,a3,a4,a6) NONE uu = &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f w)`;
                   `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
                      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`]
      EC_FORD_MUL) THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_ford(f,a1,a2,a3,a4,a6) NONE
      (ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
                      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`;
                   `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f w)`]
      FGB_RING_SPLIT) THEN
    ASM_SIMP_TAC[RING_DIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC
     `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
        (ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y) uu =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THENL
     [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
    REMOVE_THEN "form" MP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `uu:ecL`;
                   `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y)
                      uu`] EC_FORD_ADD_LT) THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_SUB; RING_DIV] THEN
    ANTS_TAC THENL [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_FORMAL_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `k = 1` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&1:int = &k` THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The pullback by b = [m] + [n] c is the substitution map of the point      *)
(* [m] xi + [n] c(xi): a monomorphism that fixes the constants and keeps     *)
(* orders at O.                                                              *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_COMBINATION_SUBST = prove
 (`!f a1 a2 a3 a4 a6:A u r s t m n x y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ~(ring_add f (ring_of_int f m) (ring_mul f (ring_of_int f n) u) =
          ring_0 f) /\
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_generic(f,a1,a2,a3,a4,a6)) m)
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_generic(f,a1,a2,a3,a4,a6))) n) = SOME(x,y)
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)) /\
            (!c. c IN ring_carrier f
                 ==> ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            ec_map (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y))
                   (ec_generic(f,a1,a2,a3,a4,a6)) = SOME(x,y) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                 ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
                 ==> ec_ford(f,a1,a2,a3,a4,a6) NONE
                       (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y) z) =
                     ec_ford(f,a1,a2,a3,a4,a6) NONE z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `m:int`; `n:int`;
                 `x:ecL`; `y:ecL`] EC_AUT_COMBINATION_FORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_FSUBST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `x:ecL`; `q:(1->num)->A`]
      WVB_FORD_RATFUN) THEN
    ASM_REWRITE_TAC[CONJUNCT1 ec_curve] THEN
    ANTS_TAC THENL [INT_ARITH_TAC; SIMP_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
              (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)) =
            ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_CONST] THEN MATCH_MP_TAC RATFUN_EVAL_CONST THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)) = x /\
    ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)) = y`
  STRIP_ASSUME_TAC THENL
   [FIND_ASSUM MP_TAC
     `ec_map (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y))
             (ec_generic(f:A ring,a1,a2,a3,a4,a6)) = SOME(x,y)` THEN
    REWRITE_TAC[ec_generic; ec_map; option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:ecL` THEN STRIP_TAC THEN
  MATCH_MP_TAC WVB_HOM_FORD_NONE THEN ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The pullback by b commutes with translations: tau_P o b^* =               *)
(* b^* o tau_(b P).                                                          *)
(* ------------------------------------------------------------------------- *)

(* Group bookkeeping: if t(xi) = xi c(p), t commutes with g and g(c q) =    *)
(* c(h q), then t(xi^m g(xi)^n) = xi^m g(xi)^n c(p^m h(p)^n).               *)

let EC_AUT_GROUP_SHIFT = prove
 (`!G H (c:B->A) (g:A->A) (h:B->B) s t xi p m n.
        abelian_group G /\ group_homomorphism(H,G) c /\
        group_homomorphism(G,G) s /\ group_homomorphism(G,G) t /\
        group_homomorphism(G,G) g /\ group_homomorphism(H,H) h /\
        xi IN group_carrier G /\ p IN group_carrier H /\
        t xi = group_mul G xi (c p) /\
        (!q. q IN group_carrier H ==> s(c q) = c q) /\
        (!z. z IN group_carrier G ==> t(g z) = g(t z)) /\
        (!q. q IN group_carrier H ==> g(c q) = c(h q))
        ==> t(group_mul G (group_zpow G xi m) (group_zpow G (g xi) n)) =
            group_mul G
              (group_mul G (group_zpow G xi m) (group_zpow G (g xi) n))
              (c(group_mul H (group_zpow H p m) (group_zpow H (h p) n))) /\
            s(group_mul G xi
                (c(group_mul H (group_zpow H p m)
                                (group_zpow H (h p) n)))) =
            group_mul G (s xi)
              (c(group_mul H (group_zpow H p m) (group_zpow H (h p) n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!q:B. q IN group_carrier H ==> (c:B->A) q IN group_carrier G) /\
    (!q:B. q IN group_carrier H ==> (h:B->B) q IN group_carrier H) /\
    (!z:A. z IN group_carrier G ==> (g:A->A) z IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `c:B->A`));
      FIRST_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `h:B->B`));
      FIRST_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `g:A->A`))] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `P1 = group_zpow H (p:B) m` THEN
  ABBREV_TAC `P2 = group_zpow H ((h:B->B) p) n` THEN
  SUBGOAL_THEN `(P1:B) IN group_carrier H /\ (P2:B) IN group_carrier H`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P1"; "P2"] THEN ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_ASSUM(MP_TAC o
      SPECL [`xi:A`; `(c:B->A)(group_mul H P1 P2)`] o
      MATCH_MP GROUP_HOMOMORPHISM_MUL o
      check (fun th -> rand(concl th) = `s:A->A`)) THEN
    ASM_SIMP_TAC[GROUP_MUL]] THEN
  SUBGOAL_THEN
   `(t:A->A)(group_zpow G xi m) =
    group_mul G (group_zpow G xi m) ((c:B->A) P1) /\
    t(group_zpow G ((g:A->A) xi) n) =
    group_mul G (group_zpow G (g xi) n) (c P2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`xi:A`; `m:int`] o
        MATCH_MP GROUP_HOMOMORPHISM_ZPOW o
        check (fun th -> rand(concl th) = `t:A->A`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW] THEN AP_TERM_TAC THEN
      EXPAND_TAC "P1" THEN
      FIRST_ASSUM(MP_TAC o SPECL [`p:B`; `m:int`] o
        MATCH_MP GROUP_HOMOMORPHISM_ZPOW o
        check (fun th -> rand(concl th) = `c:B->A`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      FIRST_ASSUM(MP_TAC o SPECL [`(g:A->A) xi`; `n:int`] o
        MATCH_MP GROUP_HOMOMORPHISM_ZPOW o
        check (fun th -> rand(concl th) = `t:A->A`)) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`xi:A`; `(c:B->A) p`] o
        MATCH_MP GROUP_HOMOMORPHISM_MUL o
        check (fun th -> rand(concl th) = `g:A->A`)) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW] THEN AP_TERM_TAC THEN
      EXPAND_TAC "P2" THEN
      FIRST_ASSUM(MP_TAC o SPECL [`(h:B->B) p`; `n:int`] o
        MATCH_MP GROUP_HOMOMORPHISM_ZPOW o
        check (fun th -> rand(concl th) = `c:B->A`)) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    SPECL [`group_zpow G (xi:A) m`; `group_zpow G ((g:A->A) xi) n`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL o
    check (fun th -> rand(concl th) = `t:A->A`)) THEN
  ASM_SIMP_TAC[GROUP_ZPOW] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`P1:B`; `P2:B`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL o
    check (fun th -> rand(concl th) = `c:B->A`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[GROUP_ZPOW]);;

let EC_AUT_POINT_HOM = prove
 (`!f a1 a2 a3 a4 a6:A u r s t.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> group_homomorphism
              (ec_group(f,a1,a2,a3,a4,a6),ec_group(f,a1,a2,a3,a4,a6))
              (ec_cov_point f (u,r,s,t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_AUT; IN_EC_COVS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let EC_AUT_MAP_COMMUTE = prove
 (`!f a1 a2 a3 a4 a6:A u r s t th z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) z
        ==> ec_map th
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) z) =
            ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) (ec_map th z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `z:(ecL#ecL)option = NONE` THENL
   [ASM_REWRITE_TAC[ec_cov_point; ec_map]; ALL_TAC] THEN
  MP_TAC(ISPEC `z:(ecL#ecL)option` (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:ecL`; `y:ecL`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `x IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))` THEN
    REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FCURVE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_fcurve; IN_EC_AUT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
  REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `th:ecL->ecL`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f r)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f s)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f t)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`]
   EC_COV_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:ecL`; `y:ecL`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[ec_map] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let EC_AUT_FCONST_COMMUTE = prove
 (`!f a1 a2 a3 a4 a6:A u r s t q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
              (ec_fconst(f,a1,a2,a3,a4,a6) q) =
            ec_fconst(f,a1,a2,a3,a4,a6) (ec_cov_point f (u,r,s,t) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `q:(A#A)option = NONE` THENL
   [ASM_REWRITE_TAC[ec_fconst; ec_cov_point; ec_map]; ALL_TAC] THEN
  MP_TAC(ISPEC `q:(A#A)option` (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_EC_AUT]) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_COV_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[ec_fconst; ec_map]);;

let EC_AUT_COMBINATION_TRANS = prove
 (`!f a1 a2 a3 a4 a6:A u r s t m n x y p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ~(ring_add f (ring_of_int f m) (ring_mul f (ring_of_int f n) u) =
          ring_0 f) /\
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_generic(f,a1,a2,a3,a4,a6)) m)
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_generic(f,a1,a2,a3,a4,a6))) n) = SOME(x,y) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) p
              (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y) z) =
            ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
              (ec_ftrans(f,a1,a2,a3,a4,a6)
                 (group_mul (ec_group(f,a1,a2,a3,a4,a6))
                    (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) p m)
                    (group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                       (ec_cov_point f (u,r,s,t) p) n)) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `m:int`; `n:int`;
                 `x:ecL`; `y:ecL`] EC_AUT_COMBINATION_SUBST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    DVB_EC_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_POINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FPOINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `q = group_mul (ec_group(f:A ring,a1,a2,a3,a4,a6))
          (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) p m)
          (group_zpow (ec_group(f,a1,a2,a3,a4,a6))
             (ec_cov_point f (u,r,s,t) p) n)` THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) q` ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_group(f:A ring,a1,a2,a3,a4,a6)` GROUP_MUL) THEN
    MP_TAC(ISPEC `ec_group(f:A ring,a1,a2,a3,a4,a6)` GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN EXPAND_TAC "q" THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
        check (fun th ->
          rand(concl th) = `ec_cov_point (f:A ring) (u,r,s,t)`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y)`]
    EC_FCURVE_MAP_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!w. w IN group_carrier(ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
         ==> ec_map (ec_ftrans(f,a1,a2,a3,a4,a6) p)
               (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                  ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                  ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                  ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) w) =
             ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
               (ec_map (ec_ftrans(f,a1,a2,a3,a4,a6) p) w)) /\
    (!w. w IN group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6))
         ==> ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
               (ec_fconst(f,a1,a2,a3,a4,a6) w) =
             ec_fconst(f,a1,a2,a3,a4,a6) (ec_cov_point f (u,r,s,t) w))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `w:(ecL#ecL)option` THEN ASM_REWRITE_TAC[IN] THEN
      DISCH_TAC THEN MATCH_MP_TAC EC_AUT_MAP_COMMUTE THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN MATCH_MP_TAC EC_AUT_FCONST_COMMUTE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                 `ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fconst(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cov_point (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))`;
                 `ec_cov_point (f:A ring) (u,r,s,t)`;
                 `ec_map(ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y))`;
                 `ec_map(ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p)`;
                 `ec_generic(f:A ring,a1,a2,a3,a4,a6)`;
                 `p:(A#A)option`; `m:int`; `n:int`] EC_AUT_GROUP_SHIFT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ECFTRANS_MAP_FCONST]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p o
                  ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)`;
                 `ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y) o
                  ec_ftrans(f,a1,a2,a3,a4,a6) q`;
                 `z:ecL`] ECFTRANS_HOM_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM EC_MAP_COMPOSE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The equation of c on the points holds at the generic point: two points    *)
(* over the function field with the same values at infinitely many points    *)
(* of E are equal.                                                           *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_GROUP_CANCEL = prove
 (`!G (a:A) p.
        abelian_group G /\ a IN group_carrier G /\ p IN group_carrier G
        ==> group_mul G (group_zpow G p (-- &1)) (group_mul G a p) = a`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_POW; GROUP_POW_1] THEN
  SUBGOAL_THEN `group_mul G (a:A) p = group_mul G p a` SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_LID]]);;

let EC_AUT_FSPEC = prove
 (`!f a1 a2 a3 a4 a6:A u r s t x0 y0.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_generic(f,a1,a2,a3,a4,a6))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_generic(f,a1,a2,a3,a4,a6))) =
            ec_cov_point f (u,r,s,t) (SOME(x0,y0)) /\
            ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                  (ec_generic(f,a1,a2,a3,a4,a6)))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                  (ec_generic(f,a1,a2,a3,a4,a6)))) =
            ec_cov_point f (u,r,s,t)
              (ec_cov_point f (u,r,s,t) (SOME(x0,y0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_pow f (u:A) 2 = ring_0 f) /\ ~(ring_pow f u 3 = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REWRITE_TAC[ec_generic; ec_cov_point; ec_fdef; ec_fspec] THEN
  EC_FVAL_TAC);;

let EC_AUT_GENERIC_CHAR_EQ = prove
 (`!f a1 a2 a3 a4 a6:A u r s t tr.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        (!P. P IN ec_points(f,a1,a2,a3,a4,a6)
             ==> ec_add (f,a1,a2,a3,a4,a6)
                   (ec_cov_point f (u,r,s,t) (ec_cov_point f (u,r,s,t) P))
                   P =
                 group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                   (ec_cov_point f (u,r,s,t) P) tr)
        ==> ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_generic(f,a1,a2,a3,a4,a6))) =
            group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ec_generic(f,a1,a2,a3,a4,a6)) (-- &1))
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                    (ec_generic(f,a1,a2,a3,a4,a6))) tr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "H" o check (is_forall o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FPOINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "homF" o CONJUNCT1 o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_POINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "homk" o CONJUNCT1 o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
  REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  REMOVE_THEN "homF" MP_TAC THEN ASM_REWRITE_TAC[IN] THEN
  DISCH_THEN(LABEL_TAC "homF") THEN
  REMOVE_THEN "homk" MP_TAC THEN ASM_REWRITE_TAC[IN] THEN
  DISCH_THEN(LABEL_TAC "homk") THEN
  ABBREV_TAC
   `cx = ec_cov_point (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
          (ec_generic(f,a1,a2,a3,a4,a6))` THEN
  ABBREV_TAC
   `ccx = ec_cov_point (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
            ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
            ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
            ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) cx` THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) cx /\
    ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) ccx`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ccx"; "cx"] THEN
    CONJ_TAC THEN REPEAT(FIRST_ASSUM MATCH_MP_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
      (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
         (ec_generic(f,a1,a2,a3,a4,a6)) (-- &1)) /\
    ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
      (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) cx tr)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MP_TAC(ISPEC `ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`
      GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `group_zpow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
       (ec_generic(f,a1,a2,a3,a4,a6)) (-- &1)`;
    `group_zpow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
       (cx:(ecL#ecL)option) tr`] EC_FSPEC_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th3 ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `cx:(ecL#ecL)option`; `tr:int`] FRB_FSPEC_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th2 ->
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `-- &1:int`]
        FRB_FSPEC_ZPOW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th1 ->
        let s1 = rand(concl th1) and s2 = rand(concl th2)
        and s3 = rand(concl th3) in
        let aff =
          `{(x:A,y:A) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))}` in
        let bad =
          list_mk_icomb "UNION" [s1; list_mk_icomb "UNION" [s2; s3]] in
        let st = list_mk_icomb "DIFF" [aff; bad] in
        ASSUME_TAC th1 THEN ASSUME_TAC th2 THEN ASSUME_TAC th3 THEN
        W(fun (asl,w) ->
          let al,be = dest_eq w in
          MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                         `a6:A`; st; al; be] TMB_FSPEC_EQ))))) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`
      GROUP_MUL) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC INFINITE_DIFF_FINITE THEN ASM_REWRITE_TAC[FINITE_UNION] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `{}:(A#A)option->bool`] WVA_AFFINE_INFINITE) THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY];
    REWRITE_TAC[IN_DIFF; IN_ELIM_PAIR_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN
  REWRITE_TAC[IN_DIFF; IN_UNION; IN_ELIM_PAIR_THM; DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
    (K ALL_TAC)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `x0:A`; `y0:A`]
    EC_AUT_FSPEC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_FSPEC_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6)
      (ec_cov_point f (u,r,s,t) (SOME(x0,y0))) /\
    ec_curve(f:A ring,a1,a2,a3,a4,a6)
      (ec_cov_point f (u,r,s,t) (ec_cov_point f (u,r,s,t) (SOME(x0,y0))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT(FIRST_ASSUM MATCH_MP_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "H" (MP_TAC o SPEC `SOME(x0:A,y0:A)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_cov_point (f:A ring) (u,r,s,t)
       (ec_cov_point f (u,r,s,t) (SOME(x0,y0)))`;
    `SOME(x0:A,y0:A)`] EC_AUT_GROUP_CANCEL) THEN
  ASM_REWRITE_TAC[IN]);;

(* ------------------------------------------------------------------------- *)
(* Hence u^2 - tr u + 1 = 0 in the ground field: compare the parameters of   *)
(* the two sides of the equation at the generic point to first order.        *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_TANGENT_ID1 = prove
 (`!K t3 kk ww tt:A.
        t3 IN ring_carrier K /\ kk IN ring_carrier K /\
        ww IN ring_carrier K /\ tt IN ring_carrier K
        ==> ring_sub K (ring_sub K t3 (ring_mul K kk tt))
                       (ring_sub K t3 (ring_mul K ww tt)) =
            ring_mul K (ring_sub K ww kk) tt`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_AUT_TANGENT_ID2 = prove
 (`!K u tt:A.
        u IN ring_carrier K /\ tt IN ring_carrier K
        ==> ring_add K (ring_sub K (ring_pow K u 2) (ring_mul K tt u))
                       (ring_1 K) =
            ring_neg K
             (ring_sub K
               (ring_add K (ring_neg K (ring_1 K)) (ring_mul K tt u))
               (ring_mul K u u))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_AUT_TANGENT_CHAR_EQ = prove
 (`!f a1 a2 a3 a4 a6:A u r s t tr.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        (!P. P IN ec_points(f,a1,a2,a3,a4,a6)
             ==> ec_add (f,a1,a2,a3,a4,a6)
                   (ec_cov_point f (u,r,s,t) (ec_cov_point f (u,r,s,t) P))
                   P =
                 group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                   (ec_cov_point f (u,r,s,t) P) tr)
        ==> ring_add f (ring_sub f (ring_pow f u 2)
                                   (ring_mul f (ring_of_int f tr) u))
                       (ring_1 f) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `tr:int`]
    EC_AUT_GENERIC_CHAR_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gen") THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FPOINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "homF" o CONJUNCT1 o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
  REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REMOVE_THEN "homF" MP_TAC THEN ASM_REWRITE_TAC[IN] THEN
  DISCH_THEN(LABEL_TAC "homF") THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FORD_GENERIC_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ~(ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
    ec_ford(f,a1,a2,a3,a4,a6) NONE
     (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))) = &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`]
      EC_FORD_DIV) THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV; FIELD_DIV_EQ_0] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `tt = ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))` THEN
  ABBREV_TAC `ku = ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)` THEN
  SUBGOAL_THEN `ku IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [EXPAND_TAC "ku" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`]
    EC_COV_FORMAL) THEN
  ASM_REWRITE_TAC[GSYM ec_generic] THEN
  CONV_TAC(DEPTH_CONV INT_LT_CONV) THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:ecL` (X_CHOOSE_THEN `y2:ecL`
   (CONJUNCTS_THEN2 (LABEL_TAC "e2") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1")))))))) THEN
  SUBGOAL_THEN `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x2,y2))`
  ASSUME_TAC THENL
   [USE_THEN "e2" (SUBST1_TAC o SYM) THEN
    USE_THEN "homF" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `x2:ecL`; `y2:ecL`]
    EC_COV_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:ecL` (X_CHOOSE_THEN `y3:ecL`
   (CONJUNCTS_THEN2 (LABEL_TAC "e3") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c2")))))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x2:ecL`; `y2:ecL`] EC_FORMAL_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "gen" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `-- &1:int`; `tr:int`;
                 `x3:ecL`; `y3:ecL`] EC_AUT_COMBINATION_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "c3") THEN
  ABBREV_TAC
   `ww = ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
          (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) (-- &1))
          (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_of_int (ec_ffield(f,a1,a2,a3,a4,a6)) tr) ku)` THEN
  SUBGOAL_THEN `ww IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [EXPAND_TAC "ww" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x3 y3 IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x2 y2 IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) ku ku IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) ku tt IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x2 y2)
      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) ku tt) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x3 y3)
      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) ku ku) tt) =
    ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
    &2 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
           (ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
              (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x3 y3)
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) ku ku) tt))`
  (LABEL_TAC "c4") THENL
   [MP_TAC(ISPECL
     [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x3 y3`;
      `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x2 y2`;
      `ku:ecL`; `ku:ecL`; `tt:ecL`] EC_AUT_ZPOW_FORMAL_ID) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VIN_FORD_GE_ADD THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV; RING_SUB; RING_MUL] THEN
    CONJ_TAC THENL
     [USE_THEN "c2" MP_TAC THEN
      MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= n2` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
      EXPAND_TAC "ku" THEN MATCH_MP_TAC EC_FORD_GE_CMUL THEN
      ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV; RING_SUB; RING_MUL] THEN
      USE_THEN "c1" MP_TAC THEN
      MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) ww
         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) ku ku)) tt =
    ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
    &2 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
           (ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
              (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) ww
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) ku ku)) tt)`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x3 y3`;
      `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) ku ku`;
      `ww:ecL`; `tt:ecL`] EC_AUT_TANGENT_ID1) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_DIV; RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC EC_FORD_GE_SUB THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) ww
      (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) ku ku) =
    ec_fpoly(f,a1,a2,a3,a4,a6)
     (poly_const f
       (ring_sub f
         (ring_add f (ring_of_int f (-- &1))
                     (ring_mul f (ring_of_int f tr) u))
         (ring_mul f u u)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`]
      RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`]
      RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT; RING_MUL; RING_ADD];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = ring_sub f
         (ring_add f (ring_of_int f (-- &1)) (ring_mul f (ring_of_int f tr) u))
         (ring_mul f u u):A` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_OF_INT];
    ALL_TAC] THEN
  ASM_CASES_TAC `w:A = ring_0 f` THENL
   [DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `u:A`; `ring_of_int f tr:A`]
      EC_AUT_TANGENT_ID2) THEN
    ASM_SIMP_TAC[RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `w:A = ring_0 f` THEN EXPAND_TAC "w" THEN
    REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_1] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_NEG_0];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `w:A` o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `w:A`] EC_FORD_CONST) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f w)`;
                 `tt:ecL`] EC_FORD_MUL) THEN
  ASM_SIMP_TAC[CONJUNCT1 ec_curve] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  CONV_TAC(DEPTH_CONV(INT_ADD_CONV ORELSEC INT_LE_CONV)) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pullback by b = [m] + [n] c keeps orders: ord_p (z o b) = ord_(b p) z *)
(* when m^2 + tr m n + n^2 is not 0 in the ground field.                     *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_NORM_ID = prove
 (`!K mm nn tt u:A.
        mm IN ring_carrier K /\ nn IN ring_carrier K /\
        tt IN ring_carrier K /\ u IN ring_carrier K
        ==> ring_add K (ring_mul K mm mm)
              (ring_add K (ring_mul K tt (ring_mul K mm nn))
                          (ring_mul K nn nn)) =
            ring_add K
              (ring_mul K (ring_add K mm (ring_mul K nn u))
                 (ring_add K mm (ring_mul K nn (ring_sub K tt u))))
              (ring_mul K (ring_mul K nn nn)
                 (ring_add K
                    (ring_sub K (ring_pow K u 2) (ring_mul K tt u))
                    (ring_1 K)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_AUT_NORM_ZERO = prove
 (`!K mm nn tt u:A.
        mm IN ring_carrier K /\ nn IN ring_carrier K /\
        tt IN ring_carrier K /\ u IN ring_carrier K /\
        ring_add K (ring_sub K (ring_pow K u 2) (ring_mul K tt u))
                   (ring_1 K) = ring_0 K /\
        ring_add K mm (ring_mul K nn u) = ring_0 K
        ==> ring_add K (ring_mul K mm mm)
              (ring_add K (ring_mul K tt (ring_mul K mm nn))
                          (ring_mul K nn nn)) = ring_0 K`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `mm:A`; `nn:A`; `tt:A`; `u:A`]
    EC_AUT_NORM_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN RING_TAC);;

let EC_AUT_COMBINATION_PULL_ORD = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 u r s t (tr:int) (m:int) (n:int) x y.
      algebraically_closed_field k /\
      a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
      a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
      ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
      (u,r,s,t) IN ec_aut (k,a1,a2,a3,a4,a6) /\
      (!P. P IN ec_points (k,a1,a2,a3,a4,a6)
           ==> ec_add (k,a1,a2,a3,a4,a6)
                 (ec_cov_point k (u,r,s,t) (ec_cov_point k (u,r,s,t) P)) P =
               group_zpow (ec_group (k,a1,a2,a3,a4,a6))
                 (ec_cov_point k (u,r,s,t) P) tr) /\
      ~(ring_of_int k (m * m + tr * m * n + n * n) = ring_0 k) /\
      group_mul (ec_group(ec_fcurve(k,a1,a2,a3,a4,a6)))
        (group_zpow (ec_group(ec_fcurve(k,a1,a2,a3,a4,a6)))
           (ec_generic(k,a1,a2,a3,a4,a6)) m)
        (group_zpow (ec_group(ec_fcurve(k,a1,a2,a3,a4,a6)))
           (ec_cov_point (ec_ffield(k,a1,a2,a3,a4,a6))
              (ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k u),
               ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k r),
               ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k s),
               ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k t))
              (ec_generic(k,a1,a2,a3,a4,a6))) n) = SOME(x,y)
      ==> ring_monomorphism(ec_ffield(k,a1,a2,a3,a4,a6),
                            ec_ffield(k,a1,a2,a3,a4,a6))
                           (ec_fsubst(k,a1,a2,a3,a4,a6) (x,y)) /\
          (!c. c IN ring_carrier k
               ==> ec_fsubst(k,a1,a2,a3,a4,a6) (x,y)
                     (ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k c)) =
                   ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k c)) /\
          (!p z. ec_curve(k,a1,a2,a3,a4,a6) p /\
                 z IN ring_carrier(ec_ffield(k,a1,a2,a3,a4,a6)) /\
                 ~(z = ring_0(ec_ffield(k,a1,a2,a3,a4,a6)))
                 ==> ec_ford(k,a1,a2,a3,a4,a6) p
                       (ec_fsubst(k,a1,a2,a3,a4,a6) (x,y) z) =
                     ec_ford(k,a1,a2,a3,a4,a6)
                       (ec_add (k,a1,a2,a3,a4,a6)
                          (group_zpow (ec_group (k,a1,a2,a3,a4,a6)) p m)
                          (group_zpow (ec_group (k,a1,a2,a3,a4,a6))
                             (ec_cov_point k (u,r,s,t) p) n)) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `tr:int`]
    EC_AUT_TANGENT_CHAR_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A,r:A,s:A,t:A) IN ec_aut(k,a1,a2,a3,a4,a6)` THEN
    REWRITE_TAC[IN_EC_AUT; IN_EC_COVS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_add k (ring_of_int k m) (ring_mul k (ring_of_int k n) u) =
      ring_0 k:A)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_of_int k (m * m + tr * m * n + n * n) = ring_0 k:A)` THEN
    REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL] THEN
    MATCH_MP_TAC EC_AUT_NORM_ZERO THEN EXISTS_TAC `u:A` THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `m:int`; `n:int`;
                 `x:ecL`; `y:ecL`] EC_AUT_COMBINATION_SUBST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `z:ecL`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(last(CONJUNCTS th))]) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    DVB_EC_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_POINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `m:int`; `n:int`;
                 `x:ecL`; `y:ecL`; `p:(A#A)option`; `z:ecL`]
    EC_AUT_COMBINATION_TRANS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `q = group_mul (ec_group(k:A ring,a1,a2,a3,a4,a6))
          (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) p m)
          (group_zpow (ec_group(k,a1,a2,a3,a4,a6))
             (ec_cov_point k (u,r,s,t) p) n)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ec_curve(k:A ring,a1,a2,a3,a4,a6) q` ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_group(k:A ring,a1,a2,a3,a4,a6)` GROUP_MUL) THEN
    MP_TAC(ISPEC `ec_group(k:A ring,a1,a2,a3,a4,a6)` GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN EXPAND_TAC "q" THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fsubst(k,a1,a2,a3,a4,a6) (x,y) z IN
    ring_carrier(ec_ffield(k:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(k:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `p:(A#A)option`;
                 `ec_fsubst(k:A ring,a1,a2,a3,a4,a6) (x,y) z`]
    EC_FORD_TRANS) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 ec_add] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> t = `q:(A#A)option`)) (rand(concl th)) &&
    fst(strip_comb(lhand(concl th))) =
    fst(strip_comb `ec_ftrans(k:A ring,a1,a2,a3,a4,a6) p z`))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_ftrans(k,a1,a2,a3,a4,a6) q z IN
    ring_carrier(ec_ffield(k:A ring,a1,a2,a3,a4,a6)) /\
    ~(ec_ftrans(k,a1,a2,a3,a4,a6) q z =
      ring_0(ec_ffield(k:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_ffield(k:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ffield(k:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ftrans(k:A ring,a1,a2,a3,a4,a6) q`;
                   `z:ecL`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(k:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `q:(A#A)option`; `z:ecL`]
    EC_FORD_TRANS) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 ec_add]);;

(* ------------------------------------------------------------------------- *)
(* The height of a rational function is unchanged by an affine map with      *)
(* constant coefficients, in particular by the change of the coordinate x    *)
(* in a change of variables.                                                 *)
(* ------------------------------------------------------------------------- *)

let POLY_DEG_AFFINE_LE = prove
 (`!(f:A ring) c d a b n.
        c IN ring_carrier f /\ d IN ring_carrier f /\
        a IN ring_carrier(poly_ring f (:1)) /\
        b IN ring_carrier(poly_ring f (:1)) /\
        poly_deg f a <= n /\ poly_deg f b <= n
        ==> poly_deg f
              (ring_add (poly_ring f (:1))
                 (ring_mul (poly_ring f (:1)) (poly_const f c) a)
                 (ring_mul (poly_ring f (:1)) (poly_const f d) b)) <= n`,
  REWRITE_TAC[IN_POLY_RING_UNIV; POLY_RING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `poly_const (f:A ring) c:(1->num)->A`;
                 `a:(1->num)->A`] POLY_DEG_MUL_LE) THEN
  MP_TAC(ISPECL [`f:A ring`; `poly_const (f:A ring) d:(1->num)->A`;
                 `b:(1->num)->A`] POLY_DEG_MUL_LE) THEN
  MP_TAC(ISPECL [`f:A ring`;
                 `poly_mul f (poly_const (f:A ring) c) a:(1->num)->A`;
                 `poly_mul f (poly_const (f:A ring) d) b:(1->num)->A`]
    POLY_DEG_ADD_LE) THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST; POLY_DEG_CONST;
               ADD_CLAUSES] THEN
  UNDISCH_TAC `poly_deg f (a:(1->num)->A) <= n` THEN
  UNDISCH_TAC `poly_deg f (b:(1->num)->A) <= n` THEN ARITH_TAC);;

let RATFUN_HEIGHT_AFFINE_LE = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) c d z w.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ratfun f l iota z /\
        w = ring_add l (ring_mul l (iota(poly_const f c)) z)
                       (iota(poly_const f d))
        ==> ratfun f l iota w /\
            ratfun_height f l iota w <= ratfun_height f l iota z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `ratfun (f:A ring) (l:B ring) iota z` THEN
    REWRITE_TAC[ratfun] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `z:B`]
    RATFUN_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:(1->num)->A`; `b:(1->num)->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `z:B`;
                 `a:(1->num)->A`; `b:(1->num)->A`] RATFUN_HEIGHT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_coprime]) THEN
  SUBGOAL_THEN
   `(iota:((1->num)->A)->B) (poly_const f c) IN ring_carrier l /\
    iota (poly_const f d) IN ring_carrier l /\
    iota a IN ring_carrier l /\ iota b IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN ASM_REWRITE_TAC[POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (poly_ring f (:1))
      (ring_mul (poly_ring f (:1)) (poly_const (f:A ring) c) a)
      (ring_mul (poly_ring f (:1)) (poly_const f d) b) IN
    ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_REWRITE_TAC[POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:((1->num)->A)->B)
      (ring_add (poly_ring f (:1))
         (ring_mul (poly_ring f (:1)) (poly_const f c) a)
         (ring_mul (poly_ring f (:1)) (poly_const f d) b)) =
    ring_mul l
      (ring_add l (ring_mul l (iota(poly_const f c)) z)
                  (iota(poly_const f d)))
      (iota b)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   RING_MUL; POLY_CONST]) THEN
    UNDISCH_THEN `ring_mul l z ((iota:((1->num)->A)->B) b) = iota a`
     (SUBST1_TAC o SYM) THEN
    RING_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ratfun] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_MUL];
      MAP_EVERY EXISTS_TAC
       [`ring_add (poly_ring f (:1))
           (ring_mul (poly_ring f (:1)) (poly_const (f:A ring) c) a)
           (ring_mul (poly_ring f (:1)) (poly_const f d) b)`;
        `b:(1->num)->A`] THEN
      ASM_REWRITE_TAC[]];
    GEN_REWRITE_TAC LAND_CONV [ratfun_height] THEN
    MATCH_MP_TAC MINIMAL_UBOUND THEN BETA_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add (poly_ring f (:1))
         (ring_mul (poly_ring f (:1)) (poly_const (f:A ring) c) a)
         (ring_mul (poly_ring f (:1)) (poly_const f d) b)`;
      `b:(1->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC POLY_DEG_AFFINE_LE THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ARITH_TAC]]);;

let EC_COV_X_FIELD_ID = prove
 (`!f z r u:A.
        field f /\ z IN ring_carrier f /\ r IN ring_carrier f /\
        u IN ring_carrier f /\ ~(u = ring_0 f)
        ==> ring_div f (ring_sub f z r) (ring_pow f u 2) =
            ring_add f (ring_mul f (ring_inv f (ring_pow f u 2)) z)
              (ring_neg f (ring_mul f (ring_inv f (ring_pow f u 2)) r)) /\
            z = ring_add f
                  (ring_mul f (ring_pow f u 2)
                     (ring_div f (ring_sub f z r) (ring_pow f u 2))) r`,
  FIELD_TAC);;

let EC_COV_X_AFFINE = prove
 (`!(f:A ring) (l:B ring) (h:A->B) u r z.
        field f /\ field l /\ ring_monomorphism(f,l) h /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\ r IN ring_carrier f /\
        z IN ring_carrier l
        ==> ring_div l (ring_sub l z (h r)) (ring_pow l (h u) 2) =
            ring_add l (ring_mul l (h(ring_inv f (ring_pow f u 2))) z)
                       (h(ring_neg f
                            (ring_mul f (ring_inv f (ring_pow f u 2)) r))) /\
            z = ring_add l
                  (ring_mul l (h(ring_pow f u 2))
                     (ring_div l (ring_sub l z (h r)) (ring_pow l (h u) 2)))
                  (h r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) u IN ring_carrier l /\ h r IN ring_carrier l /\
    ~(h u = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(f:A ring)`)
    (ASSUME `ring_homomorphism(f,l) (h:A->B)`))) THEN
  MATCH_MP_TAC EC_COV_X_FIELD_ID THEN ASM_REWRITE_TAC[]);;

let RATFUN_HEIGHT_COV = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) u r z.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\ r IN ring_carrier f /\
        ratfun f l iota z
        ==> ratfun f l iota
              (ring_div l (ring_sub l z (iota(poly_const f r)))
                          (ring_pow l (iota(poly_const f u)) 2)) /\
            ratfun_height f l iota
              (ring_div l (ring_sub l z (iota(poly_const f r)))
                          (ring_pow l (iota(poly_const f u)) 2)) =
            ratfun_height f l iota z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `ratfun (f:A ring) (l:B ring) iota z` THEN
    REWRITE_TAC[ratfun] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(f,l) (\c. (iota:((1->num)->A)->B) (poly_const f c))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `poly_ring (f:A ring) (:1)`; `l:B ring`;
                   `poly_const (f:A ring):A->(1->num)->A`;
                   `iota:((1->num)->A)->B`] RING_MONOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[RING_MONOMORPHISM_POLY_CONST; o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`;
                 `\c. (iota:((1->num)->A)->B) (poly_const f c)`;
                 `u:A`; `r:A`; `z:B`] EC_COV_X_AFFINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`;
      `ring_inv f (ring_pow f u 2):A`;
      `ring_neg f (ring_mul f (ring_inv f (ring_pow f u 2)) r):A`;
      `z:B`;
      `ring_div l (ring_sub l z ((iota:((1->num)->A)->B) (poly_const f r)))
                  (ring_pow l (iota(poly_const f u)) 2)`]
     RATFUN_HEIGHT_AFFINE_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [RING_CARRIER_TAC; RING_CARRIER_TAC; ACCEPT_TAC(CONJUNCT1 th)];
      ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`;
      `ring_pow f u 2:A`; `r:A`;
      `ring_div l (ring_sub l z ((iota:((1->num)->A)->B) (poly_const f r)))
                  (ring_pow l (iota(poly_const f u)) 2)`;
      `z:B`]
     RATFUN_HEIGHT_AFFINE_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [RING_CARRIER_TAC; ACCEPT_TAC(CONJUNCT2 th)];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[GSYM LE_ANTISYM]));;

(* ------------------------------------------------------------------------- *)
(* The point c(xi) is an endomorphism of degree 1: it is odd, composition    *)
(* with it is the map c itself, and c keeps degrees.                         *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_FODD = prove
 (`!f a1 a2 a3 a4 a6:A u r s t z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ec_fodd(f,a1,a2,a3,a4,a6) z
        ==> ec_fodd(f,a1,a2,a3,a4,a6)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_fodd] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FPOINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FCURVE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(z:(ecL#ecL)option) IN
                 group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `ec_fconj(f:A ring,a1,a2,a3,a4,a6)`; `z:(ecL#ecL)option`]
    EC_AUT_MAP_COMMUTE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[POLY_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[]);;

let EC_AUT_FDEG = prove
 (`!f a1 a2 a3 a4 a6:A u r s t z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ec_rational f (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6)) z
        ==> ec_fdeg(f,a1,a2,a3,a4,a6)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) z) =
            ec_fdeg(f,a1,a2,a3,a4,a6) z`,
  REPLICATE_TAC 10 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point; ec_fdeg;
              ec_height; ec_rational] THEN
  X_GEN_TAC `x:ecL` THEN
  REWRITE_TAC[IN_EC_AUT; IN_EC_COVS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
                 `u:A`; `r:A`; `x:ecL`] RATFUN_HEIGHT_COV) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let EC_AUT_FCOMP = prove
 (`!f a1 a2 a3 a4 a6:A u r s t w.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ec_fodd(f,a1,a2,a3,a4,a6) w /\
        ~(ec_fdeg(f,a1,a2,a3,a4,a6) w = 0)
        ==> ec_fcomp(f,a1,a2,a3,a4,a6)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_generic(f,a1,a2,a3,a4,a6))) w =
            ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `w:(ecL#ecL)option`]
    EC_HEIGHT_POS) THEN
  ASM_REWRITE_TAC[GSYM ec_fdeg; ARITH_RULE `1 <= n <=> ~(n = 0)`;
                  LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:ecL`; `y:ecL`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_FODD_SUBST_RING) THEN
  ASM_REWRITE_TAC[GSYM ec_fdeg; ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] ECFCOMPOSE_ODD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_FSUBST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_fcomp] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y)`;
                 `ec_generic(f:A ring,a1,a2,a3,a4,a6)`]
    EC_AUT_MAP_COMMUTE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

let EC_AUT_FENDO = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 u r s t.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        (u,r,s,t) IN ec_aut (k,a1,a2,a3,a4,a6)
        ==> ec_fendo (k,a1,a2,a3,a4,a6)
              (ec_cov_point (ec_ffield(k,a1,a2,a3,a4,a6))
                 (ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k u),
                  ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k r),
                  ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k s),
                  ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k t))
                 (ec_generic(k,a1,a2,a3,a4,a6))) /\
            ec_fdeg (k,a1,a2,a3,a4,a6)
              (ec_cov_point (ec_ffield(k,a1,a2,a3,a4,a6))
                 (ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k u),
                  ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k r),
                  ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k s),
                  ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k t))
                 (ec_generic(k,a1,a2,a3,a4,a6))) = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FODD_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fodd (k,a1,a2,a3,a4,a6)
      (ec_cov_point (ec_ffield(k:A ring,a1,a2,a3,a4,a6))
         (ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k u),
          ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k r),
          ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k s),
          ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k t))
         (ec_generic(k,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_AUT_FODD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ec_fendo] THEN
    MAP_EVERY X_GEN_TAC [`q:(ecL#ecL)option`; `w:(ecL#ecL)option`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`;
                   `group_mul (ec_group(ec_fcurve(k:A ring,a1,a2,a3,a4,a6)))
                              q w`] EC_AUT_FCOMP) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`; `q:(ecL#ecL)option`]
      EC_AUT_FCOMP) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`; `w:(ecL#ecL)option`]
      EC_AUT_FCOMP) THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FPOINT_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_fodd]) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`;
                   `ec_generic(k:A ring,a1,a2,a3,a4,a6)`] EC_AUT_FDEG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_FODD_RATIONAL THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC EC_FDEG_GENERIC THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The functions 1, x, y are linearly independent over the constants. So     *)
(* an automorphism c with c(xi) = (x, e y + m x + n) is the change of        *)
(* variables (e,0,-m e,-n e); in particular c is the identity if c(xi) = xi  *)
(* and the negation if c(xi) = -xi.                                          *)
(* ------------------------------------------------------------------------- *)

let POLY_LINEAR_EQ_0 = prove
 (`!(f:A ring) b d.
        field f /\ b IN ring_carrier f /\ d IN ring_carrier f /\
        ring_add (poly_ring f (:1))
          (ring_mul (poly_ring f (:1)) (poly_const f b) (poly_var f one))
          (poly_const f d) = poly_0 f
        ==> b = ring_0 f /\ d = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_deg f
       (ring_mul (poly_ring f (:1)) (poly_const (f:A ring) b)
                 (poly_var f one)) = 1`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_DEG_CONST_MUL; POLY_VAR_UNIV; POLY_DEG_VAR;
                   FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`f:A ring`;
      `ring_mul (poly_ring f (:1)) (poly_const (f:A ring) b)
                (poly_var f one)`;
      `poly_const (f:A ring) d:(1->num)->A`] POLY_DEG_RING_ADD) THEN
    ASM_SIMP_TAC[RING_MUL; POLY_CONST; POLY_VAR_UNIV; POLY_DEG_CONST;
                 POLY_DEG_0; ARITH_EQ] THEN
    ARITH_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
                  (ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST);
                 RING_MUL_LZERO; POLY_VAR_UNIV; RING_ADD_LZERO; POLY_CONST;
                 POLY_CONST_EQ_0]]);;

let EC_GENERIC_LINEAR_INDEPENDENT = prove
 (`!f a1 a2 a3 a4 a6:A a b d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ d IN ring_carrier f /\
        ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
          (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))
             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
          (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d))) =
        ring_0(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> a = ring_0 f /\ b = ring_0 f /\ d = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th ->
      rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1)) (poly_const (f:A ring) b) (poly_var f one) IN
    ring_carrier(poly_ring f (:1)) /\
    ring_add (poly_ring f (:1))
      (ring_mul (poly_ring f (:1)) (poly_const (f:A ring) b) (poly_var f one))
      (poly_const f d) IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL; POLY_CONST; POLY_VAR_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      ECFTRANS_KAPPA) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      ECFCOMPOSE_GENERIC) THEN
    ASM_REWRITE_TAC[ec_fcurve; ec_curve] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ring_add (poly_ring f (:1))
      (ring_mul (poly_ring f (:1)) (poly_const (f:A ring) b) (poly_var f one))
      (poly_const f d)`;
    `poly_const (f:A ring) a:(1->num)->A`] EC_FEMBED_PAIR) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ring_add (poly_ring f (:1))
      (ring_mul (poly_ring f (:1)) (poly_const (f:A ring) b) (poly_var f one))
      (poly_const f d),
     poly_const (f:A ring) a:(1->num)->A`] EC_FEMBED_NONZERO) THEN
  ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER; LRE_COORD_ZERO; POLY_CONST;
               POLY_CONST_EQ_0] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT
   `(h2 ==> e0) /\ (pz ==> bz /\ dz)
    ==> (e0 <=> pz /\ az) ==> h2 ==> az /\ bz /\ dz`) THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   POLY_CONST; POLY_VAR_UNIV]) THEN
    SUBGOAL_THEN
     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_var f one) =
      ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)`
    SUBST1_TAC THENL [REWRITE_TAC[ec_fpoly; ec_X]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`)) THEN
    MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
    DISCH_TAC THEN MATCH_MP_TAC POLY_LINEAR_EQ_0 THEN ASM_REWRITE_TAC[]]);;

let EC_COV_GENERIC_FIELD_ID = prove
 (`!f u r s t x y e m n:A.
        field f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\ s IN ring_carrier f /\
        t IN ring_carrier f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        e IN ring_carrier f /\ m IN ring_carrier f /\ n IN ring_carrier f /\
        ~(u = ring_0 f) /\
        ring_div f (ring_sub f x r) (ring_pow f u 2) = x /\
        ring_div f
          (ring_sub f (ring_sub f y (ring_mul f s (ring_sub f x r))) t)
          (ring_pow f u 3) =
        ring_add f (ring_mul f e y) (ring_add f (ring_mul f m x) n)
        ==> ring_add f (ring_mul f (ring_0 f) y)
              (ring_add f
                 (ring_mul f (ring_sub f (ring_1 f) (ring_pow f u 2)) x)
                 (ring_neg f r)) = ring_0 f /\
            ring_add f
              (ring_mul f
                 (ring_sub f (ring_1 f) (ring_mul f e (ring_pow f u 3))) y)
              (ring_add f
                 (ring_mul f
                    (ring_neg f
                       (ring_add f s (ring_mul f m (ring_pow f u 3))))
                    x)
                 (ring_sub f (ring_mul f s r)
                    (ring_add f t (ring_mul f n (ring_pow f u 3))))) =
            ring_0 f`,
  FIELD_TAC);;

let EC_AUT_TUPLE_ID = prove
 (`!K u r s t e m n:A.
        u IN ring_carrier K /\ r IN ring_carrier K /\ s IN ring_carrier K /\
        t IN ring_carrier K /\ e IN ring_carrier K /\ m IN ring_carrier K /\
        n IN ring_carrier K /\
        ring_sub K (ring_1 K) (ring_pow K u 2) = ring_0 K /\
        ring_neg K r = ring_0 K /\
        ring_sub K (ring_1 K) (ring_mul K e (ring_pow K u 3)) = ring_0 K /\
        ring_neg K (ring_add K s (ring_mul K m (ring_pow K u 3))) =
        ring_0 K /\
        ring_sub K (ring_mul K s r)
                   (ring_add K t (ring_mul K n (ring_pow K u 3))) = ring_0 K
        ==> u = e /\ r = ring_0 K /\
            s = ring_neg K (ring_mul K m e) /\
            t = ring_neg K (ring_mul K n e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN RING_TAC);;

let EC_COV_POINT_LINEAR_FORM = prove
 (`!(f:A ring) (l:B ring) (h:A->B) u r s t e m n X Y.
        field f /\ field l /\ ring_monomorphism(f,l) h /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        e IN ring_carrier f /\ m IN ring_carrier f /\ n IN ring_carrier f /\
        X IN ring_carrier l /\ Y IN ring_carrier l /\
        (!a b d. a IN ring_carrier f /\ b IN ring_carrier f /\
                 d IN ring_carrier f /\
                 ring_add l (ring_mul l (h a) Y)
                            (ring_add l (ring_mul l (h b) X) (h d)) =
                 ring_0 l
                 ==> a = ring_0 f /\ b = ring_0 f /\ d = ring_0 f) /\
        ec_cov_point l (h u,h r,h s,h t) (SOME(X,Y)) =
        SOME(X,ring_add l (ring_mul l (h e) Y)
                          (ring_add l (ring_mul l (h m) X) (h n)))
        ==> u = e /\ r = ring_0 f /\
            s = ring_neg f (ring_mul f m e) /\
            t = ring_neg f (ring_mul f n e)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_X_ASSUM(LABEL_TAC "ind" o check (is_forall o concl)) THEN
  SUBGOAL_THEN
   `(h:A->B) u IN ring_carrier l /\ h r IN ring_carrier l /\
    h s IN ring_carrier l /\ h t IN ring_carrier l /\
    h e IN ring_carrier l /\ h m IN ring_carrier l /\
    h n IN ring_carrier l /\ ~(h u = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    ((MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `f:A ring` THEN ASM_REWRITE_TAC[]) ORELSE
     (MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `h:A->B`; `u:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (f:A ring) (ring_1 f) (ring_pow f u 2) IN ring_carrier f /\
    ring_neg f r IN ring_carrier f /\
    ring_sub f (ring_1 f) (ring_mul f e (ring_pow f u 3)) IN
    ring_carrier f /\
    ring_neg f (ring_add f s (ring_mul f m (ring_pow f u 3))) IN
    ring_carrier f /\
    ring_sub f (ring_mul f s r)
               (ring_add f t (ring_mul f n (ring_pow f u 3))) IN
    ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(h:A->B) u`; `(h:A->B) r`; `(h:A->B) s`; `(h:A->B) t`;
    `X:B`; `Y:B`; `(h:A->B) e`; `(h:A->B) m`; `(h:A->B) n`]
   EC_COV_GENERIC_FIELD_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eqA") (LABEL_TAC "eqB")) THEN
  USE_THEN "ind" (MP_TAC o SPECL
   [`ring_0 f:A`; `ring_sub f (ring_1 f) (ring_pow f u 2):A`;
    `ring_neg f r:A`]) THEN
  USE_THEN "ind" (MP_TAC o SPECL
   [`ring_sub f (ring_1 f) (ring_mul f e (ring_pow f u 3)):A`;
    `ring_neg f (ring_add f s (ring_mul f m (ring_pow f u 3))):A`;
    `ring_sub f (ring_mul f s r)
               (ring_add f t (ring_mul f n (ring_pow f u 3))):A`]) THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(f:A ring)`)
    (ASSUME `ring_homomorphism(f,l) (h:A->B)`))) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_AUT_TUPLE_ID THEN ASM_REWRITE_TAC[]);;

let EC_AUT_GENERIC_FIXED = prove
 (`!f a1 a2 a3 a4 a6:A u r s t e m n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_covs f /\
        e IN ring_carrier f /\ m IN ring_carrier f /\ n IN ring_carrier f /\
        ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
          (ec_generic(f,a1,a2,a3,a4,a6)) =
        SOME(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f),
             ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f e))
                  (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f m))
                     (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f n))))
        ==> u = e /\ r = ring_0 f /\
            s = ring_neg f (ring_mul f m e) /\
            t = ring_neg f (ring_mul f n e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_COVS; ec_generic] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      ECFCOMPOSE_GENERIC) THEN
    ASM_REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `u:A`; `r:A`; `s:A`; `t:A`; `e:A`; `m:A`; `n:A`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`]
   EC_COV_POINT_LINEAR_FORM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `d:A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_GENERIC_LINEAR_INDEPENDENT THEN
  MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The identity and the negation as changes of variables over the function   *)
(* field, and their traces 2 and -2.                                         *)
(* ------------------------------------------------------------------------- *)

let EC_COV_POINT_ID_TUPLE = prove
 (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f (ring_1 f,ring_0 f,ring_0 f,ring_0 f)
                         (SOME(x,y)) = SOME(x,y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN FIELD_TAC);;

let EC_COV_POINT_ID_NEG_IMAGE = prove
 (`!(f:A ring) (l:B ring) (h:A->B) a1 a3 X Y.
        field f /\ field l /\ ring_homomorphism(f,l) h /\
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        X IN ring_carrier l /\ Y IN ring_carrier l
        ==> ec_cov_point l (h(ring_1 f),h(ring_0 f),h(ring_0 f),h(ring_0 f))
                         (SOME(X,Y)) = SOME(X,Y) /\
            ec_cov_point l
              (h(ring_neg f (ring_1 f)),h(ring_0 f),h(ring_neg f a1),
               h(ring_neg f a3)) (SOME(X,Y)) =
            SOME(X,ring_neg l
                    (ring_add l Y
                       (ring_add l (ring_mul l (h a1) X) (h a3)))) /\
            ring_add l (ring_mul l (h(ring_1 f)) Y)
              (ring_add l (ring_mul l (h(ring_0 f)) X) (h(ring_0 f))) = Y /\
            ring_add l (ring_mul l (h(ring_neg f (ring_1 f))) Y)
              (ring_add l (ring_mul l (h(ring_neg f a1)) X)
                          (h(ring_neg f a3))) =
            ring_neg l
              (ring_add l Y (ring_add l (ring_mul l (h a1) X) (h a3)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a1 IN ring_carrier l /\ h a3 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `f:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(f:A ring)`)
    (ASSUME `ring_homomorphism(f,l) (h:A->B)`))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EC_COV_POINT_ID_TUPLE THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a1`; `(h:A->B) a3`;
      `(h:A->B) a1`; `(h:A->B) a1`; `X:B`; `Y:B`] EC_NEG_AS_COV) THEN
    ASM_REWRITE_TAC[ec_neg];
    RING_TAC;
    RING_TAC]);;

let EC_AUT_TRACE_ID_NEG = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_ftrace(f,a1,a2,a3,a4,a6)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_1 f)),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_0 f)),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_0 f)),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_0 f)))
                (ec_generic(f,a1,a2,a3,a4,a6))) = &2 /\
            ec_ftrace(f,a1,a2,a3,a4,a6)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6)
                   (poly_const f (ring_neg f (ring_1 f))),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_0 f)),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_neg f a1)),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_neg f a3)))
                (ec_generic(f,a1,a2,a3,a4,a6))) = -- &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      ECFCOMPOSE_GENERIC) THEN
    ASM_REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
      (ec_generic(f,a1,a2,a3,a4,a6)) (&1) =
    SOME(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f),
         ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) /\
    group_zpow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
      (ec_generic(f,a1,a2,a3,a4,a6)) (-- &1) =
    SOME(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f),
         ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
           (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FCURVE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_generic(f:A ring,a1,a2,a3,a4,a6) IN
      group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_GENERIC_ODD) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_1; GROUP_ZPOW_POW; GROUP_POW_1] THEN
    REWRITE_TAC[ec_generic; ec_fcurve; ec_neg];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `a1:A`; `a3:A`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`]
   EC_COV_POINT_ID_NEG_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[ec_generic; CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `&1:int`] EC_FDEG_GENERIC_ZPOW) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `-- &1:int`] EC_FDEG_GENERIC_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A relation c(c xi) = [a] c(xi) + [b] xi at the generic point holds at     *)
(* every point of E.                                                         *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_GROUP_CANCEL2 = prove
 (`!G (a:A) p.
        a IN group_carrier G /\ p IN group_carrier G
        ==> group_mul G (group_mul G a (group_zpow G p (-- &1))) p = a`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_POW; GROUP_POW_1; GSYM GROUP_MUL_ASSOC; GROUP_INV;
               GROUP_MUL_LINV; GROUP_MUL_RID]);;

let EC_AUT_GROUP_ZPOW_EQ = prove
 (`!G (a:A) b.
        a IN group_carrier G /\ b IN group_carrier G /\
        group_mul G (group_zpow G a (&1)) (group_zpow G b (-- &1)) =
        group_id G
        ==> a = b`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x:A. group_mul G x b`) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_1; EC_AUT_GROUP_CANCEL2; GROUP_MUL_LID]);;

let EC_AUT_GROUP_ZPOW_EQ_INV = prove
 (`!G (a:A) b.
        a IN group_carrier G /\ b IN group_carrier G /\
        group_mul G (group_zpow G a (&1)) (group_zpow G b (&1)) = group_id G
        ==> a = group_inv G b`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x:A. group_mul G x (group_inv G b)`) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_1; GSYM GROUP_MUL_ASSOC; GROUP_INV;
               GROUP_MUL_RINV; GROUP_MUL_RID; GROUP_MUL_LID]);;

let EC_AUT_SPEC_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A u r s t a b.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
          (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
            (ec_generic(f,a1,a2,a3,a4,a6))) =
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
               (ec_generic(f,a1,a2,a3,a4,a6))) a)
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_generic(f,a1,a2,a3,a4,a6)) b)
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                    ~(ec_cov_point f (u,r,s,t)
                        (ec_cov_point f (u,r,s,t) (SOME(x,y))) =
                      group_mul (ec_group(f,a1,a2,a3,a4,a6))
                        (group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                           (ec_cov_point f (u,r,s,t) (SOME(x,y))) a)
                        (group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                           (SOME(x,y)) b))}`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "rel") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_EC_COVS] o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "rel" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "rel") THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FPOINT_HOM) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; IN] THEN
  DISCH_THEN(LABEL_TAC "homF" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
            (ec_generic(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ec_fcurve; ec_generic; EC_GENERIC_POINT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
     (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
       (ec_generic(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [USE_THEN "homF" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
     (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
        (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
          (ec_generic(f,a1,a2,a3,a4,a6))) a) /\
    ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
     (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
        (ec_generic(f,a1,a2,a3,a4,a6)) b)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MP_TAC(ISPEC `ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`
      GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ec_cov_point (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
       (ec_generic(f,a1,a2,a3,a4,a6))`; `a:int`] FRB_FSPEC_ZPOW) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `b:int`] FRB_FSPEC_ZPOW) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `group_zpow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
        (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
          (ec_generic(f,a1,a2,a3,a4,a6))) a`;
    `group_zpow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
        (ec_generic(f,a1,a2,a3,a4,a6)) b`] EC_FSPEC_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FRB_FINITE_PAIR_MONO3 THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `x:A`; `y:A`] EC_AUT_FSPEC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBST1_TAC(SYM(el 3 (CONJUNCTS th))) THEN
    SUBST1_TAC(SYM(el 1 (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_FSPEC_GENERIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

let EC_AUT_SPEC_RELATION = prove
 (`!f a1 a2 a3 a4 a6:A u r s t a b.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
          (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
            (ec_generic(f,a1,a2,a3,a4,a6))) =
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
               (ec_generic(f,a1,a2,a3,a4,a6))) a)
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_generic(f,a1,a2,a3,a4,a6)) b)
        ==> !p. ec_curve(f,a1,a2,a3,a4,a6) p
                ==> ec_cov_point f (u,r,s,t) (ec_cov_point f (u,r,s,t) p) =
                    group_mul (ec_group(f,a1,a2,a3,a4,a6))
                      (group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                         (ec_cov_point f (u,r,s,t) p) a)
                      (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) p b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `a:int`; `b:int`]
    EC_AUT_SPEC_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_POINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_CURVE_INFINITE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(last(CONJUNCTS th))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cov_point (f:A ring) (u,r,s,t)`;
                 `a:int`; `b:int`] FRB_GROUP_REL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) && fst(dest_const(rator(concl th))) = "FINITE")) THEN
    MATCH_MP_TAC FRB_FINITE_OPTION THEN
    REWRITE_TAC[IN_ELIM_THM; IN] THEN MESON_TAC[];
    REWRITE_TAC[IN] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The characteristic equation of an automorphism c on the points:           *)
(* c^2 - t c + 1 = 0 with t^2 <= 4, where t = 2 only for the identity and    *)
(* t = -2 only for the negation.                                             *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_NEG_TUPLE_ID = prove
 (`!K a:A.
        a IN ring_carrier K
        ==> ring_neg K (ring_mul K (ring_neg K a) (ring_neg K (ring_1 K))) =
            ring_neg K a`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_AUT_CHAR_EQ = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 c.
      algebraically_closed_field k /\
      a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
      a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
      ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
      c IN ec_aut (k,a1,a2,a3,a4,a6)
      ==> ?t:int.
            t pow 2 <= &4 /\
            (!P. P IN ec_points (k,a1,a2,a3,a4,a6)
                 ==> ec_add (k,a1,a2,a3,a4,a6)
                       (ec_cov_point k c (ec_cov_point k c P)) P =
                     group_zpow (ec_group (k,a1,a2,a3,a4,a6))
                       (ec_cov_point k c P) t) /\
            (t = &2 <=> c = (ring_1 k,ring_0 k,ring_0 k,ring_0 k)) /\
            (t = -- &2 <=>
             c = (ring_neg k (ring_1 k),ring_0 k,ring_neg k a1,
                  ring_neg k a3))`,
  let cx =
   `ec_cov_point (ec_ffield(k:A ring,a1,a2,a3,a4,a6))
      (ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k u),
       ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k r),
       ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k s),
       ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k t))
      (ec_generic(k,a1,a2,a3,a4,a6))` in
  let tr = mk_comb(`ec_ftrace (k:A ring,a1,a2,a3,a4,a6)`,cx) in
  let wcx = vsubst [cx,`cx:(ecL#ecL)option`; tr,`tr:int`] in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `u:A`; `r:A`; `s:A`; `t:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FENDO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_fendo]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_fodd]) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FENDO_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_generic(k:A ring,a1,a2,a3,a4,a6) IN
    group_carrier(ec_group(ec_fcurve(k,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FODD_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN SIMP_TAC[ec_fodd];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_fembed(k,a1,a2,a3,a4,a6) (ec_X k) IN
    ring_carrier(ec_ffield(k:A ring,a1,a2,a3,a4,a6)) /\
    ec_fembed(k,a1,a2,a3,a4,a6) (ec_Y k) IN
    ring_carrier(ec_ffield(k,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      ECFCOMPOSE_GENERIC) THEN
    ASM_REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ec_ffield(k:A ring,a1,a2,a3,a4,a6)`;
    `\c. ec_fpoly(k:A ring,a1,a2,a3,a4,a6) (poly_const k c)`;
    `a1:A`; `a3:A`;
    `ec_fembed(k:A ring,a1,a2,a3,a4,a6) (ec_X k)`;
    `ec_fembed(k:A ring,a1,a2,a3,a4,a6) (ec_Y k)`]
   EC_COV_POINT_ID_NEG_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN ASSUME_TAC(el 3 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `group_inv (ec_group(ec_fcurve(k:A ring,a1,a2,a3,a4,a6)))
      (ec_generic(k,a1,a2,a3,a4,a6)) =
    SOME(ec_fembed(k,a1,a2,a3,a4,a6) (ec_X k),
         ring_neg (ec_ffield(k,a1,a2,a3,a4,a6))
           (ring_add (ec_ffield(k,a1,a2,a3,a4,a6))
              (ec_fembed(k,a1,a2,a3,a4,a6) (ec_Y k))
              (ring_add (ec_ffield(k,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(k,a1,a2,a3,a4,a6))
                    (ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k a1))
                    (ec_fembed(k,a1,a2,a3,a4,a6) (ec_X k)))
                 (ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k a3)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FCURVE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ec_generic; ec_fcurve; ec_neg];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_AUT_TRACE_ID_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; cx]
    EC_FENDO_CHAR_EQ) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; cx] EC_AUT_FCOMP) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "gen") THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; tr; `-- &1:int`]
    EC_AUT_SPEC_RELATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pt")] THEN
  EXISTS_TAC tr THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; cx]
      EC_FTRACE_BOUND) THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `P:(A#A)option`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
      FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[IN]);
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
      wcx `group_zpow (ec_group(k:A ring,a1,a2,a3,a4,a6))
             (ec_cov_point k (u,r,s,t) (P:(A#A)option)) tr`;
      `P:(A#A)option`] EC_AUT_GROUP_CANCEL2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
      `ec_cov_point (k:A ring) (u,r,s,t) (P:(A#A)option)`; tr]
     GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_POINT_HOM) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     cx; `&1:int`; `-- &1:int`] EC_FENDO_DEG_FORM) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
      REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        wcx `group_mul (ec_group(ec_fcurve(k:A ring,a1,a2,a3,a4,a6)))
               (group_zpow (ec_group(ec_fcurve(k,a1,a2,a3,a4,a6))) cx (&1))
               (group_zpow (ec_group(ec_fcurve(k,a1,a2,a3,a4,a6)))
                  (ec_generic(k,a1,a2,a3,a4,a6)) (-- &1))`]
       EC_FENDO_DEG) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`ec_group(ec_fcurve(k:A ring,a1,a2,a3,a4,a6))`; cx;
        `ec_generic(k:A ring,a1,a2,a3,a4,a6)`] EC_AUT_GROUP_ZPOW_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `u:A`; `r:A`; `s:A`; `t:A`;
                     `ring_1 k:A`; `ring_0 k:A`; `ring_0 k:A`]
        EC_AUT_GENERIC_FIXED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_1; RING_0; ec_generic]; ALL_TAC] THEN
      SIMP_TAC[PAIR_EQ; RING_MUL_LZERO; RING_1; RING_NEG_0];
      REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     cx; `&1:int`; `&1:int`] EC_FENDO_DEG_FORM) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
      REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        wcx `group_mul (ec_group(ec_fcurve(k:A ring,a1,a2,a3,a4,a6)))
               (group_zpow (ec_group(ec_fcurve(k,a1,a2,a3,a4,a6))) cx (&1))
               (group_zpow (ec_group(ec_fcurve(k,a1,a2,a3,a4,a6)))
                  (ec_generic(k,a1,a2,a3,a4,a6)) (&1))`]
       EC_FENDO_DEG) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`ec_group(ec_fcurve(k:A ring,a1,a2,a3,a4,a6))`; cx;
        `ec_generic(k:A ring,a1,a2,a3,a4,a6)`]
       EC_AUT_GROUP_ZPOW_EQ_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `u:A`; `r:A`; `s:A`; `t:A`;
                     `ring_neg k (ring_1 k):A`; `ring_neg k a1:A`;
                     `ring_neg k a3:A`]
        EC_AUT_GENERIC_FIXED) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[PAIR_EQ; EC_AUT_NEG_TUPLE_ID];
      REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The endomorphism b = [m] + [n] c of the group of points, the trace of c   *)
(* and the degree m^2 + tr m n + n^2 of the point [m] xi + [n] c(xi).        *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_GROUP_LINCOMB_HOM = prove
 (`!G (c:A->A) u v.
        abelian_group G /\ group_homomorphism(G,G) c
        ==> group_homomorphism(G,G)
              (\x. group_mul G (group_zpow G x u) (group_zpow G (c x) v))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (c:A->A) x IN group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW] THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[GROUP_ZPOW]);;

let EC_COV_INV_COV_POINT = prove
 (`!f u r s t x y:A.
        field f /\ u IN ring_carrier f /\ ~(u = ring_0 f) /\
        r IN ring_carrier f /\ s IN ring_carrier f /\ t IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f (ec_cov_inv f (u,r,s,t))
              (ec_cov_point f (u,r,s,t) (SOME(x,y))) = SOME(x,y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_cov_inv; ec_cov_point; option_INJ; PAIR_EQ] THEN FIELD_TAC);;

let EC_AUT_GROUP_TRACE_EQ = prove
 (`!G (x:A) c t t'.
        abelian_group G /\ x IN group_carrier G /\ c IN group_carrier G /\
        group_mul G (group_zpow G x (-- &1)) (group_zpow G c t) =
        group_mul G (group_zpow G c t') (group_zpow G x (-- &1))
        ==> group_zpow G c (t - t') = group_id G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_zpow G (c:A) t = group_zpow G c t'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `group_zpow G (c:A) t`;
                   `group_zpow G (c:A) t'`; `group_zpow G (x:A) (-- &1)`]
      GROUP_MUL_RCANCEL) THEN
    ASM_SIMP_TAC[GROUP_ZPOW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    ASM_SIMP_TAC[GROUP_ZPOW_SUB; group_div; GROUP_MUL_RINV; GROUP_ZPOW]]);;

let EC_AUT_FTRACE_UNIQUE = prove
 (`!f a1 a2 a3 a4 a6:A u r s t tr.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        (!P. P IN ec_points(f,a1,a2,a3,a4,a6)
             ==> ec_add (f,a1,a2,a3,a4,a6)
                   (ec_cov_point f (u,r,s,t) (ec_cov_point f (u,r,s,t) P))
                   P =
                 group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                   (ec_cov_point f (u,r,s,t) P) tr)
        ==> ec_ftrace(f,a1,a2,a3,a4,a6)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_generic(f,a1,a2,a3,a4,a6))) = tr`,
  let cx =
   `ec_cov_point (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
      (ec_generic(f,a1,a2,a3,a4,a6))` in
  let tr' = mk_comb(`ec_ftrace (f:A ring,a1,a2,a3,a4,a6)`,cx) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `tr:int`]
    EC_AUT_GENERIC_CHAR_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FENDO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_fendo]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_fodd]) THEN
  SUBGOAL_THEN
   `ec_generic(f:A ring,a1,a2,a3,a4,a6) IN
    group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FODD_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN SIMP_TAC[ec_fodd];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "idn" (el 3 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; cx]
    EC_FENDO_CHAR_EQ) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; cx] EC_AUT_FCOMP) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
    `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; cx; `tr:int`; tr']
   EC_AUT_GROUP_TRACE_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; cx;
                 mk_binop `(-):int->int->int` `tr:int` tr'; `&0:int`]
    EC_FENDO_DEG_FORM) THEN
  REMOVE_THEN "idn" (fun idn ->
    ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_LID; GROUP_ID] THEN
    REWRITE_TAC[idn; ec_fdeg; ec_height]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INT_ARITH
   `&0:int = &1 * d pow 2 + e * d * &0 + &0 pow 2 ==> d pow 2 = &0`)) THEN
  REWRITE_TAC[INT_POW_EQ_0; ARITH_EQ; INT_SUB_0] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let EC_AUT_COMBINATION_FDEG = prove
 (`!f a1 a2 a3 a4 a6:A u r s t tr m n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        (!P. P IN ec_points(f,a1,a2,a3,a4,a6)
             ==> ec_add (f,a1,a2,a3,a4,a6)
                   (ec_cov_point f (u,r,s,t) (ec_cov_point f (u,r,s,t) P))
                   P =
                 group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                   (ec_cov_point f (u,r,s,t) P) tr)
        ==> &(ec_fdeg(f,a1,a2,a3,a4,a6)
               (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                    (ec_generic(f,a1,a2,a3,a4,a6)) m)
                 (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                    (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                      (ec_generic(f,a1,a2,a3,a4,a6))) n))):int =
            m * m + tr * m * n + n * n`,
  let cx =
   `ec_cov_point (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
      (ec_generic(f,a1,a2,a3,a4,a6))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `tr:int`]
    EC_AUT_FTRACE_UNIQUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_AUT_FENDO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_fendo]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_fodd]) THEN
  SUBGOAL_THEN
   `ec_generic(f:A ring,a1,a2,a3,a4,a6) IN
    group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FODD_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN SIMP_TAC[ec_fodd];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; cx;
                 `n:int`; `m:int`] EC_FENDO_DEG_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (vsubst [cx,`cx:(ecL#ecL)option`]
     `group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
        (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) cx n)
        (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
           (ec_generic(f,a1,a2,a3,a4,a6)) m) =
      group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
        (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
           (ec_generic(f,a1,a2,a3,a4,a6)) m)
        (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) cx n)`)
  SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism psi of the group of points whose pullback th keeps         *)
(* orders, ord_p (th z) = ord_(psi p) z, is onto and has a finite kernel:    *)
(* a translate of x with its only pole at q would otherwise pull back to a   *)
(* function without poles, and the kernel lies among the poles of th x.      *)
(* ------------------------------------------------------------------------- *)

let EC_FEMBED_X_NONZERO = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_X f IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
            ~(ec_X f = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_X (f:A ring)`] EC_FEMBED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> REWRITE_TAC[GSYM th])) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_var f one)`
  SUBST1_TAC THENL [REWRITE_TAC[ec_fpoly; ec_X]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (f:A ring) (:1)`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `poly_var (f:A ring) one`]
   RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  DISCH_THEN(MP_TAC o AP_TERM `poly_deg (f:A ring):((1->num)->A)->num`) THEN
  ASM_SIMP_TAC[POLY_DEG_VAR; POLY_DEG_0; FIELD_NONTRIVIAL; ARITH_EQ]);;

let EC_PULL_ORD_ONTO_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A psi th.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        group_homomorphism(ec_group(f,a1,a2,a3,a4,a6),
                           ec_group(f,a1,a2,a3,a4,a6)) psi /\
        ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        (!p z. ec_curve(f,a1,a2,a3,a4,a6) p /\
               z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
               ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
               ==> ec_ford(f,a1,a2,a3,a4,a6) p (th z) =
                   ec_ford(f,a1,a2,a3,a4,a6) (psi p) z)
        ==> (!q. ec_curve(f,a1,a2,a3,a4,a6) q
                 ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\ psi p = q) /\
            FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ psi p = NONE}`,
  let fl = [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] in
  let lf = `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`
  and gk = `ec_group(f:A ring,a1,a2,a3,a4,a6)`
  and xf = `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`
  and nq = `ec_neg (f:A ring,a1,a2,a3,a4,a6) q`
  and zt =
   `ec_ftrans (f:A ring,a1,a2,a3,a4,a6) (ec_neg (f,a1,a2,a3,a4,a6) q)
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))` in
  let wz = vsubst [zt,`zt:ecL`] in
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_X_ASSUM(LABEL_TAC "fix" o check (is_forall o concl)) THEN
  DISCH_THEN(LABEL_TAC "ord") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL fl EC_FEMBED_X_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL fl EC_FORD_GENERIC_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL fl ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL fl VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p
        ==> ec_curve(f,a1,a2,a3,a4,a6)
              ((psi:(A#A)option->(A#A)option) p)`
  (LABEL_TAC "psic") THENL
   [UNDISCH_TAC
     `group_homomorphism(ec_group(f:A ring,a1,a2,a3,a4,a6),
                         ec_group(f,a1,a2,a3,a4,a6))
                        (psi:(A#A)option->(A#A)option)` THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; IN] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> (th:ecL->ecL) z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(th z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
  (LABEL_TAC "thnz") THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC lf THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [lf; lf; `th:ecL->ecL`; `z:ecL`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "miss" o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`]) THEN
    SUBGOAL_THEN
     `ec_curve(f:A ring,a1,a2,a3,a4,a6) (ec_neg (f,a1,a2,a3,a4,a6) q)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [gk; `q:(A#A)option`] GROUP_INV) THEN
      ASM_REWRITE_TAC[IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL (fl @ [nq]) EC_FTRANS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o CONJUNCT1 o CONJUNCT2)) THEN
    SUBGOAL_THEN
     (wz `zt IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
          ~(zt = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`)
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC lf THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        MP_TAC(ISPECL
         [lf; lf;
          `ec_ftrans (f:A ring,a1,a2,a3,a4,a6)
                     (ec_neg (f,a1,a2,a3,a4,a6) q)`; xf]
         RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "thnz" (MP_TAC o SPEC zt) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL (fl @ [mk_comb(`th:ecL->ecL`,zt)]) EC_FORD_CONSTANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
      USE_THEN "ord" (MP_TAC o SPECL [`p:(A#A)option`; zt]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       (fl @ [`(psi:(A#A)option->(A#A)option) p`; nq; xf])
       EC_FORD_TRANS) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC EC_FORD_EMBED_POS THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [gk; `(psi:(A#A)option->(A#A)option) p`; nq]
          GROUP_MUL) THEN
        ASM_SIMP_TAC[IN];
        DISCH_TAC THEN
        USE_THEN "miss" (MP_TAC o SPEC `p:(A#A)option`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
        MP_TAC(ISPECL [gk; `(psi:(A#A)option->(A#A)option) p`;
                       `q:(A#A)option`] GROUP_DIV_EQ_ID) THEN
        ASM_SIMP_TAC[group_div; IN]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     (wz `zt = ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`)
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_monomorphism(ec_ffield(f:A ring,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) (th:ecL->ecL)` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL (fl @ [`q:(A#A)option`; nq; xf]) EC_FORD_TRANS) THEN
    MP_TAC(ISPECL (fl @ [`q:(A#A)option`; `c:A`]) EC_FORD_CONST) THEN
    MP_TAC(ISPECL [gk; `q:(A#A)option`] GROUP_MUL_RINV) THEN
    ASM_REWRITE_TAC[IN] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    MP_TAC(ISPECL (fl @ [mk_comb(`th:ecL->ecL`,xf)]) EC_FORD_FINITE) THEN
    USE_THEN "thnz" (MP_TAC o SPEC xf) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ord" (MP_TAC o SPECL [`p:(A#A)option`; xf]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The point [m] xi + [n] c(xi) specializes to [m] P + [n] c(P) at all but   *)
(* finitely many affine points P.                                            *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_COMBINATION_SPEC_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A u r s t m n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> FINITE
             {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                      ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y)
                         (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                           (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_generic(f,a1,a2,a3,a4,a6)) m)
                           (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                                (ec_generic(f,a1,a2,a3,a4,a6))) n)) /\
                        ec_fspec(f,a1,a2,a3,a4,a6) (x,y)
                         (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                           (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_generic(f,a1,a2,a3,a4,a6)) m)
                           (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                                (ec_generic(f,a1,a2,a3,a4,a6))) n)) =
                        ec_add (f,a1,a2,a3,a4,a6)
                          (group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                             (SOME(x,y)) m)
                          (group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                             (ec_cov_point f (u,r,s,t) (SOME(x,y))) n))}`,
  let fl = [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] in
  let xi = `ec_generic(f:A ring,a1,a2,a3,a4,a6)`
  and gf = `ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`
  and cx =
   `ec_cov_point (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
      (ec_generic(f,a1,a2,a3,a4,a6))` in
  let zpx = list_mk_icomb "group_zpow" [gf; xi; `m:int`]
  and zpc = list_mk_icomb "group_zpow" [gf; cx; `n:int`] in
  let onc tm = mk_comb(`ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`,tm) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_EC_COVS] o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
  MP_TAC(ISPECL fl EC_FCURVE_GROUP) THEN
  MP_TAC(ISPECL fl VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (fl @ [`u:A`; `r:A`; `s:A`; `t:A`]) EC_AUT_FPOINT_HOM) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; IN] THEN
  DISCH_THEN(LABEL_TAC "homF" o CONJUNCT1) THEN
  SUBGOAL_THEN (onc xi) ASSUME_TAC THENL
   [ASM_SIMP_TAC[ec_fcurve; ec_generic; EC_GENERIC_POINT]; ALL_TAC] THEN
  SUBGOAL_THEN (onc cx) ASSUME_TAC THENL
   [USE_THEN "homF" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (mk_conj(onc zpx,onc zpc)) STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MP_TAC(ISPEC gf GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (fl @ [cx; `n:int`]) FRB_FSPEC_ZPOW) THEN
  MP_TAC(ISPECL (fl @ [xi; `m:int`]) FRB_FSPEC_ZPOW) THEN
  MP_TAC(ISPECL (fl @ [zpx; zpc]) EC_FSPEC_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FRB_FINITE_PAIR_MONO3 THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL (fl @ [`u:A`; `r:A`; `s:A`; `t:A`; `x:A`; `y:A`])
    EC_AUT_FSPEC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL (fl @ [`x:A`; `y:A`]) EC_FSPEC_GENERIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The inverse change of variables undoes a change of variables on the       *)
(* points of a curve.                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_COV_INV_COV_POINT_GEN = prove
 (`!f a1 a2 a3 a4 a6:A u r s t q.
        field f /\ (u,r,s,t) IN ec_covs f /\
        ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_cov_point f (ec_cov_inv f (u,r,s,t))
              (ec_cov_point f (u,r,s,t) q) = q`,
  REPLICATE_TAC 10 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; IN_EC_COVS] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_cov_inv; ec_cov_point];
    REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EC_COV_INV_COV_POINT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If the x-coordinate of the quotient map by a finite subgroup g is, at     *)
(* all but finitely many points, the value of (z - r)/u^2 for a rational     *)
(* function z of x, then g has as many elements as the height of z.          *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_X_COV_HEIGHT = prove
 (`!f a1 a2 a3 a4 a6:A g u r z bad.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\ r IN ring_carrier f /\
        ratfun f (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6)) z /\
        FINITE(bad:A#A->bool) /\
        (!x0 y0. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
                 ~(SOME(x0,y0) IN g) /\ ~((x0,y0) IN bad)
                 ==> ec_freg(f,a1,a2,a3,a4,a6) (x0,y0) z /\
                     ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) =
                     ring_div f
                       (ring_sub f (ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) z) r)
                       (ring_pow f u 2))
        ==> CARD g =
            ratfun_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                            (ec_fpoly(f,a1,a2,a3,a4,a6)) z`,
  let fl = [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] in
  let lf = `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`
  and iota = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`
  and f1 = `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`
  and f2 =
   `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r)))
      (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u)) 2)`
  and vl =
   `ring_div f
      (ring_sub f (ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) z) r)
      (ring_pow f u 2)`
  and st =
   `{(x0:A,y0:A) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
                   ~(SOME(x0,y0) IN g)} DIFF bad` in
  let fat a b =
    list_mk_comb(`ec_fat(f:A ring,a1,a2,a3,a4,a6) (x0,y0)`,[a;b]) in
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "val") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL fl EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL fl ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(z:ecL) IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ratfun (f:A ring) (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6)) z` THEN
    REWRITE_TAC[ratfun] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (fl @ [`g:(A#A)option->bool`]) VELU_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; lf; iota; `u:A`; `r:A`; `z:ecL`]
    RATFUN_HEIGHT_COV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL (fl @ [f1; f2; st]) TMB_FVAL_EQ) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL (fl @ [`g:(A#A)option->bool`]) VIN_VELU_NONE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    SUBGOAL_THEN
     `ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r) IN
      ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
      ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u) IN
      ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; RING_CARRIER_TAC];
    MATCH_MP_TAC INFINITE_DIFF_FINITE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC WVA_AFFINE_INFINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_DIFF; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "val" (MP_TAC o SPECL [`x0:A`; `y0:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL (fl @ [`x0:A`; `y0:A`; `z:ecL`]) EC_FREG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> DISCH_THEN(ASSUME_TAC o GEN_REWRITE_RULE I [th])) THEN
  MP_TAC(ISPECL (fl @ [`g:(A#A)option->bool`; `x0:A`; `y0:A`])
    VELU_MAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(ring_pow f (u:A) 2 = ring_0 f)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN (fat f2 vl) ASSUME_TAC THENL [EC_FAT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL (fl @ [`x0:A`; `y0:A`; f1; vl]) EC_FVAL) THEN
  MP_TAC(ISPECL (fl @ [`x0:A`; `y0:A`; f2; vl]) EC_FVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC EC_FAT_FREG THEN
  EXISTS_TAC vl THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The endomorphism b = [u] + [v] c as a quotient map: its kernel K is a     *)
(* finite subgroup with u^2 + t u v + v^2 elements, and b is the quotient    *)
(* map of E by K followed by a change of variables from E/K to E.            *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_COMBINATION_VELU = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 c (t:int) (u:int) (v:int).
      algebraically_closed_field k /\
      a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
      a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
      ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
      c IN ec_aut (k,a1,a2,a3,a4,a6) /\
      (!P. P IN ec_points (k,a1,a2,a3,a4,a6)
           ==> ec_add (k,a1,a2,a3,a4,a6)
                 (ec_cov_point k c (ec_cov_point k c P)) P =
               group_zpow (ec_group (k,a1,a2,a3,a4,a6))
                 (ec_cov_point k c P) t) /\
      ~(ring_of_int k (u * u + t * u * v + v * v) = ring_0 k)
      ==> ?K g. K = {P | P IN ec_points (k,a1,a2,a3,a4,a6) /\
                         ec_add (k,a1,a2,a3,a4,a6)
                           (group_zpow (ec_group (k,a1,a2,a3,a4,a6)) P u)
                           (group_zpow (ec_group (k,a1,a2,a3,a4,a6))
                              (ec_cov_point k c P) v) = NONE} /\
                K subgroup_of ec_group (k,a1,a2,a3,a4,a6) /\ FINITE K /\
                &(CARD K) = u * u + t * u * v + v * v /\
                g IN ec_covs k /\
                ec_cov (ec_velu (k,a1,a2,a3,a4,a6) K) g = (k,a1,a2,a3,a4,a6) /\
                !P. P IN ec_points (k,a1,a2,a3,a4,a6)
                    ==> ec_cov_point k g (ec_velu_map (k,a1,a2,a3,a4,a6) K P) =
                        ec_add (k,a1,a2,a3,a4,a6)
                          (group_zpow (ec_group (k,a1,a2,a3,a4,a6)) P u)
                          (group_zpow (ec_group (k,a1,a2,a3,a4,a6))
                             (ec_cov_point k c P) v)`,
  let fl = [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] in
  let cl = [`cu:A`; `cr:A`; `cs:A`; `ct:A`] in
  let il = [`t:int`; `u:int`; `v:int`] in
  let gk = `ec_group(k:A ring,a1,a2,a3,a4,a6)`
  and gf = `ec_group(ec_fcurve(k:A ring,a1,a2,a3,a4,a6))`
  and lf = `ec_ffield(k:A ring,a1,a2,a3,a4,a6)`
  and iota = `ec_fpoly(k:A ring,a1,a2,a3,a4,a6)`
  and xi = `ec_generic(k:A ring,a1,a2,a3,a4,a6)`
  and cx =
   `ec_cov_point (ec_ffield(k:A ring,a1,a2,a3,a4,a6))
      (ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k cu),
       ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k cr),
       ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k cs),
       ec_fpoly(k,a1,a2,a3,a4,a6) (poly_const k ct))
      (ec_generic(k,a1,a2,a3,a4,a6))`
  and psi =
   `\P. ec_add (k:A ring,a1,a2,a3,a4,a6)
          (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) P u)
          (group_zpow (ec_group(k,a1,a2,a3,a4,a6))
             (ec_cov_point k (cu,cr,cs,ct) P) v)`
  and th = `ec_fsubst(k:A ring,a1,a2,a3,a4,a6) (x,y)`
  and nn = `u * u + t * u * v + v * v:int`
  and ks =
   `{p | ec_curve(k:A ring,a1,a2,a3,a4,a6) p /\
         ec_add (k,a1,a2,a3,a4,a6)
           (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) p u)
           (group_zpow (ec_group(k,a1,a2,a3,a4,a6))
              (ec_cov_point k (cu,cr,cs,ct) p) v) = NONE}` in
  let b =
    list_mk_icomb "group_mul"
     [gf; list_mk_icomb "group_zpow" [gf; xi; `u:int`];
      list_mk_icomb "group_zpow" [gf; cx; `v:int`]] in
  let w6 =
    ISPECL (fl @ cl @ [`u:int`; `v:int`]) EC_AUT_COMBINATION_SPEC_FINITE in
  let bad = rand(rand(concl w6)) in
  let wk =
    vsubst [ks,`ks:(A#A)option->bool`; bad,`bad:A#A->bool`;
            psi,`psi:(A#A)option->(A#A)option`; b,`b:(ecL#ecL)option`] in
  let hompsi =
    wk `group_homomorphism
          (ec_group(k:A ring,a1,a2,a3,a4,a6),ec_group(k,a1,a2,a3,a4,a6))
          (psi:(A#A)option->(A#A)option)` in
  let isdeg th = is_eq(concl th) && rand(concl th) = nn in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC (fl @ cl @ il) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "H" o check (is_forall o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_EC_COVS] o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
  MP_TAC(ISPECL (fl @ cl @ il) EC_AUT_COMBINATION_FDEG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (fl @ cl) EC_AUT_FENDO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_fendo] o
    CONJUNCT1) THEN
  MP_TAC(ISPECL fl EC_FODD_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (wk `ec_rational (k:A ring) (ec_ffield(k,a1,a2,a3,a4,a6))
                    (ec_fpoly(k,a1,a2,a3,a4,a6)) (b:(ecL#ecL)option)`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_FODD_RATIONAL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(u * u + t * u * v + v * v:int = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_of_int (k:A ring) (u * u + t * u * v + v * v) = ring_0 k)` THEN
    ASM_REWRITE_TAC[RING_OF_INT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (wk `~(ec_fdeg (k:A ring,a1,a2,a3,a4,a6) (b:(ecL#ecL)option) = 0)`)
  ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check isdeg) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; lf; iota; b] EC_HEIGHT_POS) THEN
  ASM_REWRITE_TAC[GSYM ec_fdeg; ARITH_RULE `1 <= n <=> ~(n = 0)`;
                  LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:ecL`; `y:ecL`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (fl @ cl @ il @ [`x:ecL`; `y:ecL`])
    EC_AUT_COMBINATION_PULL_ORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fixc") (LABEL_TAC "ord"))) THEN
  SUBGOAL_THEN hompsi ASSUME_TAC THENL
   [MP_TAC(ISPECL [gk; `ec_cov_point (k:A ring) (cu,cr,cs,ct)`;
                   `u:int`; `v:int`] EC_AUT_GROUP_LINCOMB_HOM) THEN
    MP_TAC(ISPECL fl EC_GROUP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[el 3 (CONJUNCTS th)]) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_AUT_POINT_HOM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(k:A ring,a1,a2,a3,a4,a6) p
        ==> ec_curve(k,a1,a2,a3,a4,a6)
             (ec_add (k,a1,a2,a3,a4,a6)
               (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) p u)
               (group_zpow (ec_group(k,a1,a2,a3,a4,a6))
                  (ec_cov_point k (cu,cr,cs,ct) p) v))`
  (LABEL_TAC "psic") THENL
   [MP_TAC(ISPECL fl VME_EC_GROUP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    UNDISCH_TAC hompsi THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; IN] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (fl @ [psi; th]) EC_PULL_ORD_ONTO_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let th' = BETA_RULE th in
    LABEL_TAC "onto" (CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT2 th')) THEN
  MP_TAC(ISPECL (fl @ tl fl @ [psi; th]) EC_ISOGENY_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o BETA_RULE) THEN
  DISCH_THEN(X_CHOOSE_THEN `gu:A` (X_CHOOSE_THEN `gr:A`
   (X_CHOOSE_THEN `gs:A` (X_CHOOSE_THEN `gt:A`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fac"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
  SUBGOAL_THEN
   `ec_points (k:A ring,a1,a2,a3,a4,a6) = ec_curve (k,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL fl EC_GROUP) THEN MP_TAC(ISPECL fl VME_EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   (wk `(ks:(A#A)option->bool) subgroup_of
        ec_group(k:A ring,a1,a2,a3,a4,a6)`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [gk; gk; psi] SUBGROUP_GROUP_KERNEL) THEN
    ASM_REWRITE_TAC[group_kernel] THEN
    MP_TAC(ISPECL fl VME_EC_GROUP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th); IN]);
    ALL_TAC] THEN
  MP_TAC w6 THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   (wk `!x0 y0. ec_curve(k:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
                ~(SOME(x0,y0) IN (ks:(A#A)option->bool)) /\
                ~((x0,y0) IN (bad:A#A->bool))
                ==> ec_freg(k,a1,a2,a3,a4,a6) (x0,y0) (x:ecL) /\
                    ec_velu_px(k,a1,a2,a3,a4,a6) ks (SOME(x0,y0)) =
                    ring_div k
                      (ring_sub k (ec_fval(k,a1,a2,a3,a4,a6) (x0,y0) x) gr)
                      (ring_pow k gu 2)`)
  (LABEL_TAC "val") THENL
   [MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[ec_fdef; ec_fspec] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (ASSUME_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fac" (MP_TAC o SPEC `SOME(x0:A,y0:A)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ec_velu_map; ec_cov_point; option_INJ; PAIR_EQ] THEN
    DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1);
    ALL_TAC] THEN
  MP_TAC(ISPECL (fl @ [ks; `gu:A`; `gr:A`; `x:ecL`; bad])
    EC_VELU_X_COV_HEIGHT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t ->
        is_const t && fst(dest_const t) = "ec_rational")) (concl th))) THEN
    ASM_REWRITE_TAC[ec_rational];
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [ks; `ec_cov_inv (k:A ring) (gu,gr,gs,gt)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[IN];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o check isdeg) THEN
    ASM_REWRITE_TAC[ec_fdeg; ec_height];
    MP_TAC(ISPECL (fl @ [`(gu:A,gr:A,gs:A,gt:A)`]) EC_COV_INV) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(ISPECL (fl @ [`(gu:A,gr:A,gs:A,gt:A)`]) EC_COV_INV) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `P:(A#A)option` THEN ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN
    USE_THEN "fac" (MP_TAC o SPEC `P:(A#A)option`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC EC_COV_INV_COV_POINT_GEN THEN
    MAP_EVERY EXISTS_TAC (tl fl) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "psic" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

remove_type_abbrev "ecL";;

the_interface := ecautend_saved_interface;;
type_invention_error := ecautend_saved_tie;;
