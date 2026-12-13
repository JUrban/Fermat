(* ========================================================================= *)
(* Heights on E(Q) for an integral Weierstrass model: the naive height      *)
(* H(P) = H(x(P)), with H(O) = 1, has finite sublevel sets and satisfies    *)
(*                                                                           *)
(*   H(P + Q) <= c(Q) H(P)^2   and   H(P)^4 <= d H(2P),                      *)
(*                                                                           *)
(* the hypotheses of the descent theorem. The first comes from the Kummer   *)
(* identities and the integer Gauss lemma, the second from the resultant    *)
(* certificates for phi_2 and psi_2 at z^7 and at x^7; in both cases the    *)
(* integer forms are bounded by INT_FORM_BOUNDS.                            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/qheight.ml";;
needs "Elliptic/echeight.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecqheight_iface = !the_interface;;
let ellport_ecqheight_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Bounds |F(m1,n1,m2,n2)| <= c * (M^d * N^e) for integer forms that are     *)
(* homogeneous of degree d in the "first" variables (each bounded by M) and  *)
(* of degree e in the "second" variables (each bounded by N).                *)
(* ------------------------------------------------------------------------- *)

let INT_FORM_BOUND_ADD = prove
 (`!x y c1 c2 M N d e:num.
        abs x <= c1 * (M pow d * N pow e) /\
        abs y <= c2 * (M pow d * N pow e)
        ==> abs(x + y:int) <= (c1 + c2) * (M pow d * N pow e)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INT_ARITH `abs(x + y) <= abs x + abs y /\ abs x + abs y <= z
                          ==> abs(x + y:int) <= z`) THEN
  REWRITE_TAC[INT_ABS_TRIANGLE] THEN ASM_INT_ARITH_TAC);;

let INT_FORM_BOUND_SUB = prove
 (`!x y c1 c2 M N d e:num.
        abs x <= c1 * (M pow d * N pow e) /\
        abs y <= c2 * (M pow d * N pow e)
        ==> abs(x - y:int) <= (c1 + c2) * (M pow d * N pow e)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INT_ARITH `abs(x - y) <= abs x + abs y /\ abs x + abs y <= z
                          ==> abs(x - y:int) <= z`) THEN
  CONJ_TAC THENL [INT_ARITH_TAC; ASM_INT_ARITH_TAC]);;

let INT_FORM_BOUND_NEG = prove
 (`!x c M N d e:num.
        abs x <= c * (M pow d * N pow e)
        ==> abs(--x:int) <= c * (M pow d * N pow e)`,
  REWRITE_TAC[INT_ABS_NEG]);;

let INT_FORM_BOUND_MUL = prove
 (`!x y c1 c2 M N d1 e1 d2 e2:num.
        &0 <= c1 /\ &0 <= c2 /\ &0 <= M /\ &0 <= N /\
        abs x <= c1 * (M pow d1 * N pow e1) /\
        abs y <= c2 * (M pow d2 * N pow e2)
        ==> abs(x * y:int) <= (c1 * c2) * (M pow (d1 + d2) * N pow (e1 + e2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ABS_MUL; INT_POW_ADD] THEN
  MATCH_MP_TAC(INT_ARITH `(a:int) <= (c1 * (m1 * n1)) * (c2 * (m2 * n2)) /\
                          (c1 * (m1 * n1)) * (c2 * (m2 * n2)) =
                          (c1 * c2) * ((m1 * m2) * (n1 * n2))
                          ==> a <= (c1 * c2) * ((m1 * m2) * (n1 * n2))`) THEN
  CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
  MATCH_MP_TAC INT_LE_MUL2 THEN ASM_REWRITE_TAC[INT_ABS_POS]);;

let INT_FORM_BOUND_POW = prove
 (`!x c M N d e k:num.
        &0 <= c /\ &0 <= M /\ &0 <= N /\
        abs x <= c * (M pow d * N pow e)
        ==> abs((x:int) pow k) <= c pow k * (M pow (d * k) * N pow (e * k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ABS_POW; GSYM INT_POW_POW] THEN
  REWRITE_TAC[GSYM INT_POW_MUL] THEN MATCH_MP_TAC INT_POW_LE2 THEN
  ASM_REWRITE_TAC[INT_ABS_POS]);;

let INT_FORM_BOUND_LIFT = prove
 (`!x c M N d e d' e':num.
        &0 <= c /\ &1 <= M /\ &1 <= N /\ d <= d' /\ e <= e' /\
        abs x <= c * (M pow d * N pow e)
        ==> abs(x:int) <= c * (M pow d' * N pow e')`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INT_ARITH
   `a <= y ==> y <= z ==> a <= z:int`)) THEN
  MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_LE_MUL2 THEN
  ASM_SIMP_TAC[INT_POW_LE; INT_POW_MONO;
               INT_ARITH `&1 <= x ==> &0 <= x:int`]);;

(* INT_FORM_BOUNDS mvars nvars M N t, for an integer polynomial t, returns  *)
(* |- abs t <= c * (M pow d * N pow e), with hypotheses abs v <= M for v in *)
(* mvars, abs v <= N for v in nvars, &1 <= M and &1 <= N, and also          *)
(* |- &0 <= c. Other atoms a are constants, bounded by abs a.               *)

let INT_FORM_BOUNDS =
  let pth_var1 = prove
   (`!x M N. abs x <= M ==> abs(x:int) <= &1 * (M pow 1 * N pow 0)`,
    REWRITE_TAC[INT_POW_1; INT_POW; INT_MUL_LID; INT_MUL_RID])
  and pth_var2 = prove
   (`!x M N. abs x <= N ==> abs(x:int) <= &1 * (M pow 0 * N pow 1)`,
    REWRITE_TAC[INT_POW_1; INT_POW; INT_MUL_LID; INT_MUL_RID])
  and pth_const = prove
   (`!x M N. abs(x:int) <= abs x * (M pow 0 * N pow 0)`,
    REWRITE_TAC[INT_POW; INT_MUL_RID; INT_LE_REFL])
  and pth_num = prove
   (`!k M N. abs(&k:int) <= &k * (M pow 0 * N pow 0)`,
    REWRITE_TAC[INT_POW; INT_MUL_RID; INT_ABS_NUM; INT_LE_REFL])
  and pth_m0 = INT_ARITH `&1 <= M ==> &0 <= M:int`
  and dest_bound th =
    (* |- abs t <= c * (M pow d * N pow e) *)
    let c,mn = dest_binop `( * ):int->int->int` (rand(concl th)) in
    let md,ne = dest_binop `( * ):int->int->int` mn in
    c,rand md,rand ne in
  fun mvars nvars m n ->
    let m1 = ASSUME(mk_comb(mk_comb(`(<=):int->int->bool`,`&1:int`),m))
    and n1 = ASSUME(mk_comb(mk_comb(`(<=):int->int->bool`,`&1:int`),n)) in
    let m0 = MP (INST [m,`M:int`] pth_m0) m1
    and n0 = MP (INST [n,`M:int`] pth_m0) n1 in
    let norm = CONV_RULE(RAND_CONV(RAND_CONV(BINOP_CONV(RAND_CONV
                 NUM_REDUCE_CONV)))) in
    let lift (th,pos) d' e' =
      let c,d,e = dest_bound th in
      if d = d' && e = e' then th else
      let le x y = EQT_ELIM(NUM_REDUCE_CONV
                     (mk_comb(mk_comb(`(<=):num->num->bool`,x),y))) in
      let le1 = le d d' and le2 = le e e' in
      let x = rand(lhand(concl th)) in
      MP (SPECL [x;c;m;n;d;e;d';e'] INT_FORM_BOUND_LIFT)
         (end_itlist CONJ [pos;m1;n1;le1;le2;th]) in
    let numof t = dest_small_numeral t in
    let rec rule tm =
      if mem tm mvars then
        MP (SPECL [tm;m;n] pth_var1)
           (ASSUME(mk_comb(mk_comb(`(<=):int->int->bool`,
                     mk_comb(`abs:int->int`,tm)),m))),
        INT_ARITH `&0:int <= &1`
      else if mem tm nvars then
        MP (SPECL [tm;m;n] pth_var2)
           (ASSUME(mk_comb(mk_comb(`(<=):int->int->bool`,
                     mk_comb(`abs:int->int`,tm)),n))),
        INT_ARITH `&0:int <= &1`
      else match tm with
        Comb(Const("int_of_num",_),k) when is_numeral k ->
          SPECL [k;m;n] pth_num, SPEC k INT_POS
      | Comb(Comb(Const("int_add",_),x),y) -> binop INT_FORM_BOUND_ADD x y
      | Comb(Comb(Const("int_sub",_),x),y) -> binop INT_FORM_BOUND_SUB x y
      | Comb(Const("int_neg",_),x) ->
          let th,pos = rule x in
          let c,d,e = dest_bound th in
          MP (SPECL [x;c;m;n;d;e] INT_FORM_BOUND_NEG) th, pos
      | Comb(Comb(Const("int_mul",_),x),y) ->
          let thx,posx = rule x and thy,posy = rule y in
          let cx,dx,ex = dest_bound thx and cy,dy,ey = dest_bound thy in
          let th = MP (SPECL [x;y;cx;cy;m;n;dx;ex;dy;ey] INT_FORM_BOUND_MUL)
                      (end_itlist CONJ [posx;posy;m0;n0;thx;thy]) in
          norm th, MATCH_MP INT_LE_MUL (CONJ posx posy)
      | Comb(Comb(Const("int_pow",_),x),k) when is_numeral k ->
          let thx,posx = rule x in
          let cx,dx,ex = dest_bound thx in
          let th = MP (SPECL [x;cx;m;n;dx;ex;k] INT_FORM_BOUND_POW)
                      (end_itlist CONJ [posx;m0;n0;thx]) in
          norm th, SPEC k (MATCH_MP INT_POW_LE posx)
      | _ -> SPECL [tm;m;n] pth_const, SPEC tm INT_ABS_POS
    and binop pth x y =
      let thx,posx = rule x and thy,posy = rule y in
      let cx,dx,ex = dest_bound thx and cy,dy,ey = dest_bound thy in
      let d' = mk_small_numeral(max (numof dx) (numof dy))
      and e' = mk_small_numeral(max (numof ex) (numof ey)) in
      let thx' = lift (thx,posx) d' e' and thy' = lift (thy,posy) d' e' in
      let cx',_,_ = dest_bound thx' and cy',_,_ = dest_bound thy' in
      MP (SPECL [x;y;cx';cy';m;n;d';e'] pth) (CONJ thx' thy'),
      MATCH_MP INT_LE_ADD (CONJ posx posy) in
    rule;;

(* Unfold the forms over integer_ring into integer arithmetic. *)

let INTEGER_RING_FORM_CONV =
  REWRITE_CONV[ec_kummer0; ec_kummer1; ec_kummer2; ec_phi2; ec_psi2;
               ec_b2; ec_b4; ec_b6; ec_b8; ec_disc; ring_sub; INTEGER_RING;
               INTEGER_RING_POW; INTEGER_RING_OF_NUM];;

let INT_MAX3_BOUND_LEMMA = prove
 (`!w0 w1 w2 c0 c1 c2 X:int.
        abs w0 <= c0 * X /\ abs w1 <= c1 * X /\ abs w2 <= c2 * X /\
        &0 <= c0 /\ &0 <= c1 /\ &0 <= c2 /\ &0 <= X
        ==> max (abs w0) (max (abs w1) (abs w2)) <= (c0 + c1 + c2) * X`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= c0 * X /\ &0 <= c1 * X /\ &0 <= (c2:int) * X`
  MP_TAC THENL [ASM_SIMP_TAC[INT_LE_MUL]; ALL_TAC] THEN
  REWRITE_TAC[INT_MAX_LE] THEN ASM_INT_ARITH_TAC);;

let EC_KUMMER_INT_BOUND = prove
 (`!a1 a2 a3 a4 a6:int.
        ?c. &0 <= c /\
            !p1 q1 p2 q2 M N.
              abs p1 <= M /\ abs q1 <= M /\ abs p2 <= N /\ abs q2 <= N /\
              &1 <= M /\ &1 <= N
              ==> max (abs(ec_kummer0 integer_ring (p1,q1,p2,q2)))
                      (max (abs(ec_kummer1(integer_ring,a1,a2,a3,a4,a6)
                                           (p1,q1,p2,q2)))
                           (abs(ec_kummer2(integer_ring,a1,a2,a3,a4,a6)
                                           (p1,q1,p2,q2)))) <=
                  c * M pow 2 * N pow 2`,
  let bound t =
    let th = INTEGER_RING_FORM_CONV t in
    let b,p = INT_FORM_BOUNDS [`p1:int`; `q1:int`] [`p2:int`; `q2:int`]
                `M:int` `N:int` (rhs(concl th)) in
    GEN_REWRITE_RULE (LAND_CONV o RAND_CONV) [SYM th] b,p in
  let bs = map bound
   [`ec_kummer0 integer_ring (p1,q1,p2,q2)`;
    `ec_kummer1(integer_ring,a1,a2,a3,a4,a6) (p1,q1,p2,q2)`;
    `ec_kummer2(integer_ring,a1,a2,a3,a4,a6) (p1,q1,p2,q2)`] in
  let cs = map (fun (b,_) -> lhand(rand(concl b))) bs in
  REPEAT GEN_TAC THEN
  EXISTS_TAC (end_itlist (fun x y -> mk_binop `(+):int->int->int` x y) cs) THEN
  CONJ_TAC THENL
   [MP_TAC(end_itlist CONJ (map snd bs)) THEN INT_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC INT_MAX3_BOUND_LEMMA THEN
  REWRITE_TAC(map fst bs @ map snd bs) THEN
  ASM_SIMP_TAC[INT_LE_MUL; INT_POW_LE; INT_ARITH `&1 <= x ==> &0 <= x:int`]);;

(* ------------------------------------------------------------------------- *)
(* Points with rational coordinates, and Z -> Q as a ring homomorphism.      *)
(* Since the coefficients are integers, the forms evaluated at integers      *)
(* are images of the forms over integer_ring.                                *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_REAL_OF_INT = prove
 (`ring_homomorphism(integer_ring,rational_field) real_of_int`,
  MP_TAC(ISPEC `rational_field` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RATIONAL_FIELD_OF_INT]);;

let RATIONAL_EC_CURVE = prove
 (`!a1 a2 a3 a4 a6 x y.
        ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> rational x /\ rational y`,
  SIMP_TAC[ec_curve; IN_RATIONAL_FIELD]);;

let EC_RATIONAL_GROUP = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> abelian_group(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
            group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) =
            ec_curve(rational_field,a1,a2,a3,a4,a6) /\
            group_id(ec_group(rational_field,a1,a2,a3,a4,a6)) = NONE /\
            group_inv(ec_group(rational_field,a1,a2,a3,a4,a6)) =
            ec_neg(rational_field,a1,a2,a3,a4,a6) /\
            group_mul(ec_group(rational_field,a1,a2,a3,a4,a6)) =
            ec_add(rational_field,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_EC_GROUP; FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; ec_nonsingular;
                    RATIONAL_FIELD_CLAUSES];
    ASM_SIMP_TAC[EC_GROUP; FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer bound H(x(P+Q)) H(x(P-Q)) <= C H(x(P))^2 H(x(Q))^2.            *)
(* ------------------------------------------------------------------------- *)

let EC_QHEIGHT_KUMMER = prove
 (`!a1 a2 a3 a4 a6:int.
        ?C. !x1 y1 x2 y2 x3 y3 x4 y4.
          ec_curve(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
                   real_of_int a4,real_of_int a6) (SOME(x1,y1)) /\
          ec_curve(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
                   real_of_int a4,real_of_int a6) (SOME(x2,y2)) /\
          ~(x1 = x2) /\
          ec_add(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
                 real_of_int a4,real_of_int a6) (SOME(x1,y1)) (SOME(x2,y2)) =
          SOME(x3,y3) /\
          ec_add(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
                 real_of_int a4,real_of_int a6) (SOME(x1,y1))
                (ec_neg(rational_field,real_of_int a1,real_of_int a2,
                        real_of_int a3,real_of_int a4,real_of_int a6)
                       (SOME(x2,y2))) = SOME(x4,y4)
          ==> rat_height x3 * rat_height x4 <=
              C * rat_height x1 EXP 2 * rat_height x2 EXP 2`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC
   (SPECL [`a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`]
     EC_KUMMER_INT_BOUND) THEN
  EXISTS_TAC `num_of_int(&2 * c)` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                 `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                 `SOME(x1:real,y1:real)`; `SOME(x2:real,y2:real)`]
    EC_CURVE_ADD) THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                 `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                 `SOME(x1:real,y1:real)`;
                 `ec_neg(rational_field,real_of_int a1,real_of_int a2,
                         real_of_int a3,real_of_int a4,real_of_int a6)
                        (SOME(x2:real,y2:real))`]
    EC_CURVE_ADD) THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                 `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                 `SOME(x2:real,y2:real)`] EC_CURVE_NEG) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_REAL_OF_INT] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `rational x1 /\ rational x2 /\ rational x3 /\ rational x4`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RATIONAL_EC_CURVE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                 `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                 `x1:real`; `y1:real`; `x2:real`; `y2:real`;
                 `x3:real`; `y3:real`; `x4:real`; `y4:real`]
    EC_KUMMER_IDENTITY) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_REAL_OF_INT] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPEC `x1:real` RAT_HEIGHT_LOWEST_TERMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:int` (X_CHOOSE_THEN `q1:int`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)))) THEN
  MP_TAC(SPEC `x2:real` RAT_HEIGHT_LOWEST_TERMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p2:int` (X_CHOOSE_THEN `q2:int`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN `~(q1:int = &0) /\ ~(q2:int = &0)` STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int q1 = &0) /\ ~(real_of_int q2 = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `rational_field`; `real_of_int`;
                 `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`;
                 `p1:int`; `q1:int`; `p2:int`; `q2:int`]
    EC_KUMMER_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_REAL_OF_INT; INTEGER_RING; IN_UNIV] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                 `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                 `&0:real`; `&1:real`;
                 `real_of_int p1 / real_of_int q1`; `&1:real`;
                 `real_of_int p2 / real_of_int q2`; `&1:real`;
                 `real_of_int q1`; `real_of_int q2`]
    EC_FORMS_HOMOGENEOUS) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT; RATIONAL_NUM] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_MUL_RID] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ec_kummer0 integer_ring (p1,q1,p2,q2)`;
                `ec_kummer1(integer_ring,a1,a2,a3,a4,a6) (p1,q1,p2,q2)`;
                `ec_kummer2(integer_ring,a1,a2,a3,a4,a6) (p1,q1,p2,q2)`;
                `x3:real`; `x4:real`] RAT_HEIGHT_QUADRATIC_ROOTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[int_eq] THEN ASM_REWRITE_TAC[int_of_num_th] THEN
      ASM_REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; DE_MORGAN_THM] THEN
      REWRITE_TAC[ec_kummer0; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
      REWRITE_TAC[REAL_POW_EQ_0; REAL_MUL_LID; REAL_MUL_RID; REAL_SUB_0] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_MUL_RNEG]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_POW] THEN
  SUBGOAL_THEN `&(num_of_int(&2 * c)) = &2 * c` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`p1:int`; `q1:int`; `p2:int`; `q2:int`;
    `&(rat_height(real_of_int p1 / real_of_int q1)):int`;
    `&(rat_height(real_of_int p2 / real_of_int q2)):int`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RAT_HEIGHT_COPRIME] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The x^7 resultant certificate F phi_2 + G psi_2 = Delta^2 x^7, again with *)
(* 4 b8 = b2 b6 - b4^2.                                                      *)
(* ------------------------------------------------------------------------- *)

let EC_RESULTANT_CERT_X = prove
 (`!r b2 b4 b6 b8 x z:A.
        b2 IN ring_carrier r /\ b4 IN ring_carrier r /\
        b6 IN ring_carrier r /\ b8 IN ring_carrier r /\
        x IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r (ring_of_num r 4) b8 =
        ring_sub r (ring_mul r b2 b6) (ring_pow r b4 2)
        ==>
        ring_add r (ring_mul r (ring_sub r (ring_sub r (ring_add r (ring_sub r
         (ring_add r (ring_add r (ring_sub r (ring_add r (ring_sub r (ring_sub
         r (ring_add r (ring_add r (ring_add r (ring_sub r (ring_sub r
         (ring_add r (ring_add r (ring_add r (ring_add r (ring_sub r (ring_sub
         r (ring_add r (ring_sub r (ring_sub r (ring_add r (ring_add r
         (ring_add r (ring_add r (ring_add r (ring_sub r (ring_sub r (ring_sub
         r (ring_add r (ring_add r (ring_add r (ring_sub r (ring_add r
         (ring_add r (ring_sub r (ring_add r (ring_add r (ring_add r (ring_sub
         r (ring_sub r (ring_sub r (ring_sub r (ring_sub r (ring_add r
         (ring_sub r (ring_add r (ring_add r (ring_add r (ring_sub r (ring_sub
         r (ring_mul r (ring_pow r b2 4) (ring_mul r (ring_pow r b8 2)
         (ring_pow r x 3))) (ring_mul r (ring_of_num r 6) (ring_mul r (ring_pow
         r b2 3) (ring_mul r b4 (ring_mul r b6 (ring_mul r b8 (ring_pow r x
         3))))))) (ring_mul r (ring_of_num r 4) (ring_mul r (ring_pow r b2 3)
         (ring_mul r b4 (ring_mul r (ring_pow r b8 2) (ring_mul r (ring_pow r x
         2) z)))))) (ring_mul r (ring_of_num r 4) (ring_mul r (ring_pow r b2 3)
         (ring_mul r (ring_pow r b6 3) (ring_pow r x 3))))) (ring_mul r
         (ring_pow r b2 3) (ring_mul r b6 (ring_mul r (ring_pow r b8 2)
         (ring_mul r x (ring_pow r z 2)))))) (ring_mul r (ring_of_num r 4)
         (ring_mul r (ring_pow r b2 2) (ring_mul r (ring_pow r b4 3) (ring_mul
         r b8 (ring_pow r x 3)))))) (ring_mul r (ring_of_num r 3) (ring_mul r
         (ring_pow r b2 2) (ring_mul r (ring_pow r b4 2) (ring_mul r (ring_pow
         r b6 2) (ring_pow r x 3)))))) (ring_mul r (ring_of_num r 24) (ring_mul
         r (ring_pow r b2 2) (ring_mul r (ring_pow r b4 2) (ring_mul r b6
         (ring_mul r b8 (ring_mul r (ring_pow r x 2) z))))))) (ring_mul r
         (ring_of_num r 12) (ring_mul r (ring_pow r b2 2) (ring_mul r (ring_pow
         r b4 2) (ring_mul r (ring_pow r b8 2) (ring_mul r x (ring_pow r z
         2))))))) (ring_mul r (ring_of_num r 16) (ring_mul r (ring_pow r b2 2)
         (ring_mul r b4 (ring_mul r (ring_pow r b6 3) (ring_mul r (ring_pow r x
         2) z)))))) (ring_mul r (ring_of_num r 6) (ring_mul r (ring_pow r b2 2)
         (ring_mul r b4 (ring_mul r (ring_pow r b6 2) (ring_mul r b8 (ring_mul
         r x (ring_pow r z 2)))))))) (ring_mul r (ring_of_num r 6) (ring_mul r
         (ring_pow r b2 2) (ring_mul r b4 (ring_mul r b6 (ring_mul r (ring_pow
         r b8 2) (ring_pow r z 3))))))) (ring_mul r (ring_of_num r 48)
         (ring_mul r (ring_pow r b2 2) (ring_mul r b4 (ring_mul r (ring_pow r
         b8 2) (ring_pow r x 3)))))) (ring_mul r (ring_of_num r 4) (ring_mul r
         (ring_pow r b2 2) (ring_mul r (ring_pow r b6 4) (ring_mul r x
         (ring_pow r z 2)))))) (ring_mul r (ring_of_num r 6) (ring_mul r
         (ring_pow r b2 2) (ring_mul r (ring_pow r b6 2) (ring_mul r b8
         (ring_pow r x 3)))))) (ring_mul r (ring_of_num r 36) (ring_mul r
         (ring_pow r b2 2) (ring_mul r b6 (ring_mul r (ring_pow r b8 2)
         (ring_mul r (ring_pow r x 2) z)))))) (ring_mul r (ring_of_num r 16)
         (ring_mul r b2 (ring_mul r (ring_pow r b4 4) (ring_mul r b8 (ring_mul
         r (ring_pow r x 2) z)))))) (ring_mul r (ring_of_num r 12) (ring_mul r
         b2 (ring_mul r (ring_pow r b4 3) (ring_mul r (ring_pow r b6 2)
         (ring_mul r (ring_pow r x 2) z)))))) (ring_mul r (ring_of_num r 76)
         (ring_mul r b2 (ring_mul r (ring_pow r b4 3) (ring_mul r b6 (ring_mul
         r b8 (ring_mul r x (ring_pow r z 2)))))))) (ring_mul r (ring_of_num r
         51) (ring_mul r b2 (ring_mul r (ring_pow r b4 2) (ring_mul r (ring_pow
         r b6 3) (ring_mul r x (ring_pow r z 2))))))) (ring_mul r (ring_of_num
         r 36) (ring_mul r b2 (ring_mul r (ring_pow r b4 2) (ring_mul r
         (ring_pow r b6 2) (ring_mul r b8 (ring_pow r z 3))))))) (ring_mul r
         (ring_of_num r 240) (ring_mul r b2 (ring_mul r (ring_pow r b4 2)
         (ring_mul r b6 (ring_mul r b8 (ring_pow r x 3))))))) (ring_mul r
         (ring_of_num r 48) (ring_mul r b2 (ring_mul r (ring_pow r b4 2)
         (ring_mul r (ring_pow r b8 2) (ring_mul r (ring_pow r x 2) z))))))
         (ring_mul r (ring_of_num r 24) (ring_mul r b2 (ring_mul r b4 (ring_mul
         r (ring_pow r b6 4) (ring_pow r z 3)))))) (ring_mul r (ring_of_num r
         162) (ring_mul r b2 (ring_mul r b4 (ring_mul r (ring_pow r b6 3)
         (ring_pow r x 3)))))) (ring_mul r (ring_of_num r 240) (ring_mul r b2
         (ring_mul r b4 (ring_mul r (ring_pow r b6 2) (ring_mul r b8 (ring_mul
         r (ring_pow r x 2) z))))))) (ring_mul r (ring_of_num r 64) (ring_mul r
         b2 (ring_mul r b4 (ring_mul r b6 (ring_mul r (ring_pow r b8 2)
         (ring_mul r x (ring_pow r z 2)))))))) (ring_mul r (ring_of_num r 144)
         (ring_mul r b2 (ring_mul r (ring_pow r b6 4) (ring_mul r (ring_pow r x
         2) z))))) (ring_mul r (ring_of_num r 7) (ring_mul r b2 (ring_mul r
         (ring_pow r b6 3) (ring_mul r b8 (ring_mul r x (ring_pow r z 2)))))))
         (ring_mul r (ring_of_num r 40) (ring_mul r b2 (ring_mul r (ring_pow r
         b6 2) (ring_mul r (ring_pow r b8 2) (ring_pow r z 3)))))) (ring_mul r
         (ring_of_num r 192) (ring_mul r b2 (ring_mul r b6 (ring_mul r
         (ring_pow r b8 2) (ring_pow r x 3)))))) (ring_mul r (ring_of_num r 64)
         (ring_mul r b2 (ring_mul r (ring_pow r b8 3) (ring_mul r (ring_pow r x
         2) z))))) (ring_mul r (ring_of_num r 48) (ring_mul r (ring_pow r b4 5)
         (ring_mul r b8 (ring_mul r x (ring_pow r z 2)))))) (ring_mul r
         (ring_of_num r 36) (ring_mul r (ring_pow r b4 4) (ring_mul r (ring_pow
         r b6 2) (ring_mul r x (ring_pow r z 2)))))) (ring_mul r (ring_of_num r
         24) (ring_mul r (ring_pow r b4 4) (ring_mul r b6 (ring_mul r b8
         (ring_pow r z 3)))))) (ring_mul r (ring_of_num r 144) (ring_mul r
         (ring_pow r b4 4) (ring_mul r b8 (ring_pow r x 3))))) (ring_mul r
         (ring_of_num r 18) (ring_mul r (ring_pow r b4 3) (ring_mul r (ring_pow
         r b6 3) (ring_pow r z 3))))) (ring_mul r (ring_of_num r 108) (ring_mul
         r (ring_pow r b4 3) (ring_mul r (ring_pow r b6 2) (ring_pow r x 3)))))
         (ring_mul r (ring_of_num r 48) (ring_mul r (ring_pow r b4 3) (ring_mul
         r b6 (ring_mul r b8 (ring_mul r (ring_pow r x 2) z)))))) (ring_mul r
         (ring_of_num r 160) (ring_mul r (ring_pow r b4 3) (ring_mul r
         (ring_pow r b8 2) (ring_mul r x (ring_pow r z 2)))))) (ring_mul r
         (ring_of_num r 36) (ring_mul r (ring_pow r b4 2) (ring_mul r (ring_pow
         r b6 3) (ring_mul r (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r
         528) (ring_mul r (ring_pow r b4 2) (ring_mul r (ring_pow r b6 2)
         (ring_mul r b8 (ring_mul r x (ring_pow r z 2))))))) (ring_mul r
         (ring_of_num r 80) (ring_mul r (ring_pow r b4 2) (ring_mul r b6
         (ring_mul r (ring_pow r b8 2) (ring_pow r z 3)))))) (ring_mul r
         (ring_of_num r 384) (ring_mul r (ring_pow r b4 2) (ring_mul r
         (ring_pow r b8 2) (ring_pow r x 3))))) (ring_mul r (ring_of_num r 297)
         (ring_mul r b4 (ring_mul r (ring_pow r b6 4) (ring_mul r x (ring_pow r
         z 2)))))) (ring_mul r (ring_of_num r 282) (ring_mul r b4 (ring_mul r
         (ring_pow r b6 3) (ring_mul r b8 (ring_pow r z 3)))))) (ring_mul r
         (ring_of_num r 1296) (ring_mul r b4 (ring_mul r (ring_pow r b6 2)
         (ring_mul r b8 (ring_pow r x 3)))))) (ring_mul r (ring_of_num r 64)
         (ring_mul r b4 (ring_mul r b6 (ring_mul r (ring_pow r b8 2) (ring_mul
         r (ring_pow r x 2) z)))))) (ring_mul r (ring_of_num r 128) (ring_mul r
         b4 (ring_mul r (ring_pow r b8 3) (ring_mul r x (ring_pow r z 2))))))
         (ring_mul r (ring_of_num r 162) (ring_mul r (ring_pow r b6 5)
         (ring_pow r z 3)))) (ring_mul r (ring_of_num r 729) (ring_mul r
         (ring_pow r b6 4) (ring_pow r x 3)))) (ring_mul r (ring_of_num r 36)
         (ring_mul r (ring_pow r b6 3) (ring_mul r b8 (ring_mul r (ring_pow r x
         2) z))))) (ring_mul r (ring_of_num r 16) (ring_mul r (ring_pow r b6 2)
         (ring_mul r (ring_pow r b8 2) (ring_mul r x (ring_pow r z 2))))))
         (ring_mul r (ring_of_num r 64) (ring_mul r b6 (ring_mul r (ring_pow r
         b8 3) (ring_pow r z 3))))) (ring_mul r (ring_of_num r 256) (ring_mul r
         (ring_pow r b8 3) (ring_pow r x 3)))) (ring_sub r (ring_sub r
         (ring_sub r (ring_pow r x 4) (ring_mul r b4 (ring_mul r (ring_pow r x
         2) (ring_pow r z 2)))) (ring_mul r (ring_of_num r 2) (ring_mul r b6
         (ring_mul r x (ring_pow r z 3))))) (ring_mul r b8 (ring_pow r z 4))))
         (ring_mul r (ring_sub r (ring_sub r (ring_sub r (ring_add r (ring_add
         r (ring_add r (ring_sub r (ring_sub r (ring_sub r (ring_sub r
         (ring_add r (ring_add r (ring_add r (ring_sub r (ring_add r (ring_add
         r (ring_sub r (ring_add r (ring_add r (ring_sub r (ring_sub r
         (ring_add r (ring_sub r (ring_add r (ring_add r (ring_add r (ring_sub
         r (ring_sub r (ring_sub r (ring_add r (ring_add r (ring_sub r
         (ring_sub r (ring_sub r (ring_add r (ring_add r (ring_sub r (ring_add
         r (ring_add r (ring_sub r (ring_add r (ring_sub r (ring_sub r
         (ring_add r (ring_add r (ring_sub r (ring_sub r (ring_sub r (ring_add
         r (ring_sub r (ring_sub r (ring_add r (ring_add r (ring_mul r
         (ring_pow r b2 3) (ring_mul r b4 (ring_mul r (ring_pow r b8 2)
         (ring_pow r x 3)))) (ring_mul r (ring_of_num r 2) (ring_mul r
         (ring_pow r b2 3) (ring_mul r b6 (ring_mul r (ring_pow r b8 2)
         (ring_mul r (ring_pow r x 2) z)))))) (ring_mul r (ring_pow r b2 3)
         (ring_mul r (ring_pow r b8 3) (ring_mul r x (ring_pow r z 2)))))
         (ring_mul r (ring_of_num r 6) (ring_mul r (ring_pow r b2 2) (ring_mul
         r (ring_pow r b4 2) (ring_mul r b6 (ring_mul r b8 (ring_pow r x
         3))))))) (ring_mul r (ring_of_num r 6) (ring_mul r (ring_pow r b2 2)
         (ring_mul r (ring_pow r b4 2) (ring_mul r (ring_pow r b8 2) (ring_mul
         r (ring_pow r x 2) z)))))) (ring_mul r (ring_of_num r 4) (ring_mul r
         (ring_pow r b2 2) (ring_mul r b4 (ring_mul r (ring_pow r b6 3)
         (ring_pow r x 3)))))) (ring_mul r (ring_of_num r 12) (ring_mul r
         (ring_pow r b2 2) (ring_mul r b4 (ring_mul r (ring_pow r b6 2)
         (ring_mul r b8 (ring_mul r (ring_pow r x 2) z))))))) (ring_mul r
         (ring_of_num r 18) (ring_mul r (ring_pow r b2 2) (ring_mul r b4
         (ring_mul r b6 (ring_mul r (ring_pow r b8 2) (ring_mul r x (ring_pow r
         z 2)))))))) (ring_mul r (ring_of_num r 6) (ring_mul r (ring_pow r b2
         2) (ring_mul r b4 (ring_mul r (ring_pow r b8 3) (ring_pow r z 3))))))
         (ring_mul r (ring_of_num r 8) (ring_mul r (ring_pow r b2 2) (ring_mul
         r (ring_pow r b6 4) (ring_mul r (ring_pow r x 2) z))))) (ring_mul r
         (ring_of_num r 4) (ring_mul r (ring_pow r b2 2) (ring_mul r (ring_pow
         r b6 3) (ring_mul r b8 (ring_mul r x (ring_pow r z 2))))))) (ring_mul
         r (ring_of_num r 9) (ring_mul r (ring_pow r b2 2) (ring_mul r b6
         (ring_mul r (ring_pow r b8 2) (ring_pow r x 3)))))) (ring_mul r
         (ring_of_num r 4) (ring_mul r (ring_pow r b2 2) (ring_mul r (ring_pow
         r b8 3) (ring_mul r (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r
         4) (ring_mul r b2 (ring_mul r (ring_pow r b4 4) (ring_mul r b8
         (ring_pow r x 3)))))) (ring_mul r (ring_of_num r 3) (ring_mul r b2
         (ring_mul r (ring_pow r b4 3) (ring_mul r (ring_pow r b6 2) (ring_pow
         r x 3)))))) (ring_mul r (ring_of_num r 44) (ring_mul r b2 (ring_mul r
         (ring_pow r b4 3) (ring_mul r b6 (ring_mul r b8 (ring_mul r (ring_pow
         r x 2) z))))))) (ring_mul r (ring_of_num r 4) (ring_mul r b2 (ring_mul
         r (ring_pow r b4 3) (ring_mul r (ring_pow r b8 2) (ring_mul r x
         (ring_pow r z 2))))))) (ring_mul r (ring_of_num r 30) (ring_mul r b2
         (ring_mul r (ring_pow r b4 2) (ring_mul r (ring_pow r b6 3) (ring_mul
         r (ring_pow r x 2) z)))))) (ring_mul r (ring_of_num r 69) (ring_mul r
         b2 (ring_mul r (ring_pow r b4 2) (ring_mul r (ring_pow r b6 2)
         (ring_mul r b8 (ring_mul r x (ring_pow r z 2)))))))) (ring_mul r
         (ring_of_num r 36) (ring_mul r b2 (ring_mul r (ring_pow r b4 2)
         (ring_mul r b6 (ring_mul r (ring_pow r b8 2) (ring_pow r z 3)))))))
         (ring_mul r (ring_of_num r 12) (ring_mul r b2 (ring_mul r (ring_pow r
         b4 2) (ring_mul r (ring_pow r b8 2) (ring_pow r x 3)))))) (ring_mul r
         (ring_of_num r 48) (ring_mul r b2 (ring_mul r b4 (ring_mul r (ring_pow
         r b6 4) (ring_mul r x (ring_pow r z 2))))))) (ring_mul r (ring_of_num
         r 24) (ring_mul r b2 (ring_mul r b4 (ring_mul r (ring_pow r b6 3)
         (ring_mul r b8 (ring_pow r z 3))))))) (ring_mul r (ring_of_num r 60)
         (ring_mul r b2 (ring_mul r b4 (ring_mul r (ring_pow r b6 2) (ring_mul
         r b8 (ring_pow r x 3))))))) (ring_mul r (ring_of_num r 36) (ring_mul r
         b2 (ring_mul r b4 (ring_mul r b6 (ring_mul r (ring_pow r b8 2)
         (ring_mul r (ring_pow r x 2) z))))))) (ring_mul r (ring_of_num r 16)
         (ring_mul r b2 (ring_mul r b4 (ring_mul r (ring_pow r b8 3) (ring_mul
         r x (ring_pow r z 2))))))) (ring_mul r (ring_of_num r 36) (ring_mul r
         b2 (ring_mul r (ring_pow r b6 4) (ring_pow r x 3))))) (ring_mul r
         (ring_of_num r 4) (ring_mul r b2 (ring_mul r (ring_pow r b6 3)
         (ring_mul r b8 (ring_mul r (ring_pow r x 2) z)))))) (ring_mul r
         (ring_of_num r 87) (ring_mul r b2 (ring_mul r (ring_pow r b6 2)
         (ring_mul r (ring_pow r b8 2) (ring_mul r x (ring_pow r z 2)))))))
         (ring_mul r (ring_of_num r 40) (ring_mul r b2 (ring_mul r b6 (ring_mul
         r (ring_pow r b8 3) (ring_pow r z 3)))))) (ring_mul r (ring_of_num r
         16) (ring_mul r b2 (ring_mul r (ring_pow r b8 3) (ring_pow r x 3)))))
         (ring_mul r (ring_of_num r 24) (ring_mul r (ring_pow r b4 5) (ring_mul
         r b8 (ring_mul r (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r
         18) (ring_mul r (ring_pow r b4 4) (ring_mul r (ring_pow r b6 2)
         (ring_mul r (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r 48)
         (ring_mul r (ring_pow r b4 4) (ring_mul r b6 (ring_mul r b8 (ring_mul
         r x (ring_pow r z 2))))))) (ring_mul r (ring_of_num r 24) (ring_mul r
         (ring_pow r b4 4) (ring_mul r (ring_pow r b8 2) (ring_pow r z 3)))))
         (ring_mul r (ring_of_num r 36) (ring_mul r (ring_pow r b4 3) (ring_mul
         r (ring_pow r b6 3) (ring_mul r x (ring_pow r z 2)))))) (ring_mul r
         (ring_of_num r 18) (ring_mul r (ring_pow r b4 3) (ring_mul r (ring_pow
         r b6 2) (ring_mul r b8 (ring_pow r z 3)))))) (ring_mul r (ring_of_num
         r 12) (ring_mul r (ring_pow r b4 3) (ring_mul r b6 (ring_mul r b8
         (ring_pow r x 3)))))) (ring_mul r (ring_of_num r 56) (ring_mul r
         (ring_pow r b4 3) (ring_mul r (ring_pow r b8 2) (ring_mul r (ring_pow
         r x 2) z))))) (ring_mul r (ring_of_num r 9) (ring_mul r (ring_pow r b4
         2) (ring_mul r (ring_pow r b6 3) (ring_pow r x 3))))) (ring_mul r
         (ring_of_num r 192) (ring_mul r (ring_pow r b4 2) (ring_mul r
         (ring_pow r b6 2) (ring_mul r b8 (ring_mul r (ring_pow r x 2) z))))))
         (ring_mul r (ring_of_num r 196) (ring_mul r (ring_pow r b4 2)
         (ring_mul r b6 (ring_mul r (ring_pow r b8 2) (ring_mul r x (ring_pow r
         z 2))))))) (ring_mul r (ring_of_num r 80) (ring_mul r (ring_pow r b4
         2) (ring_mul r (ring_pow r b8 3) (ring_pow r z 3))))) (ring_mul r
         (ring_of_num r 108) (ring_mul r b4 (ring_mul r (ring_pow r b6 4)
         (ring_mul r (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r 591)
         (ring_mul r b4 (ring_mul r (ring_pow r b6 3) (ring_mul r b8 (ring_mul
         r x (ring_pow r z 2))))))) (ring_mul r (ring_of_num r 282) (ring_mul r
         b4 (ring_mul r (ring_pow r b6 2) (ring_mul r (ring_pow r b8 2)
         (ring_pow r z 3)))))) (ring_mul r (ring_of_num r 16) (ring_mul r b4
         (ring_mul r b6 (ring_mul r (ring_pow r b8 2) (ring_pow r x 3))))))
         (ring_mul r (ring_of_num r 32) (ring_mul r b4 (ring_mul r (ring_pow r
         b8 3) (ring_mul r (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r
         324) (ring_mul r (ring_pow r b6 5) (ring_mul r x (ring_pow r z 2)))))
         (ring_mul r (ring_of_num r 162) (ring_mul r (ring_pow r b6 4)
         (ring_mul r b8 (ring_pow r z 3))))) (ring_mul r (ring_of_num r 9)
         (ring_mul r (ring_pow r b6 3) (ring_mul r b8 (ring_pow r x 3)))))
         (ring_mul r (ring_of_num r 4) (ring_mul r (ring_pow r b6 2) (ring_mul
         r (ring_pow r b8 2) (ring_mul r (ring_pow r x 2) z))))) (ring_mul r
         (ring_of_num r 112) (ring_mul r b6 (ring_mul r (ring_pow r b8 3)
         (ring_mul r x (ring_pow r z 2)))))) (ring_mul r (ring_of_num r 64)
         (ring_mul r (ring_pow r b8 4) (ring_pow r z 3)))) (ring_add r
         (ring_add r (ring_add r (ring_mul r (ring_of_num r 4) (ring_mul r
         (ring_pow r x 3) z)) (ring_mul r b2 (ring_mul r (ring_pow r x 2)
         (ring_pow r z 2)))) (ring_mul r (ring_of_num r 2) (ring_mul r b4
         (ring_mul r x (ring_pow r z 3))))) (ring_mul r b6 (ring_pow r z 4))))
         =
        ring_mul r (ring_pow r (ring_sub r (ring_mul r (ring_of_num r 9)
         (ring_mul r b2 (ring_mul r b4 b6))) (ring_add r (ring_mul r (ring_pow
         r b2 2) b8) (ring_add r (ring_mul r (ring_of_num r 8) (ring_pow r b4
         3)) (ring_mul r (ring_of_num r 27) (ring_pow r b6 2))))) 2) (ring_pow
         r x 7)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RING_TAC);;

let INTEGER_RING_OPS_CONV =
  REWRITE_CONV[ring_sub; INTEGER_RING; INTEGER_RING_POW; INTEGER_RING_OF_NUM;
               IN_UNIV];;

let INT_RESULTANT_BOUND_LEMMA = prove
 (`!f g f' g' u v D p q c1 c2 c3 c4 M:int.
        f * u + g * v = D pow 2 * q pow 7 /\
        f' * u + g' * v = D pow 2 * p pow 7 /\
        abs f <= c1 * (M pow 3 * &1 pow 0) /\
        abs g <= c2 * (M pow 3 * &1 pow 0) /\
        abs f' <= c3 * (M pow 3 * &1 pow 0) /\
        abs g' <= c4 * (M pow 3 * &1 pow 0) /\
        &0 <= c1 /\ &0 <= c2 /\ &0 <= c3 /\ &0 <= c4 /\
        M = max (abs p) (abs q)
        ==> abs D pow 2 * M pow 7 <=
            (&2 * (c1 + c2 + c3 + c4)) * M pow 3 * max (abs u) (abs v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_POW; INT_MUL_RID] THEN
  REWRITE_TAC[GSYM INT_ABS_POW] THEN
  SPEC_TAC(`(D:int) pow 2`,`D:int`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f g z:int. f * u + g * v = D * z /\
            abs f <= (c1 + c2 + c3 + c4) * M pow 3 /\
            abs g <= (c1 + c2 + c3 + c4) * M pow 3
            ==> abs D * abs z <=
                (&2 * (c1 + c2 + c3 + c4)) * M pow 3 * max (abs u) (abs v)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_ABS_MUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(INT_ARITH
     `abs(x + y) <= abs x + abs y /\ abs x <= c * m /\ abs y <= c * m
      ==> abs(x + y:int) <= (&2 * c) * m`) THEN
    REWRITE_TAC[INT_ABS_TRIANGLE; INT_ABS_MUL; INT_MUL_ASSOC] THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL2 THEN
    ASM_REWRITE_TAC[INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`f':int`; `g':int`; `(p:int) pow 7`] th) THEN
    MP_TAC(SPECL [`f:int`; `g:int`; `(q:int) pow 7`] th)) THEN
  SUBGOAL_THEN `!x:int. abs x <= c1 * M pow 3 \/ abs x <= c2 * M pow 3 \/
                        abs x <= c3 * M pow 3 \/ abs x <= c4 * M pow 3
                        ==> abs x <= (c1 + c2 + c3 + c4) * M pow 3`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC(INT_ARITH
     `&0 <= c1 * m /\ &0 <= c2 * m /\ &0 <= c3 * m /\ &0 <= c4 * m
      ==> abs x <= c1 * m \/ abs x <= c2 * m \/
          abs x <= c3 * m \/ abs x <= c4 * m
          ==> abs(x:int) <= (c1 + c2 + c3 + c4) * m`) THEN
    ASM_SIMP_TAC[INT_LE_MUL; INT_POW_LE; INT_LE_MAX; INT_ABS_POS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ABS_POW] THEN
  DISJ_CASES_TAC(INT_ARITH `max (abs p) (abs q) = abs q \/
                            max (abs p) (abs q) = abs(p:int)`) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let EC_DUPLICATION_INT_BOUND = prove
 (`!a1 a2 a3 a4 a6:int.
        ?c. &0 <= c /\
            !p q. ~(q = &0)
                  ==> abs(ec_disc(integer_ring,a1,a2,a3,a4,a6)) pow 2 *
                      max (abs p) (abs q) pow 7 <=
                      c * max (abs p) (abs q) pow 3 *
                      max (abs(ec_phi2(integer_ring,a1,a2,a3,a4,a6) (p,q)))
                          (abs(ec_psi2(integer_ring,a1,a2,a3,a4,a6) (p,q)))`,
  let bsub = [`ec_b2(integer_ring,a1,a2,a3,a4,a6)`,`b2:int`;
              `ec_b4(integer_ring,a1,a2,a3,a4,a6)`,`b4:int`;
              `ec_b6(integer_ring,a1,a2,a3,a4,a6)`,`b6:int`;
              `ec_b8(integer_ring,a1,a2,a3,a4,a6)`,`b8:int`] in
  let cert th = INST bsub (CONV_RULE INTEGER_RING_OPS_CONV
    (ISPECL [`integer_ring`; `b2:int`; `b4:int`; `b6:int`; `b8:int`;
             `p:int`; `q:int`] th)) in
  let certB = cert EC_RESULTANT_CERT_B and certX = cert EC_RESULTANT_CERT_X in
  let mtm = `max (abs p) (abs q):int` in
  let bound t =
    let th,pos = INT_FORM_BOUNDS [`p:int`; `q:int`] [] mtm `&1:int` t in
    PROVE_HYP (SPEC `&1:int` INT_LE_REFL) th,pos in
  let parts th =
    let l = lhs(rand(concl th)) in [lhand(lhand l); lhand(rand l)] in
  let bs = map bound (parts certB @ parts certX) in
  let rel = CONV_RULE INTEGER_RING_OPS_CONV
   (REWRITE_RULE[INTEGER_RING; IN_UNIV]
     (ISPECL [`integer_ring`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
              `a6:int`] EC_B_RELATION)) in
  let cs = map (fun (b,_) -> lhand(rand(concl b))) bs in
  let unfold = map (REWRITE_CONV[ec_phi2; ec_psi2; ec_disc] THENC
                    INTEGER_RING_OPS_CONV)
   [`ec_phi2 (integer_ring,a1,a2,a3,a4,a6) (p,q)`;
    `ec_psi2 (integer_ring,a1,a2,a3,a4,a6) (p,q)`;
    `ec_disc (integer_ring,a1,a2,a3,a4,a6)`] in
  REPEAT GEN_TAC THEN
  EXISTS_TAC (mk_binop `( * ):int->int->int` `&2:int`
    (end_itlist (fun x y -> mk_binop `(+):int->int->int` x y) cs)) THEN
  CONJ_TAC THENL
   [MATCH_ACCEPT_TAC(MATCH_MP INT_LE_MUL (CONJ (SPEC `2` INT_POS)
      (end_itlist (fun a b -> MATCH_MP INT_LE_ADD (CONJ a b)) (map snd bs))));
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs p <= max (abs p) (abs q) /\ abs q <= max (abs p) (abs q) /\
                &1 <= max (abs p) (abs (q:int))`
  STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC unfold THEN
  MATCH_MP_TAC INT_RESULTANT_BOUND_LEMMA THEN
  MAP_EVERY EXISTS_TAC (parts certB @ parts certX @ [`p:int`; `q:int`]) THEN
  REWRITE_TAC(map fst bs @ map snd bs) THEN
  REPEAT CONJ_TAC THEN
  FIRST [ACCEPT_TAC(MP certB rel); ACCEPT_TAC(MP certX rel);
         REFL_TAC]);;

let EC_RESULTANT_X = prove
 (`!r a1 a2 a3 a4 a6 x z:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ z IN ring_carrier r
        ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                  ring_add r
                   (ring_mul r p (ec_phi2(r,a1,a2,a3,a4,a6) (x,z)))
                   (ring_mul r q (ec_psi2(r,a1,a2,a3,a4,a6) (x,z))) =
                  ring_mul r (ring_pow r (ec_disc(r,a1,a2,a3,a4,a6)) 2)
                             (ring_pow r x 7)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_B_RELATION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ec_b2(r:A ring,a1,a2,a3,a4,a6)`;
                 `ec_b4(r:A ring,a1,a2,a3,a4,a6)`;
                 `ec_b6(r:A ring,a1,a2,a3,a4,a6)`;
                 `ec_b8(r:A ring,a1,a2,a3,a4,a6)`; `x:A`; `z:A`]
    EC_RESULTANT_CERT_X) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = lhs(concl th) in
    MAP_EVERY EXISTS_TAC [lhand(lhand l); lhand(rand l)] THEN
    REWRITE_TAC[ec_phi2; ec_psi2; ec_disc; th]) THEN
  CONJ_TAC THEN RING_CARRIER_TAC);;

let INT_DIVIDES_RESULTANT_LEMMA = prove
 (`!p q u v d e f1 g1 f2 g2:int.
        coprime(p,q) /\ e divides u /\ e divides v /\
        f1 * u + g1 * v = d * q pow 7 /\ f2 * u + g2 * v = d * p pow 7
        ==> e divides d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`7`; `p:int`; `q:int`] INT_COPRIME_POW_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!a b d e:int. e divides d * a /\ e divides d * b
                  ==> coprime(a,b) ==> e divides d`) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
  ASM_SIMP_TAC[INT_DIVIDES_ADD; INT_DIVIDES_LMUL]);;

let EC_DUPLICATION_INT_GCD = prove
 (`!a1 a2 a3 a4 a6 p q e:int.
        coprime(p,q) /\
        e divides ec_phi2(integer_ring,a1,a2,a3,a4,a6) (p,q) /\
        e divides ec_psi2(integer_ring,a1,a2,a3,a4,a6) (p,q)
        ==> e divides ec_disc(integer_ring,a1,a2,a3,a4,a6) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
                 `a6:int`; `p:int`; `q:int`] EC_RESULTANT) THEN
  MP_TAC(ISPECL [`integer_ring`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
                 `a6:int`; `p:int`; `q:int`] EC_RESULTANT_X) THEN
  REWRITE_TAC[INTEGER_RING; INTEGER_RING_POW; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:int` (X_CHOOSE_TAC `g2:int`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:int` (X_CHOOSE_TAC `g1:int`)) THEN
  MATCH_MP_TAC INT_DIVIDES_RESULTANT_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`p:int`; `q:int`; `ec_phi2(integer_ring,a1,a2,a3,a4,a6) (p,q)`;
    `ec_psi2(integer_ring,a1,a2,a3,a4,a6) (p,q)`;
    `f1:int`; `g1:int`; `f2:int`; `g2:int`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The height of a point, and the duplication bound H(P)^4 <= d H(2P).       *)
(* ------------------------------------------------------------------------- *)

let ec_qheight = define
 `(ec_qheight NONE = 1) /\
  (ec_qheight (SOME(x:real,y:real)) = rat_height x)`;;

let INT_DOUBLING_FINISH_LEMMA = prove
 (`!d m c x h:int.
        ~(d = &0) /\ &1 <= m /\ &0 <= c /\
        abs d pow 2 * m pow 7 <= c * m pow 3 * x /\
        x <= abs(d pow 2) * h
        ==> m pow 4 <= c * h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abs d pow 2 * (m:int) pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LT_MUL THEN CONJ_TAC THEN MATCH_MP_TAC INT_POW_LT THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ONCE_REWRITE_TAC[GSYM(MATCH_MP INT_LE_LMUL_EQ th)]) THEN
  MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `c * (m:int) pow 3 * x` THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC INT_LE_TRANS THEN
  EXISTS_TAC `c * (m:int) pow 3 * abs(d pow 2) * h` THEN CONJ_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_POW_LE THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[INT_ABS_POW] THEN INT_ARITH_TAC]);;

let EC_QHEIGHT_DOUBLE = prove
 (`!a1 a2 a3 a4 a6:int.
        ~(ec_disc(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
                  real_of_int a4,real_of_int a6) = &0)
        ==> ?d. !x y.
              ec_curve(rational_field,real_of_int a1,real_of_int a2,
                       real_of_int a3,real_of_int a4,real_of_int a6)
                      (SOME(x,y))
              ==> rat_height x EXP 4 <=
                  d * ec_qheight(ec_add(rational_field,real_of_int a1,
                                        real_of_int a2,real_of_int a3,
                                        real_of_int a4,real_of_int a6)
                                       (SOME(x,y)) (SOME(x,y)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `rational_field`; `real_of_int`;
                 `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`;
                 `&0:int`; `&0:int`; `&0:int`; `&0:int`]
    EC_KUMMER_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_REAL_OF_INT; INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN DISCH_TAC THEN
  X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC
   (SPECL [`a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`]
     EC_DUPLICATION_INT_BOUND) THEN
  EXISTS_TAC `num_of_int c` THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `rational x /\ rational y` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RATIONAL_EC_CURVE]; ALL_TAC] THEN
  MP_TAC(SPEC `x:real` RAT_HEIGHT_LOWEST_TERMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN `~(q:int = &0) /\ ~(real_of_int q = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `rational_field`; `real_of_int`;
                 `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`;
                 `p:int`; `q:int`; `p:int`; `q:int`]
    EC_KUMMER_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_REAL_OF_INT; INTEGER_RING; IN_UNIV] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                 `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                 `real_of_int p / real_of_int q`; `&1:real`;
                 `&0:real`; `&1:real`; `&0:real`; `&1:real`;
                 `real_of_int q`; `real_of_int q`]
    EC_FORMS_HOMOGENEOUS) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT; RATIONAL_NUM] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_MUL_RID] THEN STRIP_TAC THEN
  ABBREV_TAC `u = ec_phi2(integer_ring,a1,a2,a3,a4,a6) (p,q)` THEN
  ABBREV_TAC `v = ec_psi2(integer_ring,a1,a2,a3,a4,a6) (p,q)` THEN
  ABBREV_TAC `D = ec_disc(integer_ring,a1,a2,a3,a4,a6)` THEN
  SUBGOAL_THEN `~(D:int = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `real_of_int D =
      ec_disc(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
              real_of_int a4,real_of_int a6)` THEN
    ASM_REWRITE_TAC[int_of_num_th];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                 `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                 `real_of_int p / real_of_int q`; `y:real`]
    EC_PSI2_SQUARE) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_add(rational_field,real_of_int a1,real_of_int a2,
           real_of_int a3,real_of_int a4,real_of_int a6)
          (SOME(real_of_int p / real_of_int q,y))
          (SOME(real_of_int p / real_of_int q,y)) = NONE <=>
    &2 * y + real_of_int a1 * real_of_int p / real_of_int q +
    real_of_int a3 = &0`
  ASSUME_TAC THENL
   [REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x3 y3. ec_add(rational_field,real_of_int a1,real_of_int a2,
                   real_of_int a3,real_of_int a4,real_of_int a6)
                  (SOME(real_of_int p / real_of_int q,y))
                  (SOME(real_of_int p / real_of_int q,y)) = SOME(x3,y3)
            ==> x3 * ec_psi2(rational_field,real_of_int a1,real_of_int a2,
                             real_of_int a3,real_of_int a4,real_of_int a6)
                            (real_of_int p / real_of_int q,&1) =
                ec_phi2(rational_field,real_of_int a1,real_of_int a2,
                        real_of_int a3,real_of_int a4,real_of_int a6)
                       (real_of_int p / real_of_int q,&1)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                   `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                   `real_of_int p / real_of_int q`; `y:real`;
                   `x3:real`; `y3:real`] EC_DUPLICATION_IDENTITY) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                RATIONAL_REAL_OF_INT] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[option_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `max (abs(u:int)) (abs(v:int)) <=
    abs((D:int) pow 2) *
    &(ec_qheight(ec_add(rational_field,real_of_int a1,real_of_int a2,
                        real_of_int a3,real_of_int a4,real_of_int a6)
                       (SOME(real_of_int p / real_of_int q,y))
                       (SOME(real_of_int p / real_of_int q,y))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_add(rational_field,real_of_int a1,real_of_int a2,
                         real_of_int a3,real_of_int a4,real_of_int a6)
                        (SOME(real_of_int p / real_of_int q,y))
                        (SOME(real_of_int p / real_of_int q,y))`
           (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(fun th -> SUBST1_TAC th THEN ASSUME_TAC th) THEN
      REWRITE_TAC[ec_qheight; INT_MUL_RID] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_iff o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `v:int = &0` SUBST_ALL_TAC THENL
       [ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th] THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`;
                    `p:int`; `q:int`; `u:int`] EC_DUPLICATION_INT_GCD) THEN
      ASM_REWRITE_TAC[INT_DIVIDES_REFL; INT_DIVIDES_0] THEN
      DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
      ASM_REWRITE_TAC[INT_POW_EQ_0; INT_ABS_0] THEN INT_ARITH_TAC;
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x3:real`; `y3:real`] THEN
      DISCH_THEN(fun th -> SUBST1_TAC th THEN ASSUME_TAC th) THEN
      REWRITE_TAC[ec_qheight] THEN
      SUBGOAL_THEN
       `~(&2 * y + real_of_int a1 * real_of_int p / real_of_int q +
          real_of_int a3 = &0)`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (is_iff o concl)) THEN
        ASM_REWRITE_TAC[option_DISTINCT];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x3:real`; `y3:real`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(v:int = &0)` ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th] THEN
        ASM_REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; DE_MORGAN_THM] THEN
        ASM_REWRITE_TAC[ARITH_EQ];
        ALL_TAC] THEN
      SUBGOAL_THEN `x3 = real_of_int u / real_of_int v` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REAL_FIELD
         `!x a b c:real. ~(c = &0) /\ ~(b = &0) /\ x * b = a
                         ==> x = (c * a) / (c * b)`) THEN
        ASM_REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ];
        ALL_TAC] THEN
      MATCH_MP_TAC RAT_HEIGHT_GCD_BOUND THEN
      ASM_REWRITE_TAC[INT_POW_EQ_0; ARITH_EQ] THEN
      X_GEN_TAC `e:int` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`;
                    `p:int`; `q:int`; `e:int`] EC_DUPLICATION_INT_GCD) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:int`; `q:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_POW] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  MP_TAC(SPECL [`p:int`; `q:int`] RAT_HEIGHT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC INT_DOUBLING_FINISH_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`D:int`; `max (abs u) (abs(v:int))`] THEN
  ASM_SIMP_TAC[INT_ARITH `&0:int < q ==> &1 <= max (abs p) (abs q)`]);;

(* ------------------------------------------------------------------------- *)
(* Finite sublevel sets and the translation bound H(P + Q) <= c H(P)^2.      *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_X_FINITE = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        integral_domain f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> FINITE {y | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?y0:A. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y0))` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `y0:A`) THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{y0:A,
       ring_neg f (ring_add f y0 (ring_add f (ring_mul f a1 x) a3))}` THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; SUBSET; IN_ELIM_THM;
                IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y0:A`; `y:A`] EC_CURVE_SAME_X) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
    PURE_GEN_RING_TAC;
    MATCH_MP_TAC(MESON[FINITE_EMPTY] `s = {} ==> FINITE(s:A->bool)`) THEN
    ASM SET_TAC[]]);;

let EC_QHEIGHT_FINITE = prove
 (`!a1 a2 a3 a4 a6 n.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> FINITE {p | ec_curve(rational_field,a1,a2,a3,a4,a6) p /\
                        ec_qheight p <= n}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `NONE INSERT
    {SOME(x,y) | x IN {x | rational x /\ rat_height x <= n} /\
                 y IN {y | ec_curve(rational_field,a1,a2,a3,a4,a6)
                                   (SOME(x,y))}}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_INSERT] THEN
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    REWRITE_TAC[RAT_HEIGHT_FINITE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EC_CURVE_X_FINITE THEN
    ASM_SIMP_TAC[IN_RATIONAL_FIELD; FIELD_IMP_INTEGRAL_DOMAIN;
                 FIELD_RATIONAL_FIELD];
    REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_ELIM_THM;
                IN_INSERT; ec_qheight; option_DISTINCT; option_INJ;
                PAIR_EQ] THEN
    MESON_TAC[RATIONAL_EC_CURVE]]);;

let EC_QHEIGHT_POS = prove
 (`!a1 a2 a3 a4 a6 p.
        ec_curve(rational_field,a1,a2,a3,a4,a6) p ==> 1 <= ec_qheight p`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_qheight; LE_REFL] THEN
  MESON_TAC[RATIONAL_EC_CURVE; RAT_HEIGHT_POS]);;

let HEIGHT_CONSTANT_LEMMA = prove
 (`(!a b h x. 1 <= x ==> h <= (a + b + h + 1) * x) /\
   (!a b h x. 1 <= x ==> 1 <= (a + b + h + 1) * x)`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `(a + b + h + 1) * 1` THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC);;

let EC_QHEIGHT_ADD = prove
 (`!a1 a2 a3 a4 a6:int q.
        ec_curve(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
                 real_of_int a4,real_of_int a6) q
        ==> ?c. !p. ec_curve(rational_field,real_of_int a1,real_of_int a2,
                             real_of_int a3,real_of_int a4,real_of_int a6) p
                    ==> ec_qheight(ec_add(rational_field,real_of_int a1,
                                          real_of_int a2,real_of_int a3,
                                          real_of_int a4,real_of_int a6) p q)
                        <= c * ec_qheight p EXP 2`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_TAC `C:num`
   (SPECL [`a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`]
     EC_QHEIGHT_KUMMER) THEN
  SUBGOAL_THEN `!c x. 1 <= x ==> c <= c * x` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `c = c * 1`] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
                 real_of_int a4,real_of_int a6) p
        ==> 1 <= ec_qheight p EXP 2 /\ ec_qheight p <= ec_qheight p EXP 2`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP EC_QHEIGHT_POS) THEN
    ASM_SIMP_TAC[EXP_2] THEN
    REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; MULT_EQ_0] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`q:(real#real)option`,`q:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `1` THEN REWRITE_TAC[ec_add; MULT_CLAUSES] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x2:real`; `y2:real`] THEN DISCH_TAC THEN
  EXISTS_TAC
   `C * rat_height x2 EXP 2 + rat_height x2 +
    ec_qheight(ec_add(rational_field,real_of_int a1,real_of_int a2,
                      real_of_int a3,real_of_int a4,real_of_int a6)
                     (SOME(x2,y2)) (SOME(x2,y2))) + 1` THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_add; ec_qheight] THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x1:real`; `y1:real`] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th
   (ASSUME `ec_curve(rational_field,real_of_int a1,real_of_int a2,
                     real_of_int a3,real_of_int a4,real_of_int a6)
                    (SOME(x1,y1))`))) THEN
  REWRITE_TAC[ec_qheight] THEN DISCH_TAC THEN
  ASM_CASES_TAC `x1:real = x2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                   `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                   `x2:real`; `y2:real`; `y1:real`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_RATIONAL_FIELD;
                 IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT] THEN
    STRIP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(CONJUNCT1 HEIGHT_CONSTANT_LEMMA) THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `ec_add(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
               real_of_int a4,real_of_int a6) (SOME(x2,y1)) (SOME(x2,y2)) =
        NONE`
      SUBST1_TAC THENL
       [REWRITE_TAC[EC_ADD_EQ_NONE] THEN POP_ASSUM MP_TAC THEN
        REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ec_qheight] THEN
      MATCH_MP_TAC(CONJUNCT2 HEIGHT_CONSTANT_LEMMA) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `ec_add(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
           real_of_int a4,real_of_int a6) (SOME(x1,y1)) (SOME(x2,y2))`
   (cases "option")) THEN
  ASM_REWRITE_TAC[EC_ADD_EQ_NONE; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:real` (X_CHOOSE_TAC `y3:real`)) THEN
  MP_TAC(ISPEC
   `ec_add(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
           real_of_int a4,real_of_int a6) (SOME(x1,y1))
          (ec_neg(rational_field,real_of_int a1,real_of_int a2,
                  real_of_int a3,real_of_int a4,real_of_int a6)
                 (SOME(x2,y2)))`
   (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC
   (X_CHOOSE_THEN `x4:real` (X_CHOOSE_TAC `y4:real`))) THENL
   [ASM_REWRITE_TAC[ec_neg; EC_ADD_EQ_NONE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x1:real`; `y1:real`; `x2:real`; `y2:real`;
    `x3:real`; `y3:real`; `x4:real`; `y4:real`]) THEN
  ASM_REWRITE_TAC[ec_qheight] THEN
  SUBGOAL_THEN `1 <= rat_height x4` MP_TAC THENL
   [MATCH_MP_TAC RAT_HEIGHT_POS THEN
    MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                   `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                   `SOME(x1:real,y1:real)`;
                   `ec_neg(rational_field,real_of_int a1,real_of_int a2,
                           real_of_int a3,real_of_int a4,real_of_int a6)
                          (SOME(x2:real,y2:real))`]
      EC_CURVE_ADD) THEN
    ASM_SIMP_TAC[EC_CURVE_NEG; FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                 RATIONAL_REAL_OF_INT] THEN
    MESON_TAC[RATIONAL_EC_CURVE];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `rat_height x3 * rat_height x4` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `C * rat_height x1 EXP 2 * rat_height x2 EXP 2` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecqheight_iface;;
type_invention_error := ellport_ecqheight_tie;;
