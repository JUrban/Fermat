(* ========================================================================= *)
(* Tunnell's explicit lift of GL2(F3) to GL2(Z[sqrt -2]) and the traces of   *)
(* its homomorphic sections.                                                 *)
(*                                                                           *)
(* zsqrtd_ring d is the ring Z[sqrt d] on int#int, (a,b) standing for a + b  *)
(* sqrt d (ZSQRTD_RING); ZSQRTD_RING_MAT2_MUL and the conversion             *)
(* ZSQRTD_RING_MAT2_MUL_CONV multiply explicit 2x2 matrices over it. It is   *)
(* an integral domain for d < 0 (ZSQRTD_RING_INTEGRAL_DOMAIN); the units of  *)
(* Z[sqrt -2] are +/-1 (ZSQRTD_RING_UNIT_NEG2) and its square roots of 1 and *)
(* of -2 are +/-1 and +/-sqrt -2 (ZSQRTD_RING_SQRT_1,                        *)
(* ZSQRTD_RING_SQRT_NEG2). lt_red, (a,b) -> (a - b) rem 3, is a ring         *)
(* homomorphism Z[sqrt -2] -> Z/3 sending sqrt -2 to -1                      *)
(* (LT_RED_HOMOMORPHISM), so ring_matrix_map lt_red commutes with traces and *)
(* determinants (LT_RED_TRACE, LT_RED_DET) and maps GL_N(Z[sqrt -2]) into    *)
(* GL_N(F3) (LT_RED_GL), F3 being integer_mod_ring 3.                        *)
(*                                                                           *)
(* lt_slift is S = [[-1,1],[-1,0]] (order 3) and lt_tlift is T =             *)
(* [[1,-1],[-s,-1+s]] with s = sqrt -2 (order 8, determinant -1, trace s);   *)
(* lt_lift_closure, the closure K48 of {1, S, T} under products, is the      *)
(* explicit set of 48 matrices of LT_LIFT_CLOSURE_EXPLICIT, words in S and T *)
(* of length at most 6, inside GL2(Z[sqrt -2]) (LT_LIFT_CLOSURE_SUBSET_GL).  *)
(*                                                                           *)
(* The reduction maps K48 onto GL2(F3) (LT_RED_ONTO_LIFT_CLOSURE), by        *)
(* computing the 48 reductions, and injectively (LT_RED_INJ_LIFT_CLOSURE),   *)
(* by counting with |GL2(F3)| = 48 (LT_GL2_F3_HAS_SIZE); so K48 has 48       *)
(* elements (LT_LIFT_CLOSURE_HAS_SIZE) and its image is GL2(F3)              *)
(* (LT_RED_IMAGE_LIFT_CLOSURE). lt_lift_of x, the element of K48 over x in   *)
(* GL2(F3) (LT_LIFT_OF), is a group homomorphism GL2(F3) -> GL2(Z[sqrt -2])  *)
(* (LT_LIFT_OF_HOMOMORPHISM), and LT_LIFT_SECTION_EXISTS gives a homomorphic *)
(* section of the reduction with values in K48.                              *)
(*                                                                           *)
(* lt_p16 is the set of the g in K48 with g T = T^n g for some n in          *)
(* {1,3,5,7}, the normalizer of <T> in K48; it is the explicit set of 16     *)
(* matrices of LT_P16_EXPLICIT (LT_P16_SUBSET, LT_P16_HAS_SIZE).             *)
(*                                                                           *)
(* Any homomorphic section psi of the reduction has the traces of lt_lift_of *)
(* (LT_SECTION_TRACE_LIFT_OF, LT_SECTION_TRACE_UNIQUE), as tr(psi x) is      *)
(* determined by x (LT_SECTION_TRACE_EXPLICIT): psi(1) = 1 and psi(-1) = -1  *)
(* (LT_SECTION_ID, LT_SECTION_NEG); det(psi x) is 1 or -1 as det x is 1 or 2 *)
(* (LT_SECTION_DET); psi x is not scalar for x <> +/-1                       *)
(* (LT_SECTION_NONSCALAR); and for the other x a third or fourth power of x  *)
(* is +/-1 (LT_GL2_F3_CLASSES), so that Cayley-Hamilton over the integral    *)
(* domain Z[sqrt -2] (RING_MATRIX_SQUARE_SCALAR_2,                           *)
(* RING_MATRIX_CUBE_SCALAR_2, RING_MATRIX_POW4_SCALAR_2) fixes the trace: 0  *)
(* when tr x = 0, 1 or -1 when det x = 1 and tr x = 1 or 2, -sqrt -2 or sqrt *)
(* -2 when det x = 2 and tr x = 1 or 2 (LT_SECTION_TRACE_C3 to               *)
(* LT_SECTION_TRACE_C6).                                                     *)
(*                                                                           *)
(* An element of order 8 of GL2(F3) is conjugate to its cube                 *)
(* (GL2_F3_ORDER_EIGHT_CONJUGATE_CUBE), by the 81-case check                 *)
(* LT_GL2_F3_ORDER_CASES.                                                    *)
(*                                                                           *)
(* The Galois side of the Langlands-Tunnell step (lt_sylow_h and the rest)   *)
(* is for FLT/ltgalois.ml. The file needs                                    *)
(* Library/matrix_groups.ml only.                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 57 theorems of this file are kept.  *)

needs "Library/matrix_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* The rings Z[sqrt d] on int#int, (a,b) standing for a + b sqrt d.          *)
(* ------------------------------------------------------------------------- *)

let zsqrtd_ring = new_definition
 `zsqrtd_ring (d:int) =
        ring((:int#int),(&0,&0),(&1,&0),
             (\x. (--(FST x),--(SND x))),
             (\x y. (FST x + FST y,SND x + SND y)),
             (\x y. (FST x * FST y + d * SND x * SND y,
                     FST x * SND y + SND x * FST y)))`;;

let ZSQRTD_RING = prove
 (`!d. ring_carrier(zsqrtd_ring d) = (:int#int) /\
       ring_0(zsqrtd_ring d) = (&0,&0) /\
       ring_1(zsqrtd_ring d) = (&1,&0) /\
       ring_neg(zsqrtd_ring d) = (\x. (--(FST x),--(SND x))) /\
       ring_add(zsqrtd_ring d) = (\x y. (FST x + FST y,SND x + SND y)) /\
       ring_mul(zsqrtd_ring d) =
         (\x y. (FST x * FST y + d * SND x * SND y,
                 FST x * SND y + SND x * FST y))`,
  GEN_TAC THEN
  PURE_REWRITE_TAC
   [GSYM PAIR_EQ; ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul;
    BETA_THM; PAIR] THEN
  PURE_REWRITE_TAC[zsqrtd_ring; GSYM(CONJUNCT2 ring_tybij)] THEN
  REWRITE_TAC[IN_UNIV; FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
  CONV_TAC INT_RING);;

let IN_ZSQRTD_RING = prove
 (`!d x. x IN ring_carrier(zsqrtd_ring d)`,
  REWRITE_TAC[ZSQRTD_RING; IN_UNIV]);;

let RING_MATRIX_ZSQRTD_RING = prove
 (`!d (m:(int#int)^N^M). ring_matrix (zsqrtd_ring d) m`,
  REWRITE_TAC[ring_matrix; IN_ZSQRTD_RING]);;

let ZSQRTD_RING_MATRIX_1 = prove
 (`!d. ring_matrix_1 (zsqrtd_ring d):(int#int)^2^2 =
       ring_mat2 (&1,&0) (&0,&0) (&0,&0) (&1,&0)`,
  REWRITE_TAC[RING_MATRIX_1_MAT2; ZSQRTD_RING]);;

let ZSQRTD_RING_MAT2_MUL = prove
 (`!d a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 g1 g2 h1 h2:int.
     ring_matrix_mul (zsqrtd_ring d)
       (ring_mat2 (a1,a2) (b1,b2) (c1,c2) (d1,d2))
       (ring_mat2 (e1,e2) (f1,f2) (g1,g2) (h1,h2)) =
     ring_mat2
       (a1 * e1 + d * a2 * e2 + b1 * g1 + d * b2 * g2,
        a1 * e2 + a2 * e1 + b1 * g2 + b2 * g1)
       (a1 * f1 + d * a2 * f2 + b1 * h1 + d * b2 * h2,
        a1 * f2 + a2 * f1 + b1 * h2 + b2 * h1)
       (c1 * e1 + d * c2 * e2 + d1 * g1 + d * d2 * g2,
        c1 * e2 + c2 * e1 + d1 * g2 + d2 * g1)
       (c1 * f1 + d * c2 * f2 + d1 * h1 + d * d2 * h2,
        c1 * f2 + c2 * f1 + d1 * h2 + d2 * h1)`,
  SIMP_TAC[RING_MATRIX_MUL_MAT2; IN_ZSQRTD_RING; ZSQRTD_RING; FST; SND;
           RING_MAT2_EQ; PAIR_EQ] THEN
  INT_ARITH_TAC);;

(* Evaluates a product of two explicit 2x2 matrices over zsqrtd_ring d, for *)
(* integer numerals d and entries.                                          *)
let ZSQRTD_RING_MAT2_MUL_CONV =
  REWR_CONV ZSQRTD_RING_MAT2_MUL THENC INT_REDUCE_CONV;;

(* Z[sqrt d] is an integral domain for d < 0; for d = -2 its units are +/-1 *)
(* and its square roots of 1 and of -2 are +/-1 and +/-sqrt -2.            *)
let ZSQRTD_RING_INTEGRAL_DOMAIN = prove
 (`!d. d < &0 ==> integral_domain(zsqrtd_ring d)`,
  let lt_norm_eq_0 = prove
   (`!d x y:int. d < &0 /\ x * x - d * y * y = &0 ==> x = &0 /\ y = &0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (x:int) * x /\ &0 <= --((d:int) * (y:int) * y)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[INT_LE_SQUARE; GSYM INT_MUL_LNEG] THEN
      MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_LE_SQUARE] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:int) * x = &0 /\ (d:int) * (y:int) * y = &0` MP_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ENTIRE] THEN ASM_INT_ARITH_TAC) in
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[integral_domain; ZSQRTD_RING; IN_UNIV; FORALL_PAIR_THM;
              PAIR_EQ; FST; SND] THEN
  CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `e:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `((a:int) * a - (d:int) * (b:int) * b) *
                ((c:int) * c - d * (e:int) * e) = &0` MP_TAC THENL
   [MATCH_MP_TAC(INT_RING
     `(a:int) * c + (d:int) * (b:int) * e = &0 /\ a * (e:int) + b * (c:int) = &0
      ==> (a * a - d * b * b) * (c * c - d * e * e) = &0`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[INT_ENTIRE] THEN STRIP_TAC THENL
     [DISJ1_TAC; DISJ2_TAC] THEN MATCH_MP_TAC lt_norm_eq_0 THEN
    EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[]]);;

let ZSQRTD_RING_NEG2_DOMAIN = prove
 (`integral_domain(zsqrtd_ring(--(&2)))`,
  MATCH_MP_TAC ZSQRTD_RING_INTEGRAL_DOMAIN THEN INT_ARITH_TAC);;

let ZSQRTD_RING_UNIT_NEG2 = prove
 (`!x. ring_unit (zsqrtd_ring(--(&2))) x <=>
       x = (&1,&0) \/ x = (--(&1),&0)`,
  REWRITE_TAC[ring_unit; ZSQRTD_RING; IN_UNIV; FORALL_PAIR_THM;
              EXISTS_PAIR_THM; PAIR_EQ; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN EQ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`];
      MAP_EVERY EXISTS_TAC [`--(&1):int`; `&0:int`]] THEN
    INT_ARITH_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `e:int` MP_TAC)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INT_RING
   `(a:int) * (c:int) + --(&2) * (b:int) * (e:int) = &1 /\
    a * e + b * c = &0
    ==> (a * a + &2 * b * b) * (c * c + &2 * e * e) = &1`)) THEN
  REWRITE_TAC[INT_MUL_EQ_1] THEN DISCH_TAC THEN
  MP_TAC(SPEC `a:int` INT_LE_SQUARE) THEN
  MP_TAC(SPEC `b:int` INT_LE_SQUARE) THEN
  MP_TAC(SPEC `c:int` INT_LE_SQUARE) THEN
  MP_TAC(SPEC `e:int` INT_LE_SQUARE) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(a:int) * a + &2 * (b:int) * b = &1` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b:int = &0` SUBST_ALL_TAC THENL
   [ASM_CASES_TAC `b:int = &0` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `b:int` INT_LT_SQUARE) THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `(a:int) * a + &2 * &0 * &0 = &1` THEN
  REWRITE_TAC[INT_RING `(a:int) * a + &2 * &0 * &0 = &1 <=>
                        (a - &1) * (a + &1) = &0`; INT_ENTIRE] THEN
  INT_ARITH_TAC);;

let ZSQRTD_RING_SQRT_1 = prove
 (`!x. ring_mul (zsqrtd_ring(--(&2))) x x = (&1,&0) <=>
       x = (&1,&0) \/ x = (--(&1),&0)`,
  REWRITE_TAC[FORALL_PAIR_THM; ZSQRTD_RING; PAIR_EQ; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN EQ_TAC THENL
   [ALL_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[INT_RING `(a:int) * (b:int) + b * a = &0 <=> a * b = &0`;
              INT_ENTIRE] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&0 * &0 + --(&2) * (b:int) * b = &1` THEN
    MP_TAC(SPEC `b:int` INT_LE_SQUARE) THEN INT_ARITH_TAC;
    UNDISCH_TAC `(a:int) * a + --(&2) * &0 * &0 = &1` THEN
    REWRITE_TAC[INT_RING `(a:int) * a + --(&2) * &0 * &0 = &1 <=>
                          (a - &1) * (a + &1) = &0`; INT_ENTIRE] THEN
    INT_ARITH_TAC]);;

let ZSQRTD_RING_SQRT_NEG2 = prove
 (`!x. ring_mul (zsqrtd_ring(--(&2))) x x = (--(&2),&0) <=>
       x = (&0,&1) \/ x = (&0,--(&1))`,
  REWRITE_TAC[FORALL_PAIR_THM; ZSQRTD_RING; PAIR_EQ; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN EQ_TAC THENL
   [ALL_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[INT_RING `(a:int) * (b:int) + b * a = &0 <=> a * b = &0`;
              INT_ENTIRE] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&0 * &0 + --(&2) * (b:int) * b = --(&2)` THEN
    REWRITE_TAC[INT_RING `&0 * &0 + --(&2) * (b:int) * b = --(&2) <=>
                          (b - &1) * (b + &1) = &0`; INT_ENTIRE] THEN
    INT_ARITH_TAC;
    UNDISCH_TAC `(a:int) * a + --(&2) * &0 * &0 = --(&2)` THEN
    MP_TAC(SPEC `a:int` INT_LE_SQUARE) THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Scalar 2x2 matrices, and small powers equal to a scalar over an integral  *)
(* domain (Cayley-Hamilton: m^2 = t m - d, m^3 = (t^2 - d) m - t d and       *)
(* m^4 = (t^3 - 2 t d) m - (t^2 d - d^2) for the trace t and determinant d). *)
(* ------------------------------------------------------------------------- *)

let ZSQRTD_RING_MATRIX_SCALAR = prove
 (`!d c. ring_matrix_scalar (zsqrtd_ring d) c:(int#int)^2^2 =
         ring_mat2 c (&0,&0) (&0,&0) c`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[RING_MAT2_EQ_SCALAR; ZSQRTD_RING]);;

let RING_MATRIX_SQUARE_SCALAR_2 = prove
 (`!r (m:A^2^2) s.
        integral_domain r /\ ring_matrix r m /\ s IN ring_carrier r /\
        ~(?x. m = ring_matrix_scalar r x) /\
        ring_matrix_mul r m m = ring_matrix_scalar r s
        ==> ring_matrix_trace r m = ring_0 r /\
            ring_neg r (ring_matrix_det r m) = s`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `e:A`; `s:A`] THEN
  REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_EXISTS_SCALAR] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (can (find_term is_eq) o concl))) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_TRACE_MAT2; RING_ADD;
               RING_MUL; RING_MATRIX_DET_MAT2; RING_MAT2_EQ_SCALAR;
               RING_MAT2_EQ; RING_0] THEN
  W(fun (asl,w) -> let th = INTEGRAL_DOMAIN_RULE w in
                   MATCH_ACCEPT_TAC th ORELSE MATCH_MP_TAC th) THEN
  ASM_REWRITE_TAC[]);;

let RING_MATRIX_CUBE_SCALAR_2 = prove
 (`!r (m:A^2^2) s.
        integral_domain r /\ ring_matrix r m /\ s IN ring_carrier r /\
        ~(?x. m = ring_matrix_scalar r x) /\
        ring_matrix_mul r m (ring_matrix_mul r m m) = ring_matrix_scalar r s
        ==> ring_mul r (ring_matrix_trace r m) (ring_matrix_trace r m) =
            ring_matrix_det r m /\
            ring_neg r (ring_mul r (ring_matrix_trace r m)
                                   (ring_matrix_det r m)) = s`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `e:A`; `s:A`] THEN
  REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_EXISTS_SCALAR] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (can (find_term is_eq) o concl))) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_TRACE_MAT2; RING_ADD;
               RING_MUL; RING_MATRIX_DET_MAT2; RING_MAT2_EQ_SCALAR;
               RING_MAT2_EQ; RING_0] THEN
  W(fun (asl,w) -> let th = INTEGRAL_DOMAIN_RULE w in
                   MATCH_ACCEPT_TAC th ORELSE MATCH_MP_TAC th) THEN
  ASM_REWRITE_TAC[]);;

let RING_MATRIX_POW4_SCALAR_2 = prove
 (`!r (m:A^2^2) s.
        integral_domain r /\ ring_matrix r m /\ s IN ring_carrier r /\
        ~(?x. m = ring_matrix_scalar r x) /\
        ring_matrix_mul r m (ring_matrix_mul r m (ring_matrix_mul r m m)) =
        ring_matrix_scalar r s
        ==> ring_mul r (ring_matrix_trace r m)
             (ring_sub r (ring_mul r (ring_matrix_trace r m)
                                     (ring_matrix_trace r m))
                         (ring_add r (ring_matrix_det r m)
                                     (ring_matrix_det r m))) = ring_0 r /\
            ring_sub r (ring_mul r (ring_matrix_det r m) (ring_matrix_det r m))
             (ring_mul r (ring_mul r (ring_matrix_trace r m)
                                     (ring_matrix_trace r m))
                         (ring_matrix_det r m)) = s`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `e:A`; `s:A`] THEN
  REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_EXISTS_SCALAR] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (can (find_term is_eq) o concl))) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_MUL] THEN
  W(fun (asl,w) ->
      let th = PART_MATCH (lhs o rand) RING_MATRIX_MUL_MAT2
                 (find_term (can (PART_MATCH (lhs o rand)
                                    RING_MATRIX_MUL_MAT2)) w) in
      MP_TAC th) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_ADD; RING_MUL;
               RING_MATRIX_DET_MAT2; RING_MAT2_EQ_SCALAR;
               RING_MAT2_EQ; RING_0] THEN
  W(fun (asl,w) -> let th = INTEGRAL_DOMAIN_RULE w in
                   MATCH_ACCEPT_TAC th ORELSE MATCH_MP_TAC th) THEN
  ASM_REWRITE_TAC[]);;

(* group_pow G x n for a numeral n, unfolded to group_mul and group_id.     *)
let LT_GROUP_POW_CONV =
  let th0,th1 = CONJ_PAIR group_pow in
  let rec conv tm =
    match strip_comb tm with
      (Const("group_pow",_),[_;_;n]) ->
        if dest_small_numeral n = 0 then REWR_CONV th0 tm
        else (RAND_CONV num_CONV THENC REWR_CONV th1 THENC
              RAND_CONV conv) tm
    | _ -> failwith "LT_GROUP_POW_CONV" in
  conv;;

let GENERAL_LINEAR_GROUP_POW_2_3_4 = prove
 (`!r (m:A^N^N).
        ring_matrix r m
        ==> group_pow (general_linear_group r) m 2 = ring_matrix_mul r m m /\
            group_pow (general_linear_group r) m 3 =
            ring_matrix_mul r m (ring_matrix_mul r m m) /\
            group_pow (general_linear_group r) m 4 =
            ring_matrix_mul r m (ring_matrix_mul r m (ring_matrix_mul r m m))`,
  REPEAT STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV LT_GROUP_POW_CONV) THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The reduction Z[sqrt -2] -> Z/3 sending sqrt -2 to -1.                    *)
(* ------------------------------------------------------------------------- *)

let lt_red = new_definition
 `lt_red (x:int#int) = (FST x - SND x) rem &3`;;

let LT_RED_HOMOMORPHISM = prove
 (`ring_homomorphism(zsqrtd_ring(--(&2)),integer_mod_ring 3) lt_red`,
  REWRITE_TAC[ring_homomorphism; ZSQRTD_RING; INTEGER_MOD_RING; SUBSET;
              FORALL_IN_IMAGE; IN_UNIV; FORALL_PAIR_THM; lt_red; FST; SND;
              INTEGER_MOD_RING_CARRIER_REM_EQ; INT_REM_REM] THEN
  REWRITE_TAC[INT_SUB_REFL; INT_REM_ZERO; INT_SUB_RZERO] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REM_DOWN_CONV) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let LT_RED_TRACE = prove
 (`!m:(int#int)^N^N.
        ring_matrix_trace (integer_mod_ring 3) (ring_matrix_map lt_red m) =
        lt_red(ring_matrix_trace (zsqrtd_ring(--(&2))) m)`,
  GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_TRACE_MAP THEN
  REWRITE_TAC[LT_RED_HOMOMORPHISM; RING_MATRIX_ZSQRTD_RING]);;

let LT_RED_DET = prove
 (`!m:(int#int)^N^N.
        ring_matrix_det (integer_mod_ring 3) (ring_matrix_map lt_red m) =
        lt_red(ring_matrix_det (zsqrtd_ring(--(&2))) m)`,
  GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_DET_MAP THEN
  REWRITE_TAC[LT_RED_HOMOMORPHISM; RING_MATRIX_ZSQRTD_RING]);;

let LT_RED_GL = prove
 (`!m:(int#int)^N^N.
        m IN group_carrier(general_linear_group(zsqrtd_ring(--(&2))))
        ==> ring_matrix_map lt_red m IN
            group_carrier(general_linear_group(integer_mod_ring 3))`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; LT_RED_DET] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
    EXISTS_TAC `zsqrtd_ring(--(&2))` THEN
    ASM_REWRITE_TAC[lt_red; INTEGER_MOD_RING_CARRIER_REM_EQ; INT_REM_REM];
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `zsqrtd_ring(--(&2))` THEN
    ASM_REWRITE_TAC[LT_RED_HOMOMORPHISM]]);;

let LT_RED_VALUES = prove
 (`lt_red(&0,&0) = &0 /\ lt_red(&1,&0) = &1 /\ lt_red(--(&1),&0) = &2 /\
   lt_red(&2,&0) = &2 /\ lt_red(--(&2),&0) = &1 /\
   lt_red(&0,&1) = &2 /\ lt_red(&0,--(&1)) = &1`,
  REWRITE_TAC[lt_red] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The explicit lifts S, T and the closure K48 of {1, S, T} under products.  *)
(* ------------------------------------------------------------------------- *)

let lt_slift = new_definition
 `lt_slift =
        (ring_mat2 (--(&1),&0) (&1,&0) (--(&1),&0) (&0,&0):(int#int)^2^2)`;;

let lt_tlift = new_definition
 `lt_tlift =
        (ring_mat2 (&1,&0) (--(&1),&0) (&0,--(&1)) (--(&1),&1):(int#int)^2^2)`;;

let lt_lift_closure = new_definition
 `lt_lift_closure =
        INTERS {s:(int#int)^2^2->bool |
                ring_matrix_1 (zsqrtd_ring(--(&2))) IN s /\
                lt_slift IN s /\ lt_tlift IN s /\
                !x y. x IN s /\ y IN s
                      ==> ring_matrix_mul (zsqrtd_ring(--(&2))) x y IN s}`;;

let LT_LIFT_CLOSURE_GENS = prove
 (`ring_matrix_1 (zsqrtd_ring(--(&2))) IN lt_lift_closure /\
   lt_slift IN lt_lift_closure /\ lt_tlift IN lt_lift_closure`,
  REWRITE_TAC[lt_lift_closure; IN_INTERS; IN_ELIM_THM] THEN SIMP_TAC[]);;

let LT_LIFT_CLOSURE_MUL = prove
 (`!x y. x IN lt_lift_closure /\ y IN lt_lift_closure
         ==> ring_matrix_mul (zsqrtd_ring(--(&2))) x y IN lt_lift_closure`,
  REWRITE_TAC[lt_lift_closure; IN_INTERS; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `t:(int#int)^2^2->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_SIMP_TAC[]);;

let LT_LIFT_CLOSURE_SUBSET_CLOSED = prove
 (`!s:(int#int)^2^2->bool.
        ring_matrix_1 (zsqrtd_ring(--(&2))) IN s /\
        (!y. y IN s
             ==> ring_matrix_mul (zsqrtd_ring(--(&2))) lt_slift y IN s) /\
        (!y. y IN s
             ==> ring_matrix_mul (zsqrtd_ring(--(&2))) lt_tlift y IN s)
        ==> lt_lift_closure SUBSET s`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; lt_lift_closure; IN_INTERS; IN_ELIM_THM] THEN
  X_GEN_TAC `M:(int#int)^2^2` THEN
  DISCH_THEN(MP_TAC o SPEC
   `{M:(int#int)^2^2 |
     !y. y IN (s:(int#int)^2^2->bool)
         ==> ring_matrix_mul (zsqrtd_ring(--(&2))) M y IN s}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_ZSQRTD_RING];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:(int#int)^2^2`; `z:(int#int)^2^2`] THEN
      STRIP_TAC THEN X_GEN_TAC `y:(int#int)^2^2` THEN DISCH_TAC THEN
      SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_ZSQRTD_RING] THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC
      `ring_matrix_1 (zsqrtd_ring(--(&2))):(int#int)^2^2`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_RID; RING_MATRIX_ZSQRTD_RING]]);;

let LT_LIFT_CLOSURE_SUBSET_GL = prove
 (`lt_lift_closure SUBSET
   group_carrier(general_linear_group(zsqrtd_ring(--(&2))))`,
  REWRITE_TAC[SUBSET; lt_lift_closure; IN_INTERS; IN_ELIM_THM] THEN
  X_GEN_TAC `M:(int#int)^2^2` THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `general_linear_group(zsqrtd_ring(--(&2))):
                  ((int#int)^2^2)group` GROUP_ID) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP];
    REWRITE_TAC[lt_slift; IN_GENERAL_LINEAR_GROUP_MAT2; IN_ZSQRTD_RING] THEN
    REWRITE_TAC[ring_unit; ring_sub; ZSQRTD_RING; IN_UNIV] THEN
    EXISTS_TAC `(&1:int,&0:int)` THEN CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[lt_tlift; IN_GENERAL_LINEAR_GROUP_MAT2; IN_ZSQRTD_RING] THEN
    REWRITE_TAC[ring_unit; ring_sub; ZSQRTD_RING; IN_UNIV] THEN
    EXISTS_TAC `(--(&1):int,&0:int)` THEN CONV_TAC INT_REDUCE_CONV;
    MP_TAC(ISPEC `general_linear_group(zsqrtd_ring(--(&2))):
                  ((int#int)^2^2)group` GROUP_MUL) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP]]);;

(* K48 is the set of these 48 matrices, words in S and T of length at most   *)
(* 6. Each is S or T times an earlier one (the list: the generator and the   *)
(* index of the earlier one, the identity being number 0), and the set is    *)
(* closed under left multiplication by S and T.                              *)
let LT_LIFT_CLOSURE_EXPLICIT = prove
 (`lt_lift_closure =
   {ring_mat2 (&1,&0) (&0,&0) (&0,&0) (&1,&0),
    ring_mat2 (-- &1,&0) (&1,&0) (-- &1,&0) (&0,&0),
    ring_mat2 (&1,&0) (-- &1,&0) (&0,-- &1) (-- &1,&1),
    ring_mat2 (&0,&0) (-- &1,&0) (&1,&0) (-- &1,&0),
    ring_mat2 (&0,&0) (&1,&0) (&1,&0) (&0,-- &1),
    ring_mat2 (-- &1,-- &1) (&0,&1) (-- &1,&0) (&1,&0),
    ring_mat2 (&1,&1) (&0,-- &1) (&2,&0) (-- &1,-- &1),
    ring_mat2 (-- &1,&0) (&0,&0) (-- &1,&1) (&1,&0),
    ring_mat2 (&1,&0) (-- &1,-- &1) (&0,&0) (-- &1,&0),
    ring_mat2 (-- &1,&0) (&1,&1) (-- &1,&1) (&2,&0),
    ring_mat2 (&0,&1) (&1,-- &1) (&1,&1) (&0,-- &1),
    ring_mat2 (&0,-- &1) (-- &1,&1) (-- &1,&0) (&1,&1),
    ring_mat2 (&1,-- &1) (-- &1,&0) (-- &1,-- &1) (&0,&1),
    ring_mat2 (-- &1,&1) (&1,&0) (&0,&1) (&1,&0),
    ring_mat2 (&0,&1) (&1,&0) (&1,&0) (&0,&0),
    ring_mat2 (&0,-- &1) (-- &1,&0) (-- &1,-- &1) (-- &1,&1),
    ring_mat2 (-- &1,&0) (&0,&1) (-- &1,&0) (&1,&1),
    ring_mat2 (&1,&0) (&0,-- &1) (&0,-- &1) (-- &1,&0),
    ring_mat2 (&0,&1) (&1,-- &1) (&1,&0) (-- &1,-- &1),
    ring_mat2 (&0,-- &1) (-- &1,&1) (-- &1,-- &1) (&0,&1),
    ring_mat2 (-- &1,&1) (&2,&0) (&0,&1) (&1,-- &1),
    ring_mat2 (&1,-- &1) (-- &2,&0) (-- &1,-- &1) (-- &1,&1),
    ring_mat2 (-- &2,&0) (&1,&1) (-- &1,&1) (&1,&0),
    ring_mat2 (&2,&0) (-- &1,-- &1) (&1,-- &1) (-- &2,&0),
    ring_mat2 (&1,&0) (&0,&0) (&1,-- &1) (-- &1,&0),
    ring_mat2 (-- &1,&0) (&0,&0) (&0,&0) (-- &1,&0),
    ring_mat2 (&1,-- &1) (-- &1,&0) (&0,-- &1) (-- &1,&0),
    ring_mat2 (-- &1,&1) (&1,&0) (&1,&1) (&0,-- &1),
    ring_mat2 (-- &1,&0) (&0,&1) (&0,&1) (&1,&0),
    ring_mat2 (&1,&0) (&0,-- &1) (&1,&0) (-- &1,-- &1),
    ring_mat2 (-- &1,-- &1) (-- &1,&1) (-- &1,&0) (&0,&1),
    ring_mat2 (&1,&1) (&1,-- &1) (&2,&0) (-- &1,-- &1),
    ring_mat2 (&1,-- &1) (-- &2,&0) (&0,-- &1) (-- &1,&1),
    ring_mat2 (-- &1,&1) (&2,&0) (&1,&1) (&1,-- &1),
    ring_mat2 (-- &1,&0) (&1,&0) (&0,&1) (&1,-- &1),
    ring_mat2 (&1,&0) (-- &1,&0) (&1,&0) (&0,&0),
    ring_mat2 (&1,&0) (-- &1,-- &1) (&1,-- &1) (-- &2,&0),
    ring_mat2 (-- &1,&0) (&1,&1) (&0,&0) (&1,&0),
    ring_mat2 (-- &2,&0) (&1,&1) (-- &1,&1) (&2,&0),
    ring_mat2 (&2,&0) (-- &1,-- &1) (&1,-- &1) (-- &1,&0),
    ring_mat2 (-- &1,-- &1) (-- &1,&1) (-- &2,&0) (&1,&1),
    ring_mat2 (&1,&1) (&1,-- &1) (&1,&0) (&0,-- &1),
    ring_mat2 (&0,-- &1) (-- &1,&0) (-- &1,&0) (&0,&0),
    ring_mat2 (&0,&1) (&1,&0) (&1,&1) (&1,-- &1),
    ring_mat2 (&0,&0) (-- &1,&0) (-- &1,&0) (&0,&1),
    ring_mat2 (&0,&0) (&1,&0) (-- &1,&0) (&1,&0),
    ring_mat2 (&1,&1) (&0,-- &1) (&1,&0) (-- &1,&0),
    ring_mat2 (-- &1,-- &1) (&0,&1) (-- &2,&0) (&1,&1)}`,
  let lt_one = REWRITE_RULE[ZSQRTD_RING_MATRIX_1]
                 (CONJUNCT1 LT_LIFT_CLOSURE_GENS)
  and lt_s = REWRITE_RULE[lt_slift] (CONJUNCT1(CONJUNCT2 LT_LIFT_CLOSURE_GENS))
  and lt_t = REWRITE_RULE[lt_tlift]
               (CONJUNCT2(CONJUNCT2 LT_LIFT_CLOSURE_GENS)) in
  let lt_step acc (c,i) =
    let lt_g = if c = "S" then lt_s else lt_t in
    acc @ [CONV_RULE (LAND_CONV ZSQRTD_RING_MAT2_MUL_CONV)
             (MATCH_MP LT_LIFT_CLOSURE_MUL (CONJ lt_g (el i acc)))] in
  let lt_mems = List.fold_left lt_step [lt_one]
   [("S",0); ("T",0); ("S",1); ("T",1); ("S",2); ("T",2); ("T",3); ("S",4);
   ("T",4); ("S",5); ("T",5); ("S",6); ("T",6); ("S",7); ("T",7); ("S",8);
   ("T",8); ("S",9); ("T",9); ("S",11); ("T",11); ("S",12); ("T",12);
   ("S",13); ("T",13); ("S",14); ("T",14); ("S",15); ("T",15); ("S",17);
   ("T",17); ("S",18); ("T",18); ("S",19); ("T",19); ("S",20); ("T",20);
   ("S",21); ("T",21); ("S",23); ("T",23); ("S",24); ("T",24); ("S",29);
   ("T",29); ("S",34); ("T",34)] in
  let lt_closed_tac =
    GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o
               REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY]) THEN
    REWRITE_TAC[lt_slift; lt_tlift] THEN
    CONV_TAC(LAND_CONV ZSQRTD_RING_MAT2_MUL_CONV) THEN
    REWRITE_TAC[IN_INSERT] in
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC LT_LIFT_CLOSURE_SUBSET_CLOSED THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ZSQRTD_RING_MATRIX_1; IN_INSERT];
      lt_closed_tac;
      lt_closed_tac];
    REWRITE_TAC[SUBSET] THEN GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o
               REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY]) THEN
    REWRITE_TAC lt_mems]);;

(* ------------------------------------------------------------------------- *)
(* The reduction maps K48 onto GL2(F3), injectively.                         *)
(* ------------------------------------------------------------------------- *)

let LT_Z3_CARRIER_CASES = prove
 (`!a. a IN ring_carrier(integer_mod_ring 3) <=> a = &0 \/ a = &1 \/ a = &2`,
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN INT_ARITH_TAC);;

let LT_Z3_UNIT_NONZERO = prove
 (`!a. ring_unit (integer_mod_ring 3) a ==> ~(a = &0)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ring_unit; INTEGER_MOD_RING; INT_MUL_LZERO; INT_REM_ZERO] THEN
  CONV_TAC INT_REDUCE_CONV);;

let LT_GL2_F3_HAS_SIZE = prove
 (`group_carrier(general_linear_group(integer_mod_ring 3):(int^2^2)group)
   HAS_SIZE 48`,
  MP_TAC(ISPEC `integer_mod_ring 3` HAS_SIZE_GENERAL_LINEAR_GROUP_2) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_3] THEN
  SIMP_TAC[CARD_INTEGER_MOD_RING; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let LT_Z3_UNIT_CASES = prove
 (`!a. ring_unit (integer_mod_ring 3) a <=> a = &1 \/ a = &2`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LT_Z3_UNIT_NONZERO) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_unit]) THEN
    REWRITE_TAC[LT_Z3_CARRIER_CASES] THEN INT_ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[ring_unit; LT_Z3_CARRIER_CASES] THENL
     [EXISTS_TAC `&1:int`; EXISTS_TAC `&2:int`] THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV]);;

let LT_Z3_MAT2_MUL = prove
 (`!x1 x2 x3 x4 y1 y2 y3 y4:int.
     x1 IN ring_carrier(integer_mod_ring 3) /\
     x2 IN ring_carrier(integer_mod_ring 3) /\
     x3 IN ring_carrier(integer_mod_ring 3) /\
     x4 IN ring_carrier(integer_mod_ring 3) /\
     y1 IN ring_carrier(integer_mod_ring 3) /\
     y2 IN ring_carrier(integer_mod_ring 3) /\
     y3 IN ring_carrier(integer_mod_ring 3) /\
     y4 IN ring_carrier(integer_mod_ring 3)
     ==> ring_matrix_mul (integer_mod_ring 3)
           (ring_mat2 x1 x2 x3 x4) (ring_mat2 y1 y2 y3 y4) =
         ring_mat2 ((x1 * y1 + x2 * y3) rem &3) ((x1 * y2 + x2 * y4) rem &3)
                   ((x3 * y1 + x4 * y3) rem &3) ((x3 * y2 + x4 * y4) rem &3)`,
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_MOD_RING; RING_MAT2_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REM_DOWN_CONV) THEN REWRITE_TAC[]);;

(* Evaluates a product of two explicit matrices over Z/3 (entries 0..2).    *)
let LT_Z3_MAT2_MUL_CONV tm =
  let th = PART_MATCH (lhs o rand) LT_Z3_MAT2_MUL tm in
  let ath = EQT_ELIM((REWRITE_CONV[LT_Z3_CARRIER_CASES] THENC
                      INT_REDUCE_CONV THENC REWRITE_CONV[])
                     (lhand(concl th))) in
  CONV_RULE (RAND_CONV INT_REDUCE_CONV) (MP th ath);;

let LT_GL2_F3_ID = prove
 (`ring_matrix_1 (integer_mod_ring 3):int^2^2 =
   ring_mat2 (&1) (&0) (&0) (&1)`,
  REWRITE_TAC[RING_MATRIX_1_MAT2; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV);;

let LT_GL2_F3_NEG_IN = prove
 (`ring_mat2 (&2) (&0) (&0) (&2) IN
   group_carrier(general_linear_group(integer_mod_ring 3))`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
  REWRITE_TAC[LT_Z3_UNIT_CASES; LT_Z3_CARRIER_CASES; ring_sub;
              INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The classes of GL2(F3) other than +/-1, with their 3rd or 4th powers.    *)
let LT_GL2_F3_CLASSES = prove
 (`!x:int^2^2.
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ~(x = ring_matrix_1 (integer_mod_ring 3)) /\
        ~(x = ring_mat2 (&2) (&0) (&0) (&2))
        ==> ring_matrix_trace (integer_mod_ring 3) x = &0 /\
            group_pow (general_linear_group(integer_mod_ring 3)) x 4 =
            ring_matrix_1 (integer_mod_ring 3) \/
            ring_matrix_det (integer_mod_ring 3) x = &1 /\
            ring_matrix_trace (integer_mod_ring 3) x = &1 /\
            group_pow (general_linear_group(integer_mod_ring 3)) x 3 =
            ring_mat2 (&2) (&0) (&0) (&2) \/
            ring_matrix_det (integer_mod_ring 3) x = &1 /\
            ring_matrix_trace (integer_mod_ring 3) x = &2 /\
            group_pow (general_linear_group(integer_mod_ring 3)) x 3 =
            ring_matrix_1 (integer_mod_ring 3) \/
            ring_matrix_det (integer_mod_ring 3) x = &2 /\
            ~(ring_matrix_trace (integer_mod_ring 3) x = &0) /\
            group_pow (general_linear_group(integer_mod_ring 3)) x 4 =
            ring_mat2 (&2) (&0) (&0) (&2)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FORALL_RING_MAT2;
              RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[LT_Z3_CARRIER_CASES; IMP_CONJ] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC(ONCE_DEPTH_CONV LT_GROUP_POW_CONV) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2;
           LT_Z3_CARRIER_CASES] THEN
  REWRITE_TAC[LT_Z3_UNIT_CASES; RING_MAT2_EQ; ring_sub; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let LT_RED_ONTO_LIFT_CLOSURE = prove
 (`!g:int^2^2.
        ring_matrix (integer_mod_ring 3) g /\
        ~(ring_matrix_det (integer_mod_ring 3) g = &0)
        ==> ?M. M IN lt_lift_closure /\ ring_matrix_map lt_red M = g`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
  REWRITE_TAC[ring_sub; INTEGER_MOD_RING] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (a:int) b c d IN
    IMAGE (ring_matrix_map lt_red) lt_lift_closure`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]] THEN
  REWRITE_TAC[LT_LIFT_CLOSURE_EXPLICIT; IMAGE_CLAUSES; RING_MATRIX_MAP_MAT2;
              lt_red; FST; SND] THEN
  CONV_TAC(RAND_CONV INT_REDUCE_CONV) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[LT_Z3_CARRIER_CASES; IMP_CONJ] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[IN_INSERT]);;

let LT_RED_INJ_LIFT_CLOSURE = prove
 (`!M M'. M IN lt_lift_closure /\ M' IN lt_lift_closure /\
         ring_matrix_map lt_red M = ring_matrix_map lt_red M'
         ==> M = M'`,
  MP_TAC(ISPECL
   [`lt_lift_closure`;
    `group_carrier(general_linear_group(integer_mod_ring 3)):int^2^2->bool`;
    `ring_matrix_map lt_red:(int#int)^2^2->int^2^2`]
   SURJECTIVE_IFF_INJECTIVE_GEN) THEN
  MP_TAC LT_GL2_F3_HAS_SIZE THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE lt_lift_closure /\ CARD lt_lift_closure <= 48`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LT_LIFT_CLOSURE_EXPLICIT; FINITE_INSERT; FINITE_EMPTY] THEN
    MP_TAC(ISPEC (mk_list(dest_setenum(rhs(concl LT_LIFT_CLOSURE_EXPLICIT)),
                          `:(int#int)^2^2`)) CARD_SET_OF_LIST_LE) THEN
    REWRITE_TAC[set_of_list; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
        ==> ?M. M IN lt_lift_closure /\ ring_matrix_map lt_red M = x`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LT_RED_ONTO_LIFT_CLOSURE THEN
    ASM_SIMP_TAC[LT_Z3_UNIT_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_map lt_red) lt_lift_closure SUBSET
    group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[LT_RED_GL; LT_LIFT_CLOSURE_SUBSET_GL; SUBSET];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `(a:num) <= 48 /\ 48 <= a ==> a = 48`) THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS
     `CARD(IMAGE (ring_matrix_map lt_red) lt_lift_closure)` THEN
    ASM_SIMP_TAC[CARD_IMAGE_LE] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN ASM SET_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The section lt_lift_of of the reduction on K48 is a homomorphism.         *)
(* ------------------------------------------------------------------------- *)

let lt_lift_of = new_definition
 `lt_lift_of (x:int^2^2) =
        @M. M IN lt_lift_closure /\ ring_matrix_map lt_red M = x`;;

let LT_LIFT_OF = prove
 (`!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
       ==> lt_lift_of x IN lt_lift_closure /\
           ring_matrix_map lt_red (lt_lift_of x) = x`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[lt_lift_of] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC LT_RED_ONTO_LIFT_CLOSURE THEN
  ASM_SIMP_TAC[LT_Z3_UNIT_NONZERO]);;

let LT_LIFT_OF_HOMOMORPHISM = prove
 (`group_homomorphism (general_linear_group(integer_mod_ring 3),
                       general_linear_group(zsqrtd_ring(--(&2))))
                      lt_lift_of`,
  ASSUME_TAC LT_LIFT_OF THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[LT_LIFT_CLOSURE_SUBSET_GL; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (integer_mod_ring 3) (x:int^2^2) y IN
    group_carrier(general_linear_group(integer_mod_ring 3):(int^2^2)group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `general_linear_group(integer_mod_ring 3):(int^2^2)group`
      GROUP_MUL) THEN
    ASM_SIMP_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  MATCH_MP_TAC LT_RED_INJ_LIFT_CLOSURE THEN
  ASM_SIMP_TAC[LT_LIFT_CLOSURE_MUL] THEN
  MP_TAC(ISPECL [`zsqrtd_ring(--(&2))`; `integer_mod_ring 3`; `lt_red`;
                 `lt_lift_of x`; `lt_lift_of y`] RING_MATRIX_MAP_MUL) THEN
  REWRITE_TAC[LT_RED_HOMOMORPHISM; RING_MATRIX_ZSQRTD_RING] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

(* psi = lt_lift_of.                                                         *)
let LT_LIFT_SECTION_EXISTS = prove
 (`?psi:int^2^2->(int#int)^2^2.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi g) = g) /\
        (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> psi g IN lt_lift_closure)`,
  EXISTS_TAC `lt_lift_of` THEN
  REWRITE_TAC[LT_LIFT_OF_HOMOMORPHISM] THEN SIMP_TAC[LT_LIFT_OF]);;

(* ------------------------------------------------------------------------- *)
(* P16: the g in K48 with g T = T^n g for some n in {1,3,5,7} (the           *)
(* normalizer of <T> in K48), the set of these 16 matrices.                  *)
(* ------------------------------------------------------------------------- *)

let lt_p16 = new_definition
 `lt_p16 =
        {g | g IN lt_lift_closure /\
             ?n. n IN {1,3,5,7} /\
                 ring_matrix_mul (zsqrtd_ring(--(&2))) g lt_tlift =
                 ring_matrix_mul (zsqrtd_ring(--(&2)))
                   (group_pow (general_linear_group(zsqrtd_ring(--(&2))))
                              lt_tlift n) g}`;;

let LT_P16_EXPLICIT = prove
 (`lt_p16 =
   {ring_mat2 (&1,&0) (&0,&0) (&0,&0) (&1,&0),
    ring_mat2 (&1,&0) (-- &1,&0) (&0,-- &1) (-- &1,&1),
    ring_mat2 (&1,&1) (&0,-- &1) (&2,&0) (-- &1,-- &1),
    ring_mat2 (&1,&0) (-- &1,-- &1) (&0,&0) (-- &1,&0),
    ring_mat2 (-- &1,&1) (&1,&0) (&0,&1) (&1,&0),
    ring_mat2 (&1,&0) (&0,-- &1) (&0,-- &1) (-- &1,&0),
    ring_mat2 (-- &1,&1) (&2,&0) (&0,&1) (&1,-- &1),
    ring_mat2 (-- &1,&0) (&0,&0) (&0,&0) (-- &1,&0),
    ring_mat2 (&1,-- &1) (-- &1,&0) (&0,-- &1) (-- &1,&0),
    ring_mat2 (-- &1,&0) (&0,&1) (&0,&1) (&1,&0),
    ring_mat2 (&1,&1) (&1,-- &1) (&2,&0) (-- &1,-- &1),
    ring_mat2 (&1,-- &1) (-- &2,&0) (&0,-- &1) (-- &1,&1),
    ring_mat2 (-- &1,&0) (&1,&0) (&0,&1) (&1,-- &1),
    ring_mat2 (-- &1,&0) (&1,&1) (&0,&0) (&1,&0),
    ring_mat2 (-- &1,-- &1) (-- &1,&1) (-- &2,&0) (&1,&1),
    ring_mat2 (-- &1,-- &1) (&0,&1) (-- &2,&0) (&1,&1)}`,
  let lt_pow_conv =
    let lt_th0,lt_th1 = CONJ_PAIR group_pow in
    let rec lt_conv tm =
      (if dest_small_numeral(rand tm) = 0 then REWR_CONV lt_th0
       else RAND_CONV num_CONV THENC REWR_CONV lt_th1 THENC
            RAND_CONV lt_conv) tm in
    lt_conv in
  let lt_tpow n =
    (lt_pow_conv THENC
     REWRITE_CONV[GENERAL_LINEAR_GROUP; lt_tlift; ZSQRTD_RING_MATRIX_1] THENC
     DEPTH_CONV ZSQRTD_RING_MAT2_MUL_CONV)
    (mk_comb(`group_pow (general_linear_group(zsqrtd_ring(--(&2))))
                        lt_tlift`, mk_small_numeral n)) in
  let lt_tpows = map lt_tpow [1; 3; 5; 7] in
  let lt_decide_tac =
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; RIGHT_OR_DISTRIB; EXISTS_OR_THM;
                UNWIND_THM2] THEN
    REWRITE_TAC lt_tpows THEN REWRITE_TAC[lt_tlift] THEN
    CONV_TAC(DEPTH_CONV ZSQRTD_RING_MAT2_MUL_CONV) THEN
    REWRITE_TAC[RING_MAT2_EQ; PAIR_EQ] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[] in
  REWRITE_TAC[EXTENSION; lt_p16; IN_ELIM_THM; LT_LIFT_CLOSURE_EXPLICIT] THEN
  X_GEN_TAC `x:(int#int)^2^2` THEN EQ_TAC THENL
   [REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o
               REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY]) THEN
    lt_decide_tac;
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o
               REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY]) THEN
    (CONJ_TAC THENL [REWRITE_TAC[IN_INSERT]; lt_decide_tac])]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphic sections psi of the reduction: tr(psi x) by the classes of x  *)
(* (x = 1, x = -1, then C3: tr x = 0; C4: det 1, tr 1; C5: det 1, tr 2; C6:  *)
(* det 2), so any two sections have the same traces.                         *)
(* ------------------------------------------------------------------------- *)

let LT_SECTION_ID = prove
 (`!psi:int^2^2->(int#int)^2^2.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi
        ==> psi(ring_mat2 (&1) (&0) (&0) (&1)) =
            ring_mat2 (&1,&0) (&0,&0) (&0,&0) (&1,&0)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
             REWRITE_RULE[group_homomorphism]) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; LT_GL2_F3_ID; ZSQRTD_RING_MATRIX_1]);;

let LT_SECTION_POW = prove
 (`!psi:int^2^2->(int#int)^2^2 x.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3))
        ==> psi(group_pow (general_linear_group(integer_mod_ring 3)) x 3) =
            ring_matrix_mul (zsqrtd_ring(--(&2))) (psi x)
              (ring_matrix_mul (zsqrtd_ring(--(&2))) (psi x) (psi x)) /\
            psi(group_pow (general_linear_group(integer_mod_ring 3)) x 4) =
            ring_matrix_mul (zsqrtd_ring(--(&2))) (psi x)
              (ring_matrix_mul (zsqrtd_ring(--(&2))) (psi x)
                (ring_matrix_mul (zsqrtd_ring(--(&2))) (psi x) (psi x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
  SIMP_TAC[GENERAL_LINEAR_GROUP_POW_2_3_4; RING_MATRIX_ZSQRTD_RING]);;

let LT_SECTION_DET = prove
 (`!psi:int^2^2->(int#int)^2^2 x.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3))
        ==> (ring_matrix_det (integer_mod_ring 3) x = &1
             ==> ring_matrix_det (zsqrtd_ring(--(&2))) (psi x) = (&1,&0)) /\
            (ring_matrix_det (integer_mod_ring 3) x = &2
             ==> ring_matrix_det (zsqrtd_ring(--(&2))) (psi x) =
                 (--(&1),&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `lt_red(ring_matrix_det (zsqrtd_ring(--(&2)))
             ((psi:int^2^2->(int#int)^2^2) x)) =
    ring_matrix_det (integer_mod_ring 3) (x:int^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LT_RED_DET] THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (zsqrtd_ring(--(&2)))
      (ring_matrix_det (zsqrtd_ring(--(&2)))
         ((psi:int^2^2->(int#int)^2^2) x))`
  MP_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (general_linear_group(integer_mod_ring 3),
                          general_linear_group(zsqrtd_ring(--(&2))))
                         (psi:int^2^2->(int#int)^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:int^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[ZSQRTD_RING_UNIT_NEG2]] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `lt_red(ring_matrix_det (zsqrtd_ring(--(&2)))
             ((psi:int^2^2->(int#int)^2^2) x)) =
    ring_matrix_det (integer_mod_ring 3) (x:int^2^2)` THEN
  ASM_REWRITE_TAC[LT_RED_VALUES; PAIR_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let LT_SECTION_NEG = prove
 (`!psi:int^2^2->(int#int)^2^2.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x)
        ==> psi(ring_mat2 (&2) (&0) (&0) (&2)) =
            ring_mat2 (--(&1),&0) (&0,&0) (&0,&0) (--(&1),&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP LT_GL2_F3_NEG_IN) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (zsqrtd_ring(--(&2)))
      ((psi:int^2^2->(int#int)^2^2) (ring_mat2 (&2) (&0) (&0) (&2)))
      (psi (ring_mat2 (&2) (&0) (&0) (&2))) =
    ring_matrix_scalar (zsqrtd_ring(--(&2))) (&1,&0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`ring_mat2 (&2) (&0) (&0) (&2):int^2^2`;
      `ring_mat2 (&2) (&0) (&0) (&2):int^2^2`] o CONJUNCT2 o
      REWRITE_RULE[GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[LT_GL2_F3_NEG_IN; GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC(LAND_CONV(RAND_CONV LT_Z3_MAT2_MUL_CONV)) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP LT_SECTION_ID) THEN
    REWRITE_TAC[ZSQRTD_RING_MATRIX_SCALAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. (psi:int^2^2->(int#int)^2^2) (ring_mat2 (&2) (&0) (&0) (&2)) =
        ring_matrix_scalar (zsqrtd_ring(--(&2))) c`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`zsqrtd_ring(--(&2))`;
      `(psi:int^2^2->(int#int)^2^2) (ring_mat2 (&2) (&0) (&0) (&2))`;
      `(&1,&0):int#int`] RING_MATRIX_SQUARE_SCALAR_2) THEN
    ASM_REWRITE_TAC[ZSQRTD_RING_NEG2_DOMAIN; RING_MATRIX_ZSQRTD_RING;
                    IN_ZSQRTD_RING] THEN
    DISCH_THEN(MP_TAC o AP_TERM `lt_red` o CONJUNCT1) THEN
    REWRITE_TAC[GSYM LT_RED_TRACE] THEN ASM_REWRITE_TAC[ZSQRTD_RING] THEN
    SIMP_TAC[RING_MATRIX_TRACE_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[INTEGER_MOD_RING; LT_RED_VALUES] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ZSQRTD_RING_MATRIX_SCALAR] THEN
  SUBGOAL_THEN `ring_mul (zsqrtd_ring(--(&2))) c c = (&1,&0)` MP_TAC THENL
   [UNDISCH_TAC
     `ring_matrix_mul (zsqrtd_ring(--(&2)))
        ((psi:int^2^2->(int#int)^2^2) (ring_mat2 (&2) (&0) (&0) (&2)))
        (psi (ring_mat2 (&2) (&0) (&0) (&2))) =
      ring_matrix_scalar (zsqrtd_ring(--(&2))) (&1,&0)` THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; IN_ZSQRTD_RING] THEN
    REWRITE_TAC[ZSQRTD_RING_MATRIX_SCALAR; RING_MAT2_EQ] THEN SIMP_TAC[];
    REWRITE_TAC[ZSQRTD_RING_SQRT_1]] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_matrix_map lt_red
     ((psi:int^2^2->(int#int)^2^2) (ring_mat2 (&2) (&0) (&0) (&2))) =
    ring_mat2 (&2) (&0) (&0) (&2)` THEN
  ASM_REWRITE_TAC[ZSQRTD_RING_MATRIX_SCALAR; RING_MATRIX_MAP_MAT2; RING_MAT2_EQ;
                  LT_RED_VALUES] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let LT_SECTION_NONSCALAR = prove
 (`!psi:int^2^2->(int#int)^2^2 x.
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ~(x = ring_mat2 (&1) (&0) (&0) (&1)) /\
        ~(x = ring_mat2 (&2) (&0) (&0) (&2))
        ==> ~(?c. psi x = ring_matrix_scalar (zsqrtd_ring(--(&2))) c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `c:int#int`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int^2^2` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[ZSQRTD_RING_MATRIX_SCALAR; RING_MATRIX_MAP_MAT2;
                  LT_RED_VALUES] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `lt_red c IN ring_carrier(integer_mod_ring 3)` MP_TAC THENL
   [REWRITE_TAC[lt_red; INTEGER_MOD_RING_CARRIER_REM_EQ; INT_REM_REM];
    REWRITE_TAC[LT_Z3_CARRIER_CASES]] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [UNDISCH_TAC
     `ring_mat2 (&0) (&0) (&0) (&0) IN
      group_carrier(general_linear_group(integer_mod_ring 3))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[LT_Z3_UNIT_CASES; ring_sub; INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV;
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let LT_SECTION_TRACE_C3 = prove
 (`!psi:int^2^2->(int#int)^2^2 x.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ~(x = ring_mat2 (&1) (&0) (&0) (&1)) /\
        ~(x = ring_mat2 (&2) (&0) (&0) (&2)) /\
        group_pow (general_linear_group(integer_mod_ring 3)) x 4 =
        ring_mat2 (&1) (&0) (&0) (&1)
        ==> ring_matrix_trace (zsqrtd_ring(--(&2))) (psi x) = (&0,&0)`,
  let lt_zsqrtd_0 = prove
   (`ring_0 (zsqrtd_ring(--(&2))) = (&0,&0)`,
    REWRITE_TAC[ZSQRTD_RING]) in
  let lt_c3_arith = prove
   (`!t d:int#int.
          (d = (&1,&0) \/ d = (--(&1),&0)) /\
          ring_sub (zsqrtd_ring(--(&2))) (ring_mul (zsqrtd_ring(--(&2))) d d)
            (ring_mul (zsqrtd_ring(--(&2)))
               (ring_mul (zsqrtd_ring(--(&2))) t t) d) = (&1,&0)
          ==> ring_mul (zsqrtd_ring(--(&2))) t t = (&0,&0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    SPEC_TAC(`t:int#int`,`t:int#int`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; ZSQRTD_RING; ring_sub; PAIR_EQ; FST; SND] THEN
    REPEAT GEN_TAC THEN INT_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
         LT_SECTION_POW) THEN
  ASM_SIMP_TAC[LT_SECTION_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`zsqrtd_ring(--(&2))`; `(psi:int^2^2->(int#int)^2^2) x`;
                 `(&1,&0):int#int`] RING_MATRIX_POW4_SCALAR_2) THEN
  ASM_REWRITE_TAC[ZSQRTD_RING_NEG2_DOMAIN; RING_MATRIX_ZSQRTD_RING;
                  IN_ZSQRTD_RING; ZSQRTD_RING_MATRIX_SCALAR] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
           LT_SECTION_NONSCALAR) THEN
    ASM_REWRITE_TAC[ZSQRTD_RING_MATRIX_SCALAR];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_matrix_det (zsqrtd_ring(--(&2)))
      ((psi:int^2^2->(int#int)^2^2) x) = (&1,&0) \/
    ring_matrix_det (zsqrtd_ring(--(&2))) (psi x) = (--(&1),&0)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
           LT_SECTION_DET) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(x:int^2^2) IN
      group_carrier(general_linear_group(integer_mod_ring 3))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; LT_Z3_UNIT_CASES] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP lt_c3_arith) THEN
  MP_TAC(ISPECL [`zsqrtd_ring(--(&2))`;
     `ring_matrix_trace (zsqrtd_ring(--(&2))) ((psi:int^2^2->(int#int)^2^2) x)`;
     `ring_matrix_trace (zsqrtd_ring(--(&2))) ((psi:int^2^2->(int#int)^2^2) x)`]
     INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  REWRITE_TAC[ZSQRTD_RING_NEG2_DOMAIN; IN_ZSQRTD_RING; lt_zsqrtd_0] THEN
  MESON_TAC[]);;

let LT_SECTION_TRACE_C4 = prove
 (`!psi:int^2^2->(int#int)^2^2 x.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ~(x = ring_mat2 (&1) (&0) (&0) (&1)) /\
        ~(x = ring_mat2 (&2) (&0) (&0) (&2)) /\
        ring_matrix_det (integer_mod_ring 3) x = &1 /\
        group_pow (general_linear_group(integer_mod_ring 3)) x 3 =
        ring_mat2 (&2) (&0) (&0) (&2)
        ==> ring_matrix_trace (zsqrtd_ring(--(&2))) (psi x) =
            (&1,&0)`,
  let lt_c45_arith = prove
   (`!t:int#int.
          (ring_neg (zsqrtd_ring(--(&2)))
             (ring_mul (zsqrtd_ring(--(&2))) t (&1,&0)) = (--(&1),&0)
           ==> t = (&1,&0)) /\
          (ring_neg (zsqrtd_ring(--(&2)))
             (ring_mul (zsqrtd_ring(--(&2))) t (&1,&0)) = (&1,&0)
           ==> t = (--(&1),&0))`,
    REWRITE_TAC[FORALL_PAIR_THM; ZSQRTD_RING; PAIR_EQ; FST; SND] THEN
    REPEAT GEN_TAC THEN INT_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
         LT_SECTION_POW) THEN
  ASM_SIMP_TAC[LT_SECTION_NEG] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`zsqrtd_ring(--(&2))`; `(psi:int^2^2->(int#int)^2^2) x`;
                 `(--(&1),&0):int#int`] RING_MATRIX_CUBE_SCALAR_2) THEN
  ASM_REWRITE_TAC[ZSQRTD_RING_NEG2_DOMAIN; RING_MATRIX_ZSQRTD_RING;
                  IN_ZSQRTD_RING; ZSQRTD_RING_MATRIX_SCALAR] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
           LT_SECTION_NONSCALAR) THEN
    ASM_REWRITE_TAC[ZSQRTD_RING_MATRIX_SCALAR];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
         LT_SECTION_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[lt_c45_arith]);;

let LT_SECTION_TRACE_C5 = prove
 (`!psi:int^2^2->(int#int)^2^2 x.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ~(x = ring_mat2 (&1) (&0) (&0) (&1)) /\
        ~(x = ring_mat2 (&2) (&0) (&0) (&2)) /\
        ring_matrix_det (integer_mod_ring 3) x = &1 /\
        group_pow (general_linear_group(integer_mod_ring 3)) x 3 =
        ring_mat2 (&1) (&0) (&0) (&1)
        ==> ring_matrix_trace (zsqrtd_ring(--(&2))) (psi x) =
            (--(&1),&0)`,
  let lt_c45_arith = prove
   (`!t:int#int.
          (ring_neg (zsqrtd_ring(--(&2)))
             (ring_mul (zsqrtd_ring(--(&2))) t (&1,&0)) = (--(&1),&0)
           ==> t = (&1,&0)) /\
          (ring_neg (zsqrtd_ring(--(&2)))
             (ring_mul (zsqrtd_ring(--(&2))) t (&1,&0)) = (&1,&0)
           ==> t = (--(&1),&0))`,
    REWRITE_TAC[FORALL_PAIR_THM; ZSQRTD_RING; PAIR_EQ; FST; SND] THEN
    REPEAT GEN_TAC THEN INT_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
         LT_SECTION_POW) THEN
  ASM_SIMP_TAC[LT_SECTION_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`zsqrtd_ring(--(&2))`; `(psi:int^2^2->(int#int)^2^2) x`;
                 `(&1,&0):int#int`] RING_MATRIX_CUBE_SCALAR_2) THEN
  ASM_REWRITE_TAC[ZSQRTD_RING_NEG2_DOMAIN; RING_MATRIX_ZSQRTD_RING;
                  IN_ZSQRTD_RING; ZSQRTD_RING_MATRIX_SCALAR] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
           LT_SECTION_NONSCALAR) THEN
    ASM_REWRITE_TAC[ZSQRTD_RING_MATRIX_SCALAR];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
         LT_SECTION_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[lt_c45_arith]);;

let LT_SECTION_TRACE_C6 = prove
 (`!psi:int^2^2->(int#int)^2^2 x.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ~(x = ring_mat2 (&1) (&0) (&0) (&1)) /\
        ~(x = ring_mat2 (&2) (&0) (&0) (&2)) /\
        ring_matrix_det (integer_mod_ring 3) x = &2 /\
        group_pow (general_linear_group(integer_mod_ring 3)) x 4 =
        ring_mat2 (&2) (&0) (&0) (&2)
        ==> ring_matrix_trace (zsqrtd_ring(--(&2))) (psi x) =
            if ring_matrix_trace (integer_mod_ring 3) x = &1
            then (&0,--(&1)) else (&0,&1)`,
  let lt_c6_arith = prove
   (`!t:int#int.
          ring_sub (zsqrtd_ring(--(&2)))
            (ring_mul (zsqrtd_ring(--(&2))) (--(&1),&0) (--(&1),&0))
            (ring_mul (zsqrtd_ring(--(&2)))
               (ring_mul (zsqrtd_ring(--(&2))) t t) (--(&1),&0)) =
          (--(&1),&0)
          ==> ring_mul (zsqrtd_ring(--(&2))) t t = (--(&2),&0)`,
    REWRITE_TAC[FORALL_PAIR_THM; ZSQRTD_RING; ring_sub; PAIR_EQ; FST; SND] THEN
    REPEAT GEN_TAC THEN INT_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `lt_red(ring_matrix_trace (zsqrtd_ring(--(&2)))
             ((psi:int^2^2->(int#int)^2^2) x)) =
    ring_matrix_trace (integer_mod_ring 3) (x:int^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LT_RED_TRACE] THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
         LT_SECTION_POW) THEN
  ASM_SIMP_TAC[LT_SECTION_NEG] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`zsqrtd_ring(--(&2))`; `(psi:int^2^2->(int#int)^2^2) x`;
                 `(--(&1),&0):int#int`] RING_MATRIX_POW4_SCALAR_2) THEN
  ASM_REWRITE_TAC[ZSQRTD_RING_NEG2_DOMAIN; RING_MATRIX_ZSQRTD_RING;
                  IN_ZSQRTD_RING; ZSQRTD_RING_MATRIX_SCALAR] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
           LT_SECTION_NONSCALAR) THEN
    ASM_REWRITE_TAC[ZSQRTD_RING_MATRIX_SCALAR];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
         LT_SECTION_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o MATCH_MP lt_c6_arith) THEN
  REWRITE_TAC[ZSQRTD_RING_SQRT_NEG2] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `lt_red(ring_matrix_trace (zsqrtd_ring(--(&2)))
             ((psi:int^2^2->(int#int)^2^2) x)) =
    ring_matrix_trace (integer_mod_ring 3) (x:int^2^2)` THEN
  ASM_REWRITE_TAC[LT_RED_VALUES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let LT_SECTION_TRACE_EXPLICIT = prove
 (`!psi:int^2^2->(int#int)^2^2 x.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3))
        ==> ring_matrix_trace (zsqrtd_ring(--(&2))) (psi x) =
            if x = ring_mat2 (&1) (&0) (&0) (&1) then (&2,&0)
            else if x = ring_mat2 (&2) (&0) (&0) (&2) then (--(&2),&0)
            else if ring_matrix_trace (integer_mod_ring 3) x = &0 then (&0,&0)
            else if ring_matrix_det (integer_mod_ring 3) x = &1
            then (if ring_matrix_trace (integer_mod_ring 3) x = &1
                  then (&1,&0) else (--(&1),&0))
            else (if ring_matrix_trace (integer_mod_ring 3) x = &1
                  then (&0,--(&1)) else (&0,&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(x:int^2^2) = ring_mat2 (&1) (&0) (&0) (&1)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[LT_SECTION_ID] THEN
    SIMP_TAC[RING_MATRIX_TRACE_MAT2; IN_ZSQRTD_RING] THEN
    REWRITE_TAC[ZSQRTD_RING; FST; SND] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:int^2^2) = ring_mat2 (&2) (&0) (&0) (&2)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[LT_SECTION_NEG] THEN
    SIMP_TAC[RING_MATRIX_TRACE_MAT2; IN_ZSQRTD_RING] THEN
    REWRITE_TAC[ZSQRTD_RING; FST; SND; RING_MAT2_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `x:int^2^2` LT_GL2_F3_CLASSES) THEN
  ASM_REWRITE_TAC[LT_GL2_F3_ID] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC LT_SECTION_TRACE_C3;
    MATCH_MP_TAC LT_SECTION_TRACE_C4;
    MATCH_MP_TAC LT_SECTION_TRACE_C5;
    MATCH_MP_TAC LT_SECTION_TRACE_C6] THEN
  ASM_REWRITE_TAC[]);;

let LT_SECTION_TRACE_UNIQUE = prove
 (`!psi psi':int^2^2->(int#int)^2^2 x.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi' /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi' x) = x) /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3))
        ==> ring_matrix_trace (zsqrtd_ring(--(&2))) (psi x) =
            ring_matrix_trace (zsqrtd_ring(--(&2))) (psi' x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`psi':int^2^2->(int#int)^2^2`; `x:int^2^2`]
         LT_SECTION_TRACE_EXPLICIT) THEN
  MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `x:int^2^2`]
         LT_SECTION_TRACE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

let LT_SECTION_TRACE_LIFT_OF = prove
 (`!(psi:int^2^2->(int#int)^2^2) g.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi g) = g) /\
        g IN group_carrier(general_linear_group(integer_mod_ring 3))
        ==> ring_matrix_trace (zsqrtd_ring(--(&2))) (psi g) =
            ring_matrix_trace (zsqrtd_ring(--(&2))) (lt_lift_of g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LT_SECTION_TRACE_UNIQUE THEN
  ASM_REWRITE_TAC[LT_LIFT_OF_HOMOMORPHISM] THEN SIMP_TAC[LT_LIFT_OF]);;
