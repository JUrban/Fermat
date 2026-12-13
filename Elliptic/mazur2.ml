(* ========================================================================= *)
(* Mazur's torsion theorem over Q, the classical half, part 2: the           *)
(* exclusions that follow from modular curves of genus 1 and rank 0. No      *)
(* elliptic curve over Q has a rational point of order 14                    *)
(* (MAZUR_NO_ORDER_14) or 15 (MAZUR_NO_ORDER_15), and none has torsion       *)
(* containing Z/2 x Z/10 (MAZUR_NO_2X10) or Z/2 x Z/12 (MAZUR_NO_2X12);      *)
(* together MAZUR_EXCLUSIONS.                                                *)
(*                                                                           *)
(* Each case is reduced, through the Tate normal form and Kubert's           *)
(* families of mazur.ml, to the rational points of one of the curves         *)
(*   W10: y^2 = x^3 + 4x^2 - 16x,   W12: y^2 = x^3 - 4x^2 + 16x,             *)
(*   W14: y^2 = x^3 - 11x^2 + 32x,  W15: y^2 = x^3 + 17x^2 + 16x             *)
(* (X_1(2,10), X_1(2,12), X_1(14) and a quotient of X_1(15)), whose rational *)
(* points are determined by 2-isogeny descent with local obstructions and    *)
(* by reduction (W10_POINTS, W12_POINTS, W14_POINTS, W15_POINTS).            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/mazur.ml";;
needs "Elliptic/ectors.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_mazur2_iface = !the_interface;;
let ellport_mazur2_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The descent quartic of a point on y^2 = x^3 + a x^2 + b x.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A rational point (x,y) with x <> 0 has x = d m^2 / e^2 with d | b and m,  *)
(* e coprime, and then d m^4 + a m^2 e^2 + (b / d) e^4 is a square.          *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG2_QUARTIC = prove
 (`!a b:int x y.
        ~(b = &0) /\ rational x /\ rational y /\ ~(x = &0) /\
        y pow 2 = x pow 3 + real_of_int a * x pow 2 + real_of_int b * x
        ==> ?d m e n:int.
              d divides b /\ ~(e = &0) /\ coprime(m,e) /\
              x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2 /\
              n pow 2 = d * m pow 4 + a * m pow 2 * e pow 2 +
                        (b div d) * e pow 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `x:real`; `y:real`]
    RATIONAL_ISOG2_ALPHA_LEMMA) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `w:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(real_of_int d = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  MP_TAC(SPEC `w / real_of_int d` RATIONAL_COPRIME_FRAC) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RATIONAL_DIV THEN ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `e:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(real_of_int e = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`x * real_of_int d = w pow 2`;
      `w / real_of_int d = real_of_int m / real_of_int e`;
      `~(real_of_int d = &0)`; `~(real_of_int e = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int m = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2` THEN
    ASM_REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_MUL_RZERO; REAL_ENTIRE;
                    REAL_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_of_int b = real_of_int d * real_of_int(b div d)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_mul_th; GSYM int_eq] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[INT_MUL_DIV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `k = y * real_of_int e pow 3 / (real_of_int d * real_of_int m)` THEN
  SUBGOAL_THEN
   `k pow 2 = real_of_int d * real_of_int m pow 4 +
              real_of_int a * real_of_int m pow 2 * real_of_int e pow 2 +
              real_of_int(b div d) * real_of_int e pow 4`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    MAP_EVERY UNDISCH_TAC
     [`y pow 2 = x pow 3 + real_of_int a * x pow 2 + real_of_int b * x`;
      `x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2`;
      `real_of_int b = real_of_int d * real_of_int(b div d)`;
      `~(real_of_int d = &0)`; `~(real_of_int e = &0)`;
      `~(real_of_int m = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `integer k` MP_TAC THENL
   [MATCH_MP_TAC RATIONAL_SQUARE_INTEGER THEN CONJ_TAC THENL
     [EXPAND_TAC "k" THEN
      REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RATIONAL_MUL ORELSE
             MATCH_MP_TAC RATIONAL_DIV ORELSE MATCH_MP_TAC RATIONAL_POW) THEN
      ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT];
      ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC INTEGER_ADD ORELSE MATCH_MP_TAC INTEGER_MUL ORELSE
             MATCH_MP_TAC INTEGER_POW ORELSE CONJ_TAC) THEN
      REWRITE_TAC[INTEGER_REAL_OF_INT]];
    DISCH_THEN(ASSUME_TAC o MATCH_MP REAL_OF_INT_OF_REAL)] THEN
  MAP_EVERY EXISTS_TAC [`d:int`; `m:int`; `e:int`; `int_of_real k`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th]);;

(* ------------------------------------------------------------------------- *)
(* 2-isogeny descent with torsion images; the rational points of W14 and     *)
(* W15.                                                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The finiteness criterion EC_ISOG2_FINITE_POINTS asks for 2 psi(s) = O for *)
(* the points s of E' that represent the classes of alpha'. For W15 no such  *)
(* point has class 5 under any of its three 2-isogenies (on E' : y^2 =       *)
(* x^3 - 34 x^2 + 225 x the points of class 5 are (5,+-20), (45,+-180), with *)
(* psi of order 4); it is enough that psi(s) is a torsion point.             *)
(* ------------------------------------------------------------------------- *)

let SRB_ISOG2_FINITE_POINTS = prove
 (`!a b:int t0 s0.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\ FINITE t0 /\ FINITE s0 /\
        (!t. t IN t0
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        (!p. ec_curve(rational_field,&0,real_of_int a,&0,
                      real_of_int b,&0) p
             ==> ?t w. t IN t0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) p *
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t =
                       w pow 2) /\
        (!s. s IN s0
             ==> ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                          real_of_int a pow 2 - &4 * real_of_int b,&0) s /\
                 ?n. ~(n = 0) /\
                     group_pow (ec_group(rational_field,&0,real_of_int a,&0,
                                         real_of_int b,&0))
                      (ec_isog2_dual rational_field
                        (real_of_int a,real_of_int b) s) n = NONE) /\
        (!q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                      real_of_int a pow 2 - &4 * real_of_int b,&0) q
             ==> ?s w. s IN s0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) s =
                       w pow 2)
        ==> FINITE(group_carrier(ec_group(rational_field,&0,real_of_int a,&0,
                                          real_of_int b,&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] ISOG2_INT_HYPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] MORDELL_WEIL_ISOG2) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_FACTS) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,real_of_int a,&0,
                           real_of_int b,&0)` THEN
  ABBREV_TAC `H = ec_group(rational_field,&0,--(&2 * real_of_int a),&0,
                           real_of_int a pow 2 - &4 * real_of_int b,&0)` THEN
  ABBREV_TAC `fi = ec_isog2 rational_field (real_of_int a,real_of_int b)` THEN
  ABBREV_TAC
   `fd = ec_isog2_dual rational_field (real_of_int a,real_of_int b)` THEN
  DISCH_THEN(fun gth ->
    let ths = CONJUNCTS gth in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 5 ths; el 10 ths; el 11 ths] THEN
    let gr = REWRITE_RULE[IN] (end_itlist CONJ
              [el 1 ths; el 2 ths; el 3 ths; el 4 ths;
               el 6 ths; el 7 ths; el 8 ths; el 9 ths]) in
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(t0:(real#real)option->bool) SUBSET group_carrier G /\
      (s0:(real#real)option->bool) SUBSET group_carrier H /\
      (!t. t IN t0 ==> group_mul G t t = group_id G) /\
      (!s. s IN s0
           ==> ?n. ~(n = 0) /\
                   group_pow G
                    ((fd:(real#real)option->(real#real)option) s) n =
                   group_id G) /\
      (!y. y IN group_carrier G ==> fd(fi y) = group_mul G y y) /\
      (!y. y IN group_carrier G
           ==> ?t q. t IN t0 /\ q IN group_carrier H /\
                     y = group_mul G t (fd q)) /\
      (!q. q IN group_carrier H
           ==> ?s r. s IN IMAGE (group_inv H) s0 /\ r IN group_carrier G /\
                     q = group_mul H s (fi r))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[gr; SUBSET; IN_IMAGE] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `t:(real#real)option` THEN DISCH_TAC THEN
        REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
        X_GEN_TAC `s:(real#real)option` THEN DISCH_TAC THEN
        REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        X_GEN_TAC `s:(real#real)option` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `s:(real#real)option` o check (fun th ->
          can (find_term ((=) `group_pow (G:((real#real)option)group)`))
              (concl th))) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        X_GEN_TAC `y:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fi" THEN EXPAND_TAC "fd" THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `y:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fd" THEN
        MP_TAC(ISPECL [`a:int`; `b:int`; `t0:(real#real)option->bool`;
                       `y:(real#real)option`] EC_ISOG2_DUAL_COVER) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[IN] THEN MESON_TAC[];
        X_GEN_TAC `q:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fi" THEN
        MP_TAC(ISPECL [`a:int`; `b:int`; `s0:(real#real)option->bool`;
                       `q:(real#real)option`] EC_ISOG2_COVER) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[IN] THEN MESON_TAC[]];
      ALL_TAC]) THEN
  MATCH_MP_TAC GROUP_FG_DOUBLING_FINITE THEN
  EXISTS_TAC `{group_mul G t ((fd:(real#real)option->(real#real)option)
                (group_inv H s)) | t IN t0 /\ s IN s0}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `group_homomorphism(H,G)
      (fd:(real#real)option->(real#real)option)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC GROUP_INV THEN ASM SET_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN
     `(t:(real#real)option) IN group_carrier G /\
      (s:(real#real)option) IN group_carrier H`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:(real#real)option` o check (fun th ->
      can (find_term ((=) `group_pow (G:((real#real)option)group)`))
          (concl th) &&
      can (find_term ((=) `group_id (G:((real#real)option)group)`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `2 * n` THEN ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV o check (fun th ->
      concl th = `group_homomorphism(H,G)
                   (fd:(real#real)option->(real#real)option)`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN `(fd:(real#real)option->(real#real)option) s IN
                  group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(H,G)
        (fd:(real#real)option->(real#real)option)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW] THEN
    SUBGOAL_THEN
     `group_pow G (t:(real#real)option) (2 * n) = group_id G /\
      group_pow G ((fd:(real#real)option->(real#real)option) s) (2 * n) =
      group_id G`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_2; GROUP_POW_ID];
        ONCE_REWRITE_TAC[MULT_SYM] THEN
        ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]];
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID]];
    X_GEN_TAC `x:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:((real#real)option)group`; `H:((real#real)option)group`;
                   `fi:(real#real)option->(real#real)option`;
                   `fd:(real#real)option->(real#real)option`;
                   `t0:(real#real)option->bool`;
                   `IMAGE (group_inv H) (s0:(real#real)option->bool)`;
                   `x:(real#real)option`] GROUP_ISOGENY_HALVING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(s0:(real#real)option->bool) SUBSET group_carrier H` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[GROUP_INV];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Local obstructions: N^2 = A M^4 + B M^2 e^2 + C e^4 forces p | M and      *)
(* p | e if A r1^4 + B r1^2 r2^2 + C r2^4 is not a square modulo q (p | q)   *)
(* for any residues r1, r2 not both divisible by p. SRB_RANGE_CONV           *)
(* expands !r. &0 <= r /\ r < &n ==> P r; SRB_QUARTIC_TAC q S proves such    *)
(* a statement from the set S of squares modulo q by enumeration.            *)
(* ------------------------------------------------------------------------- *)

let SRB_CONG_QUARTIC = prove
 (`!A B C m e m' e' q:int.
        (m' == m) (mod q) /\ (e' == e) (mod q)
        ==> (A * m' pow 4 + B * m' pow 2 * e' pow 2 + C * e' pow 4 ==
             A * m pow 4 + B * m pow 2 * e pow 2 + C * e pow 4) (mod q)`,
  INTEGER_TAC);;

let SRB_QUARTIC_LOCAL = prove
 (`!A B C p q (S:int->bool).
        &0 < q /\ p divides q /\
        (!r. &0 <= r /\ r < q ==> (r pow 2) rem q IN S) /\
        (!r1. &0 <= r1 /\ r1 < q
              ==> !r2. &0 <= r2 /\ r2 < q
                       ==> ~(r1 rem p = &0 /\ r2 rem p = &0)
                       ==> ~((A * r1 pow 4 + B * r1 pow 2 * r2 pow 2 +
                              C * r2 pow 4) rem q IN S))
        ==> !m e n. n pow 2 = A * m pow 4 + B * m pow 2 * e pow 2 +
                              C * e pow 4
                    ==> p divides m /\ p divides e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sq") (LABEL_TAC "rhs")))) THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `e:int`; `n:int`] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(q:int = &0)` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "sq" (MP_TAC o SPEC `n rem q`) THEN
  ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_POW_REM] THEN
  REMOVE_THEN "rhs" (MP_TAC o SPEC `m rem q`) THEN
  ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM] THEN
  DISCH_THEN(MP_TAC o SPEC `e rem q`) THEN
  ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM] THEN
  SUBGOAL_THEN
   `(m rem q) rem p = m rem p /\ (e rem q) rem p = e rem p /\
    (A * (m rem q) pow 4 + B * (m rem q) pow 2 * (e rem q) pow 2 +
     C * (e rem q) pow 4) rem q =
    (A * m pow 4 + B * m pow 2 * e pow 2 + C * e pow 4) rem q`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[INT_REM_EQ] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN EXISTS_TAC `q:int` THEN
      ASM_REWRITE_TAC[INT_REM_MOD_SELF];
      MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN EXISTS_TAC `q:int` THEN
      ASM_REWRITE_TAC[INT_REM_MOD_SELF];
      MATCH_MP_TAC SRB_CONG_QUARTIC THEN REWRITE_TAC[INT_REM_MOD_SELF]];
    REWRITE_TAC[INT_REM_EQ_0] THEN ASM_MESON_TAC[]]);;

let SRB_RANGE_CONV =
  let pth0 = prove
   (`!P. (!r:int. &0 <= r /\ r < &0 ==> P r) <=> T`,
    REWRITE_TAC[] THEN INT_ARITH_TAC)
  and pthsuc = prove
   (`!P n. (!r:int. &0 <= r /\ r < &(SUC n) ==> P r) <=>
           (!r. &0 <= r /\ r < &n ==> P r) /\ P(&n)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    REWRITE_TAC[INT_ARITH `r:int < &n + &1 <=> r < &n \/ r = &n`] THEN
    MESON_TAC[INT_POS]) in
  let base_conv = GEN_REWRITE_CONV I [pth0]
  and step_conv =
    BINDER_CONV(LAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV num_CONV)))) THENC
    GEN_REWRITE_CONV I [pthsuc] in
  let rec conv tm =
    (base_conv ORELSEC (step_conv THENC LAND_CONV conv)) tm in
  conv;;

let SRB_QUARTIC_TAC q s =
  MATCH_MP_TAC SRB_QUARTIC_LOCAL THEN MAP_EVERY EXISTS_TAC [q; s] THEN
  CONV_TAC(TOP_DEPTH_CONV SRB_RANGE_CONV THENC
           REWRITE_CONV[IN_INSERT; NOT_IN_EMPTY; GSYM INT_REM_EQ_0] THENC
           INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Lists of divisors: SRB_DIVISORS_TAC proves !d:int. d divides &N /\ h ==>  *)
(* d = d1 \/ ... for h either &0 < d (positive divisors) or ~(d = &0) (all   *)
(* divisors, each followed by its negative).                                 *)
(* ------------------------------------------------------------------------- *)

let SRB_DIVISORS_TAC =
  let pth = prove
   (`!d:int N. d divides &N /\ ~(N = 0)
               ==> !P. (!k. k < N + 1 ==> k divides N ==> P(&k) /\ P(--(&k)))
                       ==> P d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
    MP_TAC(SPECL [`d:int`; `N:num`] FLT4_INT_DIVISOR_ABS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `k < N + 1 <=> k <= N`] THEN
    SUBGOAL_THEN `d:int = &k \/ d = --(&k)` MP_TAC THENL
     [ASM_INT_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)] THEN
    SIMP_TAC[]) in
  fun (asl,w as gl) ->
    let d,body = dest_forall w in
    let ntm = rand(rand(lhand(lhand body))) in
    let pred = mk_abs(d,mk_imp(rand(lhand body),rand body)) in
    (GEN_TAC THEN STRIP_TAC THEN
     MP_TAC(SPECL [d; ntm] pth) THEN
     ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
     DISCH_THEN(MP_TAC o SPEC pred) THEN
     REWRITE_TAC[] THEN ANTS_TAC THENL
      [CONV_TAC EXPAND_CASES_CONV THEN
       CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC INT_REDUCE_CONV;
       ASM_REWRITE_TAC[]]) gl;;

(* ------------------------------------------------------------------------- *)
(* The descent classes. For y^2 = x^3 + A x^2 + B x with x <> 0,             *)
(* EC_ISOG2_QUARTIC gives x e^2 = d m^2 with d | B, m, e coprime and the     *)
(* quartic in (m,e); x > 0 if x^2 + A x + B > 0 for x < 0 (SRB_POS_X), and   *)
(* then d > 0 (SRB_POS_D). If d alpha(t) = c^2 for a listed point t, then    *)
(* x alpha(t) = (c m / e)^2 (SRB_ALPHA_WITNESS).                             *)
(* ------------------------------------------------------------------------- *)

let SRB_CURVE_SOME = prove
 (`!A B x y.
        ec_curve(rational_field,&0,A,&0,B,&0) (SOME(x,y)) <=>
        rational x /\ rational y /\ y pow 2 = x pow 3 + A * x pow 2 + B * x`,
  REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN REPEAT GEN_TAC THEN
  REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN REAL_ARITH_TAC);;

let SRB_ALPHA_WITNESS = prove
 (`!e:int.
        ~(e = &0)
        ==> !x d m.
              x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2
              ==> !c u. real_of_int d * u = c pow 2
                        ==> x * u = (c * real_of_int m / real_of_int e) pow 2`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(real_of_int e = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2`;
    `real_of_int d * u = c pow 2`] THEN
  CONV_TAC REAL_FIELD);;

let SRB_POS_X = prove
 (`!A B x y.
        &0 < B /\ (A pow 2 < &4 * B \/ A <= &0) /\ ~(x = &0) /\
        y pow 2 = x pow 3 + A * x pow 2 + B * x
        ==> &0 < x`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < x pow 2 + A * x + B` ASSUME_TAC THENL
   [MP_TAC(SPEC `&2 * x + A` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
    MP_TAC(SPECL [`--A`; `--x`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`--x`; `x pow 2 + A * x + B`] REAL_LT_MUL) THEN
    MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC]);;

let SRB_POS_D = prove
 (`!x d m e:int.
        &0 < x /\ ~(e = &0) /\
        x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2
        ==> &0 < d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[int_lt; int_of_num_th; GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < real_of_int e pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_POW_2] THEN
    ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `real_of_int e pow 2`] REAL_LT_MUL) THEN
  MP_TAC(SPECL [`--real_of_int d`; `real_of_int m pow 2`] REAL_LE_MUL) THEN
  MP_TAC(SPEC `real_of_int m` REAL_LE_POW_2) THEN
  ASM_REAL_ARITH_TAC);;

let SRB_DIVIDES_NZ = prove
 (`!d b:int. d divides b /\ ~(b = &0) ==> ~(d = &0)`,
  MESON_TAC[INT_DIVIDES_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* SRB_SIDE_TAC a b pos divth ts locals proves the class condition           *)
(*   !p. ec_curve(rational_field,&0,A,&0,B,&0) p                             *)
(*       ==> ?t w. t IN T /\ rational w /\ alpha p * alpha t = w pow 2       *)
(* (A, B the real forms of the integers a, b; ts the elements of T): after   *)
(* EC_ISOG2_QUARTIC, the sign of d (if pos) and the list divth of divisors   *)
(* of b, SRB_CASE_TAC takes t in ts with d alpha(t) = c^2 and w = c m / e,   *)
(* or refutes the quartic by one of the local lemmas and coprime(m,e).       *)
(* ------------------------------------------------------------------------- *)

let srb_isqrt n =
  let rec go c =
    if c * c > n then None else if c * c = n then Some c else go (c + 1) in
  if n < 0 then None else go 0;;

let srb_alpha bval t =
  match t with
    Const("NONE",_) -> 1
  | Comb(Const("SOME",_),xy) ->
      let x0 = SXB_INT_OF_LIT(fst(dest_pair xy)) in
      if x0 = 0 then bval else x0
  | _ -> failwith "srb_alpha";;

let srb_find_class k bval ts =
  try Some(tryfind (fun t ->
             match srb_isqrt(k * srb_alpha bval t) with
               Some c -> (t,c)
             | None -> failwith "srb_find_class") ts)
  with Failure _ -> None;;

let SRB_WITNESS0_TAC t c =
  MAP_EVERY EXISTS_TAC [t; mk_comb(`real_of_num`,mk_small_numeral c)] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ec_isog2_alpha;
              RATIONAL_FIELD_CLAUSES; RATIONAL_NUM] THEN
  CONV_TAC(REAL_RAT_REDUCE_CONV THENC REWRITE_CONV[] THENC
           REAL_RAT_REDUCE_CONV);;

let SRB_WITNESS_TAC t c =
  let ctm = mk_comb(`real_of_num`,mk_small_numeral c) in
  let wtm = mk_comb(mk_comb(`real_mul`,ctm),`real_of_int m / real_of_int e`) in
  MAP_EVERY EXISTS_TAC [t; wtm] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY];
    SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT];
    REWRITE_TAC[ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC(REAL_RAT_REDUCE_CONV THENC REWRITE_CONV[]) THEN
    FIRST_ASSUM(fun eth -> FIRST_ASSUM(fun qth ->
      MATCH_MP_TAC(MATCH_MP (MATCH_MP SRB_ALPHA_WITNESS eth) qth))) THEN
    REWRITE_TAC[int_neg_th; int_of_num_th] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV];;

let SRB_REFUTE_TAC locals =
  FIRST_ASSUM(fun cth -> FIRST_ASSUM(fun qth ->
    let cth' = REWRITE_RULE[INT_COPRIME] cth
    and qth' = CONV_RULE INT_REDUCE_CONV qth in
    FIRST(map (fun lem g -> MP_TAC(MATCH_MP cth' (MATCH_MP lem qth')) g)
              locals))) THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[];;

let SRB_CASE_TAC bval ts locals : tactic = fun (asl,w as gl) ->
  let pat = `x * real_of_int e pow 2 = real_of_int K * real_of_int m pow 2` in
  let eqn = find (fun th -> can (term_match [] pat) (concl th))
                 (map snd asl) in
  let k = SXB_INT_OF_LIT(rand(lhand(rand(concl eqn)))) in
  match srb_find_class k bval ts with
    Some(t,c) -> SRB_WITNESS_TAC t c gl
  | None -> SRB_REFUTE_TAC locals gl;;

let SRB_SIDE_TAC aint bint pos divth ts locals =
  let bval = SXB_INT_OF_LIT bint in
  let rtm t = rand(concl(REWRITE_CONV[int_of_num_th; int_neg_th]
                           (mk_comb(`real_of_int`,t)))) in
  let atm = rtm aint and btm = rtm bint in
  let wit v = match srb_find_class v bval ts with
                Some(t,c) -> SRB_WITNESS0_TAC t c
              | None -> failwith "SRB_SIDE_TAC: no class" in
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
              RATIONAL_FIELD_CLAUSES] THEN
  CONJ_TAC THENL [DISCH_TAC THEN wit 1; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  REWRITE_TAC[SRB_CURVE_SOME] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL [wit bval; ALL_TAC] THEN
  MP_TAC(SPECL [aint; bint; `x:real`; `y:real`] EC_ISOG2_QUARTIC) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN CONV_TAC INT_REDUCE_CONV THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `m:int`; `e:int`; `n:int`] THEN STRIP_TAC THEN
  (if pos then
     MP_TAC(SPECL [atm; btm; `x:real`; `y:real`] SRB_POS_X) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV; DISCH_TAC] THEN
     MP_TAC(SPECL [`x:real`; `d:int`; `m:int`; `e:int`] SRB_POS_D) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC
   else
     MP_TAC(SPECL [`d:int`; bint] SRB_DIVIDES_NZ) THEN
     ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN DISCH_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_DIVIDES_RNEG]) THEN
  MP_TAC(SPEC `d:int` divth) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  SRB_CASE_TAC bval ts locals;;

(* ------------------------------------------------------------------------- *)
(* The 2-torsion and dual-image conditions on explicit points.               *)
(* ------------------------------------------------------------------------- *)

let SRB_DUAL_CONV =
  let conv =
    REWRITE_CONV[ec_isog2_dual; o_THM; ec_isog2; ec_cov_point;
                 RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THENC
    REAL_RAT_REDUCE_CONV THENC REWRITE_CONV[] THENC
    SIMP_CONV[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THENC
    REAL_RAT_REDUCE_CONV in
  conv THENC conv;;

let SRB_POINTS_TAC =
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV SRB_DUAL_CONV) THEN
  REWRITE_TAC[SRB_CURVE_SOME; CONJUNCT1 ec_curve; CONJUNCT1 ec_add;
              EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES; RATIONAL_NUM;
              RATIONAL_NEG_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* W14: E: y^2 = x^3 - 11 x^2 + 32 x and E': y^2 = x^3 + 22 x^2 - 7 x. On E  *)
(* x > 0 and every positive divisor of 32 is a class of O or (0,0); on E'    *)
(* the classes -1 and 7 are excluded modulo 16.                              *)
(* ------------------------------------------------------------------------- *)

let SRB_W14_LOCAL = prove
 (`(!m e n:int.
        n pow 2 = --(&1) * m pow 4 + &22 * m pow 2 * e pow 2 + &7 * e pow 4
        ==> &2 divides m /\ &2 divides e) /\
   (!m e n:int.
        n pow 2 = &7 * m pow 4 + &22 * m pow 2 * e pow 2 + --(&1) * e pow 4
        ==> &2 divides m /\ &2 divides e)`,
  CONJ_TAC THEN SRB_QUARTIC_TAC `&16:int` `{&0:int,&1,&4,&9}`);;

let SRB_DIVISORS_32 = prove
 (`!d:int. d divides &32 /\ &0 < d
           ==> d = &1 \/ d = &2 \/ d = &4 \/ d = &8 \/ d = &16 \/ d = &32`,
  SRB_DIVISORS_TAC);;

let SRB_DIVISORS_7 = prove
 (`!d:int. d divides &7 /\ ~(d = &0)
           ==> d = &1 \/ d = --(&1) \/ d = &7 \/ d = --(&7)`,
  SRB_DIVISORS_TAC);;

let SRB_W14_ALPHA = prove
 (`!p. ec_curve(rational_field,&0,--(&11),&0,&32,&0) p
       ==> ?t w. t IN {NONE, SOME(&0,&0)} /\ rational w /\
                 ec_isog2_alpha rational_field (--(&11),&32) p *
                 ec_isog2_alpha rational_field (--(&11),&32) t = w pow 2`,
  SRB_SIDE_TAC `--(&11):int` `&32:int` true SRB_DIVISORS_32
   [`NONE:(real#real)option`; `SOME(&0,&0):(real#real)option`] []);;

let SRB_W14_ALPHA_DUAL = prove
 (`!q. ec_curve(rational_field,&0,&22,&0,--(&7),&0) q
       ==> ?s w. s IN {NONE, SOME(&0,&0)} /\ rational w /\
                 ec_isog2_alpha rational_field (&22,--(&7)) q *
                 ec_isog2_alpha rational_field (&22,--(&7)) s = w pow 2`,
  SRB_SIDE_TAC `&22:int` `--(&7):int` false SRB_DIVISORS_7
   [`NONE:(real#real)option`; `SOME(&0,&0):(real#real)option`]
   (CONJUNCTS SRB_W14_LOCAL));;

let SRB_W14_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,--(&11),&0,&32,&0)))`,
  MP_TAC(SPECL [`--(&11):int`; `&32:int`;
                `{NONE, SOME(&0:real,&0:real)}`;
                `{NONE, SOME(&0:real,&0:real)}`] EC_ISOG2_FINITE_POINTS) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(INT_REDUCE_CONV THENC REAL_RAT_REDUCE_CONV) THEN
  REWRITE_TAC[SRB_W14_ALPHA; SRB_W14_ALPHA_DUAL; FINITE_INSERT;
              FINITE_EMPTY] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN SRB_POINTS_TAC);;

(* ------------------------------------------------------------------------- *)
(* W15: E: y^2 = x^3 + 17 x^2 + 16 x and E': y^2 = x^3 - 34 x^2 + 225 x. On  *)
(* E the classes +-2 are excluded modulo 5; on E' x > 0, the class 5 is      *)
(* that of (5,20), whose dual image (4,-20) has order 4, and the classes 3   *)
(* and 15 are excluded modulo 9.                                             *)
(* ------------------------------------------------------------------------- *)

let SRB_W15_LOCAL = prove
 (`(!m e n:int.
        n pow 2 = &2 * m pow 4 + &17 * m pow 2 * e pow 2 + &8 * e pow 4
        ==> &5 divides m /\ &5 divides e) /\
   (!m e n:int.
        n pow 2 = --(&2) * m pow 4 + &17 * m pow 2 * e pow 2 +
                  --(&8) * e pow 4
        ==> &5 divides m /\ &5 divides e) /\
   (!m e n:int.
        n pow 2 = &8 * m pow 4 + &17 * m pow 2 * e pow 2 + &2 * e pow 4
        ==> &5 divides m /\ &5 divides e) /\
   (!m e n:int.
        n pow 2 = --(&8) * m pow 4 + &17 * m pow 2 * e pow 2 +
                  --(&2) * e pow 4
        ==> &5 divides m /\ &5 divides e)`,
  REPEAT CONJ_TAC THEN SRB_QUARTIC_TAC `&5:int` `{&0:int,&1,&4}`);;

let SRB_W15_LOCAL_DUAL = prove
 (`(!m e n:int.
        n pow 2 = &3 * m pow 4 + --(&34) * m pow 2 * e pow 2 + &75 * e pow 4
        ==> &3 divides m /\ &3 divides e) /\
   (!m e n:int.
        n pow 2 = &15 * m pow 4 + --(&34) * m pow 2 * e pow 2 + &15 * e pow 4
        ==> &3 divides m /\ &3 divides e) /\
   (!m e n:int.
        n pow 2 = &75 * m pow 4 + --(&34) * m pow 2 * e pow 2 + &3 * e pow 4
        ==> &3 divides m /\ &3 divides e)`,
  REPEAT CONJ_TAC THEN SRB_QUARTIC_TAC `&9:int` `{&0:int,&1,&4,&7}`);;

let SRB_DIVISORS_16 = prove
 (`!d:int. d divides &16 /\ ~(d = &0)
           ==> d = &1 \/ d = --(&1) \/ d = &2 \/ d = --(&2) \/
               d = &4 \/ d = --(&4) \/ d = &8 \/ d = --(&8) \/
               d = &16 \/ d = --(&16)`,
  SRB_DIVISORS_TAC);;

let SRB_DIVISORS_225 = prove
 (`!d:int. d divides &225 /\ &0 < d
           ==> d = &1 \/ d = &3 \/ d = &5 \/ d = &9 \/ d = &15 \/
               d = &25 \/ d = &45 \/ d = &75 \/ d = &225`,
  SRB_DIVISORS_TAC);;

let SRB_W15_ALPHA = prove
 (`!p. ec_curve(rational_field,&0,&17,&0,&16,&0) p
       ==> ?t w. t IN {NONE, SOME(&0,&0), SOME(--(&1),&0),
                       SOME(--(&16),&0)} /\
                 rational w /\
                 ec_isog2_alpha rational_field (&17,&16) p *
                 ec_isog2_alpha rational_field (&17,&16) t = w pow 2`,
  SRB_SIDE_TAC `&17:int` `&16:int` false SRB_DIVISORS_16
   [`NONE:(real#real)option`; `SOME(&0,&0):(real#real)option`;
    `SOME(--(&1),&0):(real#real)option`;
    `SOME(--(&16),&0):(real#real)option`]
   (CONJUNCTS SRB_W15_LOCAL));;

let SRB_W15_ALPHA_DUAL = prove
 (`!q. ec_curve(rational_field,&0,--(&34),&0,&225,&0) q
       ==> ?s w. s IN {NONE, SOME(&5,&20)} /\ rational w /\
                 ec_isog2_alpha rational_field (--(&34),&225) q *
                 ec_isog2_alpha rational_field (--(&34),&225) s = w pow 2`,
  SRB_SIDE_TAC `--(&34):int` `&225:int` true SRB_DIVISORS_225
   [`NONE:(real#real)option`; `SOME(&5,&20):(real#real)option`]
   (CONJUNCTS SRB_W15_LOCAL_DUAL));;

let SRB_W15_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,&17,&0,&16,&0)))`,
  MP_TAC(SPECL [`&17:int`; `&16:int`;
                `{NONE, SOME(&0:real,&0:real), SOME(--(&1),&0),
                  SOME(--(&16),&0)}`;
                `{NONE, SOME(&5:real,&20:real)}`] SRB_ISOG2_FINITE_POINTS) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(INT_REDUCE_CONV THENC REAL_RAT_REDUCE_CONV) THEN
  REWRITE_TAC[SRB_W15_ALPHA; SRB_W15_ALPHA_DUAL; FINITE_INSERT;
              FINITE_EMPTY] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [SRB_POINTS_TAC;
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV SRB_DUAL_CONV) THEN
    REWRITE_TAC[SRB_CURVE_SOME; CONJUNCT1 ec_curve; RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THENL
     [EXISTS_TAC `1`; EXISTS_TAC `4`] THEN
    REWRITE_TAC[ARITH_EQ] THEN
    (fun (asl,w as gl) ->
       let tm = find_term (fun t -> match t with
                  Comb(Comb(Const("group_pow",_),_),_) -> true
                | _ -> false) w in
       let n = dest_small_numeral(rand(lhand w)) in
       REWRITE_TAC[last(SXB_EC_POWERS tm n)] gl)]);;

(* ------------------------------------------------------------------------- *)
(* The torsion by reduction: every listed point has order dividing k, and    *)
(* there are as many points over F_p (W14: 6 over F_3; W15: 8 over F_7).     *)
(* ------------------------------------------------------------------------- *)

let SRB_TORSION_PT_TAC k : tactic = fun (asl,w as gl) ->
  let tm = find_term (fun t -> match t with
             Comb(Comb(Const("group_pow",_),_),_) -> true
           | _ -> false) w in
  (CONJ_TAC THENL
    [REWRITE_TAC[SRB_CURVE_SOME; CONJUNCT1 ec_curve; RATIONAL_NUM;
                 RATIONAL_NEG_EQ] THEN
     CONV_TAC REAL_RAT_REDUCE_CONV;
     EXISTS_TAC(mk_small_numeral k) THEN
     REWRITE_TAC[last(SXB_EC_POWERS tm k); ARITH_EQ]]) gl;;

let SRB_TORSION_TAC p k =
  let ptm = mk_small_numeral p in
  let pth = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,ptm))) in
  MATCH_MP_TAC EC_TORSION_FROM_REDUCTION_ODD THEN EXISTS_TAC ptm THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun t -> t THEN NO_TAC)
   [REWRITE_TAC[pth; ARITH_EQ];
    SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ];
    CONV_TAC(ONCE_DEPTH_CONV SXB_EC_DISC_CONV THENC
             ONCE_DEPTH_CONV SXB_RAT_PMULT_CONV) THEN REWRITE_TAC[];
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
    REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    SRB_TORSION_PT_TAC k;
    CONV_TAC(ONCE_DEPTH_CONV SXB_RAT_REDUCE_CONV THENC
             ONCE_DEPTH_CONV SXB_EC_CARD_MODP_CONV THENC
             RAND_CONV SXA_CARD_CONV THENC NUM_REDUCE_CONV)]);;

let SRB_W14_TORSION = prove
 (`{P | ec_curve(rational_field,&0,--(&11),&0,&32,&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,--(&11),&0,&32,&0)) P n =
            NONE} =
   {NONE, SOME(&0,&0), SOME(&4,&4), SOME(&4,--(&4)), SOME(&8,&8),
    SOME(&8,--(&8))}`,
  SRB_TORSION_TAC 3 6);;

let SRB_W15_TORSION = prove
 (`{P | ec_curve(rational_field,&0,&17,&0,&16,&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,&17,&0,&16,&0)) P n =
            NONE} =
   {NONE, SOME(&0,&0), SOME(--(&1),&0), SOME(--(&16),&0), SOME(--(&4),&12),
    SOME(--(&4),--(&12)), SOME(&4,&20), SOME(&4,--(&20))}`,
  SRB_TORSION_TAC 7 4);;

(* ------------------------------------------------------------------------- *)
(* The rational points.                                                      *)
(* ------------------------------------------------------------------------- *)

let W14_POINTS = prove
 (`ec_curve(rational_field,&0,--(&11),&0,&32,&0) =
  {NONE, SOME(&0,&0), SOME(&4,&4), SOME(&4,--(&4)), SOME(&8,&8),
   SOME(&8,--(&8))}`,
  MP_TAC(SPECL [`&0`; `--(&11)`; `&0`; `&32`; `&0`]
    EC_RATIONAL_FINITE_TORSION) THEN
  REWRITE_TAC[SRB_W14_FINITE; SRB_W14_TORSION; RATIONAL_NUM;
              RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
  CONV_TAC(LAND_CONV REAL_RAT_REDUCE_CONV) THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let W15_POINTS = prove
 (`ec_curve(rational_field,&0,&17,&0,&16,&0) =
  {NONE, SOME(&0,&0), SOME(--(&1),&0), SOME(--(&16),&0), SOME(--(&4),&12),
   SOME(--(&4),--(&12)), SOME(&4,&20), SOME(&4,--(&20))}`,
  MP_TAC(SPECL [`&0`; `&17`; `&0`; `&16`; `&0`]
    EC_RATIONAL_FINITE_TORSION) THEN
  REWRITE_TAC[SRB_W15_FINITE; SRB_W15_TORSION; RATIONAL_NUM;
              EC_DISC_ISOG2_FORM] THEN
  CONV_TAC(LAND_CONV REAL_RAT_REDUCE_CONV) THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The rational points of W10 and W12.                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Finiteness of E(Q) from a 2-isogeny descent whose second set of           *)
(* representatives consists of points of finite order on the isogenous       *)
(* curve (EC_ISOG2_FINITE_POINTS asks that their duals have order 2).        *)
(* ------------------------------------------------------------------------- *)

let SRA_GROUP_TORSION_LEMMA = prove
 (`!G H (f:A->B) t s k.
        abelian_group H /\ group_homomorphism(G,H) f /\
        t IN group_carrier H /\ group_mul H t t = group_id H /\
        s IN group_carrier G /\ group_pow G s k = group_id G
        ==> group_pow H (group_mul H t (f(group_inv G s))) (2 * k) =
            group_id H`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`s:A`; `k:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `(f:A->B) s IN group_carrier H` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GROUP_POW_MUL;
               GROUP_POW_2; GROUP_POW_ID] THEN
  ASM_SIMP_TAC[GSYM GROUP_INV_POW; GROUP_MUL_LID; GROUP_POW; GROUP_INV] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID; GROUP_INV_ID; GROUP_MUL_LID;
               GROUP_ID]);;

let SRA_EC_ISOG2_FINITE = prove
 (`!a b:int t0 s0.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\ FINITE t0 /\ FINITE s0 /\
        (!t. t IN t0
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        (!p. ec_curve(rational_field,&0,real_of_int a,&0,
                      real_of_int b,&0) p
             ==> ?t w. t IN t0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) p *
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t =
                       w pow 2) /\
        (!s. s IN s0
             ==> ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                          real_of_int a pow 2 - &4 * real_of_int b,&0) s /\
                 ?n. ~(n = 0) /\
                     group_pow (ec_group(rational_field,&0,
                                         --(&2 * real_of_int a),&0,
                                         real_of_int a pow 2 -
                                         &4 * real_of_int b,&0)) s n =
                     NONE) /\
        (!q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                      real_of_int a pow 2 - &4 * real_of_int b,&0) q
             ==> ?s w. s IN s0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) s =
                       w pow 2)
        ==> FINITE(group_carrier(ec_group(rational_field,&0,real_of_int a,&0,
                                          real_of_int b,&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] ISOG2_INT_HYPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] MORDELL_WEIL_ISOG2) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_FACTS) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,real_of_int a,&0,
                           real_of_int b,&0)` THEN
  ABBREV_TAC `H = ec_group(rational_field,&0,--(&2 * real_of_int a),&0,
                           real_of_int a pow 2 - &4 * real_of_int b,&0)` THEN
  ABBREV_TAC `fi = ec_isog2 rational_field (real_of_int a,real_of_int b)` THEN
  ABBREV_TAC
   `fd = ec_isog2_dual rational_field (real_of_int a,real_of_int b)` THEN
  DISCH_THEN(fun gth ->
    let ths = CONJUNCTS gth in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 5 ths; el 10 ths; el 11 ths] THEN
    let gr = REWRITE_RULE[IN] (end_itlist CONJ
              [el 1 ths; el 2 ths; el 3 ths; el 4 ths;
               el 6 ths; el 7 ths; el 8 ths; el 9 ths]) in
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(t0:(real#real)option->bool) SUBSET group_carrier G /\
      (s0:(real#real)option->bool) SUBSET group_carrier H /\
      (!t. t IN t0 ==> group_mul G t t = group_id G) /\
      (!s. s IN s0 ==> ?n. ~(n = 0) /\ group_pow H s n = group_id H) /\
      (!y. y IN group_carrier G ==> fd(fi y) = group_mul G y y) /\
      (!y. y IN group_carrier G
           ==> ?t q. t IN t0 /\ q IN group_carrier H /\
                     y = group_mul G t (fd q)) /\
      (!q. q IN group_carrier H
           ==> ?s r. s IN IMAGE (group_inv H) s0 /\ r IN group_carrier G /\
                     q = group_mul H s (fi r))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[gr; SUBSET; IN_IMAGE] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `t:(real#real)option` THEN DISCH_TAC THEN
        REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
        X_GEN_TAC `s:(real#real)option` THEN DISCH_TAC THEN
        REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        X_GEN_TAC `y:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fi" THEN EXPAND_TAC "fd" THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `y:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fd" THEN
        MP_TAC(ISPECL [`a:int`; `b:int`; `t0:(real#real)option->bool`;
                       `y:(real#real)option`] EC_ISOG2_DUAL_COVER) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[IN] THEN MESON_TAC[];
        X_GEN_TAC `q:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fi" THEN
        MP_TAC(ISPECL [`a:int`; `b:int`; `s0:(real#real)option->bool`;
                       `q:(real#real)option`] EC_ISOG2_COVER) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[IN] THEN MESON_TAC[]];
      ALL_TAC]) THEN
  MATCH_MP_TAC GROUP_FG_DOUBLING_FINITE THEN
  EXISTS_TAC `{group_mul G t ((fd:(real#real)option->(real#real)option)
                (group_inv H s)) | t IN t0 /\ s IN s0}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `group_homomorphism(H,G)
      (fd:(real#real)option->(real#real)option)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC GROUP_INV THEN ASM SET_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN
     `(t:(real#real)option) IN group_carrier G /\
      (s:(real#real)option) IN group_carrier H`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:(real#real)option` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_id(H:((real#real)option)group)`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `2 * k` THEN ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
    MATCH_MP_TAC SRA_GROUP_TORSION_LEMMA THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:((real#real)option)group`; `H:((real#real)option)group`;
                   `fi:(real#real)option->(real#real)option`;
                   `fd:(real#real)option->(real#real)option`;
                   `t0:(real#real)option->bool`;
                   `IMAGE (group_inv H) (s0:(real#real)option->bool)`;
                   `x:(real#real)option`] GROUP_ISOGENY_HALVING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(s0:(real#real)option->bool) SUBSET group_carrier H` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[GROUP_INV];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The 2-adic obstruction: N^2 = A M^4 + B M^2 e^2 + C e^4 has no solution   *)
(* with M, e coprime when 4 divides B and none of A, C and A + B + C is a    *)
(* square modulo 16. SRA_QUARTIC_RULE [A; B; C] instantiates it for integer  *)
(* literals, checking the side conditions by evaluation.                     *)
(* ------------------------------------------------------------------------- *)

let SRA_INT_ODD_SQUARE = prove
 (`!x:int. ~(&2 divides x) ==> ?q. x pow 2 = &8 * q + &1`,
  GEN_TAC THEN MP_TAC(SPECL [`x:int`; `&4:int`] INT_DIVISION) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  ABBREV_TAC `r = x rem &4` THEN ABBREV_TAC `k = x div &4` THEN
  REWRITE_TAC[INT_ARITH `&0:int <= r /\ r < &4 <=>
                         r = &0 \/ r = &1 \/ r = &2 \/ r = &3`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[int_divides] THENL
   [MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN EXISTS_TAC `&2 * k:int` THEN
    INT_ARITH_TAC;
    DISCH_TAC THEN EXISTS_TAC `&2 * k pow 2 + k:int` THEN INT_ARITH_TAC;
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN EXISTS_TAC `&2 * k + &1:int` THEN
    INT_ARITH_TAC;
    DISCH_TAC THEN EXISTS_TAC `&2 * k pow 2 + &3 * k + &1:int` THEN
    INT_ARITH_TAC]);;

let SRA_INT_ODD_FOURTH = prove
 (`!x:int. ~(&2 divides x) ==> ?q. x pow 4 = &16 * q + &1`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SRA_INT_ODD_SQUARE) THEN
  DISCH_THEN(X_CHOOSE_TAC `q:int`) THEN
  EXISTS_TAC `&4 * q pow 2 + q:int` THEN
  REWRITE_TAC[INT_ARITH `(x:int) pow 4 = (x pow 2) pow 2`] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let SRA_INT_SQUARE_MOD16 = prove
 (`!x:int. (x pow 2) rem &16 = &0 \/ (x pow 2) rem &16 = &1 \/
           (x pow 2) rem &16 = &4 \/ (x pow 2) rem &16 = &9`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  MP_TAC(SPECL [`x:int`; `&16:int`] INT_DIVISION) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SPEC_TAC(`x rem &16`,`r:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_LT] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let SRA_QUARTIC_2ADIC = prove
 (`!A B C:int.
        B rem &4 = &0 /\
        ~(A rem &16 = &0) /\ ~(A rem &16 = &1) /\
        ~(A rem &16 = &4) /\ ~(A rem &16 = &9) /\
        ~(C rem &16 = &0) /\ ~(C rem &16 = &1) /\
        ~(C rem &16 = &4) /\ ~(C rem &16 = &9) /\
        ~((A + B + C) rem &16 = &0) /\ ~((A + B + C) rem &16 = &1) /\
        ~((A + B + C) rem &16 = &4) /\ ~((A + B + C) rem &16 = &9)
        ==> !m e n. coprime(m,e)
                    ==> ~(n pow 2 = A * m pow 4 + B * m pow 2 * e pow 2 +
                                    C * e pow 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `?B1:int. B = &4 * B1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[INT_REM_EQ_0; int_divides]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&2 divides (m:int) /\ &2 divides (e:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&2:int` o GEN_REWRITE_RULE I [INT_COPRIME])
    THEN ASM_REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPEC `n:int` SRA_INT_SQUARE_MOD16) THEN
  SUBGOAL_THEN
   `((n:int) pow 2 == C) (mod &16) \/ (n pow 2 == A) (mod &16) \/
    (n pow 2 == A + &4 * B1 + C) (mod &16)`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM INT_REM_EQ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `&2 divides (m:int)` THENL
   [SUBGOAL_THEN `~(&2 divides (e:int))` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISJ1_TAC THEN
    UNDISCH_TAC `&2 divides (m:int)` THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `q:int` o MATCH_MP SRA_INT_ODD_FOURTH) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `A * k pow 4 + B1 * k pow 2 * e pow 2 + C * q:int` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `&2 divides (e:int)` THENL
   [DISJ2_TAC THEN DISJ1_TAC THEN
    UNDISCH_TAC `&2 divides (e:int)` THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:int` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `q:int` o MATCH_MP SRA_INT_ODD_FOURTH) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `(A:int) * q + B1 * m pow 2 * l pow 2 + C * l pow 4` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN
  MP_TAC(SPEC `m:int` SRA_INT_ODD_FOURTH) THEN
  MP_TAC(SPEC `e:int` SRA_INT_ODD_FOURTH) THEN
  MP_TAC(SPEC `m:int` SRA_INT_ODD_SQUARE) THEN
  MP_TAC(SPEC `e:int` SRA_INT_ODD_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `r2:int`) THEN DISCH_THEN(X_CHOOSE_TAC `r1:int`) THEN
  DISCH_THEN(X_CHOOSE_TAC `q2:int`) THEN DISCH_THEN(X_CHOOSE_TAC `q1:int`) THEN
  REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `A * q1 + B1 * (&16 * r1 * r2 + &2 * r1 + &2 * r2) +
              C * q2:int` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let SRA_QUARTIC_RULE tms =
  let th = SPECL tms SRA_QUARTIC_2ADIC in
  MP th (EQT_ELIM(INT_REDUCE_CONV(lhand(concl th))));;

(* ------------------------------------------------------------------------- *)
(* Divisors of 16, 48 and 80.                                                *)
(* ------------------------------------------------------------------------- *)

let SRA_INT_ABS_CASES = prove
 (`!d k:int. abs d = k ==> d = k \/ d = --k`,
  INT_ARITH_TAC);;

let SRA_INT_DIVIDES_16 = prove
 (`!d:int. d divides &16
           ==> d = &1 \/ d = --(&1) \/ d = &2 \/ d = --(&2) \/
               d = &4 \/ d = --(&4) \/ d = &8 \/ d = --(&8) \/
               d = &16 \/ d = --(&16)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:int`; `16`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(n:num) = 1 \/ n = 2 \/ n = 4 \/ n = 8 \/ n = 16` MP_TAC THENL
   [UNDISCH_TAC `n divides 16` THEN UNDISCH_TAC `n <= 16` THEN
    SPEC_TAC(`n:num`,`n:num`) THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= 16 <=> n < 17`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP SRA_INT_ABS_CASES) THEN
    CONV_TAC INT_REDUCE_CONV]);;

let SRA_INT_DIVIDES_48 = prove
 (`!d:int. d divides &48
           ==> d = &1 \/ d = --(&1) \/ d = &2 \/ d = --(&2) \/
               d = &3 \/ d = --(&3) \/ d = &4 \/ d = --(&4) \/
               d = &6 \/ d = --(&6) \/ d = &8 \/ d = --(&8) \/
               d = &12 \/ d = --(&12) \/ d = &16 \/ d = --(&16) \/
               d = &24 \/ d = --(&24) \/ d = &48 \/ d = --(&48)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:int`; `48`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(n:num) = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6 \/ n = 8 \/ n = 12 \/
    n = 16 \/ n = 24 \/ n = 48`
  MP_TAC THENL
   [UNDISCH_TAC `n divides 48` THEN UNDISCH_TAC `n <= 48` THEN
    SPEC_TAC(`n:num`,`n:num`) THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= 48 <=> n < 49`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP SRA_INT_ABS_CASES) THEN
    CONV_TAC INT_REDUCE_CONV]);;

let SRA_INT_DIVIDES_80 = prove
 (`!d:int. d divides &80
           ==> d = &1 \/ d = --(&1) \/ d = &2 \/ d = --(&2) \/
               d = &4 \/ d = --(&4) \/ d = &5 \/ d = --(&5) \/
               d = &8 \/ d = --(&8) \/ d = &10 \/ d = --(&10) \/
               d = &16 \/ d = --(&16) \/ d = &20 \/ d = --(&20) \/
               d = &40 \/ d = --(&40) \/ d = &80 \/ d = --(&80)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:int`; `80`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(n:num) = 1 \/ n = 2 \/ n = 4 \/ n = 5 \/ n = 8 \/ n = 10 \/ n = 16 \/
    n = 20 \/ n = 40 \/ n = 80`
  MP_TAC THENL
   [UNDISCH_TAC `n divides 80` THEN UNDISCH_TAC `n <= 80` THEN
    SPEC_TAC(`n:num`,`n:num`) THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= 80 <=> n < 81`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP SRA_INT_ABS_CASES) THEN
    CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The descent images: a point (x,y) with x <> 0 has class d, a divisor of   *)
(* b, with x e^2 = d m^2 and the quartic of EC_ISOG2_QUARTIC; so it is       *)
(* enough to cover each class d that has a solution. Classes d < 0 are       *)
(* impossible when x^2 + a x + b has no real root.                           *)
(* ------------------------------------------------------------------------- *)

let SRA_ALPHA_COVER = prove
 (`!a b:int t0.
        ~(b = &0) /\
        (?t w. t IN t0 /\ rational w /\
               ec_isog2_alpha rational_field (real_of_int a,real_of_int b) t =
               w pow 2) /\
        (?t w. t IN t0 /\ rational w /\
               real_of_int b *
               ec_isog2_alpha rational_field (real_of_int a,real_of_int b) t =
               w pow 2) /\
        (!d m e n x y.
             d divides b /\ ~(e = &0) /\ coprime(m,e) /\
             rational x /\ rational y /\ ~(x = &0) /\
             y pow 2 = x pow 3 + real_of_int a * x pow 2 +
                       real_of_int b * x /\
             x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2 /\
             n pow 2 = d * m pow 4 + a * m pow 2 * e pow 2 +
                       (b div d) * e pow 4
             ==> ?t w. t IN t0 /\ rational w /\
                       real_of_int d *
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t = w pow 2)
        ==> !p. ec_curve(rational_field,&0,real_of_int a,&0,
                         real_of_int b,&0) p
                ==> ?t w. t IN t0 /\ rational w /\
                          ec_isog2_alpha rational_field
                           (real_of_int a,real_of_int b) p *
                          ec_isog2_alpha rational_field
                           (real_of_int a,real_of_int b) t = w pow 2`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    REWRITE_TAC[CONJUNCT1 ec_isog2_alpha; RATIONAL_FIELD_CLAUSES;
                REAL_MUL_LID] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  REWRITE_TAC[EC_CURVE_RATIONAL_SOME; REAL_MUL_LZERO; REAL_ADD_RID] THEN
  STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2 ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `x:real`; `y:real`] EC_ISOG2_QUARTIC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `m:int`; `e:int`; `n:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`d:int`; `m:int`; `e:int`; `n:int`; `x:real`; `y:real`] o check
   (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(real#real)option` (X_CHOOSE_THEN `w:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`t:(real#real)option`; `w * real_of_int m / real_of_int e`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_MUL; RATIONAL_DIV; RATIONAL_REAL_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int e = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `(w:real) pow 2`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `real_of_int d * real_of_int m pow 2`)) THEN
  CONV_TAC REAL_FIELD);;

let SRA_POSITIVE_CLASS = prove
 (`!a b x y:real d m e:int.
        a pow 2 < &4 * b /\ ~(x = &0) /\
        y pow 2 = x pow 3 + a * x pow 2 + b * x /\ ~(e = &0) /\
        x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2
        ==> &0 < d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x`; `(x + a / &2) pow 2 + (b - a pow 2 / &4)`]
      REAL_LT_MUL) THEN
    MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `x + a / &2` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[int_lt; int_of_num_th] THEN
  SUBGOAL_THEN `&0 < x * real_of_int e pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_LT_POW_2] THEN
    ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`--(real_of_int d)`; `real_of_int m pow 2`] REAL_LE_MUL) THEN
  MP_TAC(SPEC `real_of_int m` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the classes: SRA_QUARTIC_TAC refutes a quartic assumption by  *)
(* SRA_QUARTIC_RULE, SRA_WITNESS_TAC tvals proves                            *)
(* ?t w. t IN t0 /\ rational w /\ c * alpha t = w pow 2 from a list of       *)
(* points t of t0 with their alpha values (integers), and SRA_CLASS_TAC      *)
(* closes a class goal by a false assumption or one of the two.              *)
(* SRA_TORSION_TAC proves                                                    *)
(* ?n. ~(n = 0) /\ group_pow G P n = NONE for explicit P, and                *)
(* SRA_POINT_FACT_TAC the hypotheses of SRA_EC_ISOG2_FINITE on t0 and s0.    *)
(* ------------------------------------------------------------------------- *)

let SRA_QUARTIC_TAC : tactic =
  let pat = `(n:int) pow 2 = A * m pow 4 + B * m pow 2 * e pow 2 +
                             C * e pow 4` in
  FIRST_ASSUM(fun th ->
    let i = term_match [] pat (concl th) in
    let qth = SRA_QUARTIC_RULE
                (map (instantiate i) [`A:int`; `B:int`; `C:int`]) in
    MP_TAC(SPECL (map (instantiate i) [`m:int`; `e:int`; `n:int`]) qth) THEN
    ASM_REWRITE_TAC[]);;

let SRA_WITNESS_TAC tvals : tactic = fun (asl,w as gl) ->
  let _,bod = dest_exists w in
  let _,bod2 = dest_exists bod in
  let ctm = lhand(lhs(rand(rand bod2))) in
  let cth = (REWRITE_CONV[int_of_num_th; int_neg_th] THENC
             REAL_RAT_REDUCE_CONV) ctm in
  let c = Num.int_of_num(rat_of_term(rhs(concl cth))) in
  let isqrt v =
    let rec isq k =
      if k * k > v then failwith "SRA_WITNESS_TAC"
      else if k * k = v then k else isq (k + 1) in
    isq 0 in
  let ttm,k = tryfind (fun (ttm,a) ->
    let v = c * a in
    if v <= 0 then failwith "SRA_WITNESS_TAC" else ttm,isqrt v) tvals in
  (MAP_EVERY EXISTS_TAC [ttm; mk_comb(`real_of_num`,mk_small_numeral k)] THEN
   REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ec_isog2_alpha;
               RATIONAL_FIELD_CLAUSES; int_of_num_th; int_neg_th;
               RATIONAL_NUM] THEN
   CONV_TAC(DEPTH_CONV REAL_RAT_EQ_CONV) THEN REWRITE_TAC[] THEN
   CONV_TAC REAL_RAT_REDUCE_CONV) gl;;

let SRA_CLASS_TAC tvals =
  FIRST [FIRST_ASSUM(CONTR_TAC o check ((=) `F` o concl));
         SRA_QUARTIC_TAC;
         SRA_WITNESS_TAC tvals];;

let SRA_TORSION_TAC : tactic = fun (asl,w as gl) ->
  let _,bod = dest_exists w in
  let gp = lhs(rand bod) in
  let g = rand(rator(rator gp)) and pt = rand(rator gp) in
  let cs = tl(striplist dest_pair (rand g)) in
  let ths = SXA_EC_POWERS cs pt in
  (EXISTS_TAC(mk_small_numeral(length ths - 1)) THEN
   REWRITE_TAC[last ths; ARITH_EQ]) gl;;

let SRA_POINT_FACT_TAC =
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
              NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun tac -> tac THEN NO_TAC)
   [CONV_TAC SXC_EC_CURVE_CONV;
    REWRITE_TAC[CONJUNCT1 ec_add; EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    SRA_TORSION_TAC]);;

(* ------------------------------------------------------------------------- *)
(* W10: y^2 = x^3 + 4x^2 - 16x, isogenous to y^2 = x^3 - 8x^2 + 80x. The     *)
(* classes 2, -2, 8, -8 (resp. 2, 8, 10, 40) are excluded at 2; the torsion  *)
(* has 6 points and so has W10 modulo 3.                                     *)
(* ------------------------------------------------------------------------- *)

let SRA_W10_COVER = prove
 (`!p. ec_curve(rational_field,&0,&4,&0,--(&16),&0) p
       ==> ?t w. t IN {NONE, SOME(&0,&0)} /\ rational w /\
                 ec_isog2_alpha rational_field (&4,--(&16)) p *
                 ec_isog2_alpha rational_field (&4,--(&16)) t = w pow 2`,
  let tvals = [`NONE:(real#real)option`,1; `SOME(&0:real,&0:real)`,-16] in
  MP_TAC(SPECL [`&4:int`; `--(&16):int`; `{NONE, SOME(&0:real,&0:real)}`]
    SRA_ALPHA_COVER) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC INT_REDUCE_CONV;
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`] THEN
    REWRITE_TAC[IN_INSERT; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES;
                RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    SRA_WITNESS_TAC tvals;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SRA_INT_DIVIDES_16 o
      REWRITE_RULE[INT_DIVIDES_RNEG]) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN
    SRA_CLASS_TAC tvals]);;

let SRA_W10_COVER2 = prove
 (`!q. ec_curve(rational_field,&0,--(&8),&0,&80,&0) q
       ==> ?s w. s IN {NONE, SOME(&0,&0)} /\ rational w /\
                 ec_isog2_alpha rational_field (--(&8),&80) q *
                 ec_isog2_alpha rational_field (--(&8),&80) s = w pow 2`,
  let tvals = [`NONE:(real#real)option`,1; `SOME(&0:real,&0:real)`,80] in
  MP_TAC(SPECL [`--(&8):int`; `&80:int`; `{NONE, SOME(&0:real,&0:real)}`]
    SRA_ALPHA_COVER) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC INT_REDUCE_CONV;
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`] THEN
    REWRITE_TAC[IN_INSERT; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES;
                RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    SRA_WITNESS_TAC tvals;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`--(&8)`; `&80`; `x:real`; `y:real`; `d:int`; `m:int`;
                  `e:int`] SRA_POSITIVE_CLASS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SRA_INT_DIVIDES_80 o
      REWRITE_RULE[INT_DIVIDES_RNEG]) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN
    SRA_CLASS_TAC tvals]);;

let SRA_W10_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,&4,&0,--(&16),&0)))`,
  MP_TAC(SPECL [`&4:int`; `--(&16):int`;
                `{NONE, SOME(&0:real,&0:real)}`;
                `{NONE, SOME(&0:real,&0:real)}`] SRA_EC_ISOG2_FINITE) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * &4) = --(&8)`;
              REAL_ARITH `&4 pow 2 - &4 * --(&16) = &80`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SRA_W10_COVER; SRA_W10_COVER2] THEN SRA_POINT_FACT_TAC);;

let SRA_W10_TORSION = prove
 (`{P | ec_curve(rational_field,&0,&4,&0,--(&16),&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,&4,&0,--(&16),&0)) P n =
            NONE} =
   {NONE, SOME(&0,&0), SOME(&4,&8), SOME(&4,--(&8)), SOME(--(&4),&8),
    SOME(--(&4),--(&8))}`,
  MATCH_MP_TAC EC_TORSION_FROM_REDUCTION_ODD THEN EXISTS_TAC `3` THEN
  REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM;
              FINITE_INSERT; FINITE_EMPTY] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun tac -> tac THEN NO_TAC)
   [CONV_TAC SXC_EC_CURVE_CONV; SRA_TORSION_TAC;
    CONV_TAC(RAND_CONV SXA_CARD_CONV) THEN SXC_EC_FACT_TAC;
    SXC_EC_FACT_TAC]));;

let W10_POINTS = prove
 (`ec_curve(rational_field,&0,&4,&0,--(&16),&0) =
  {NONE, SOME(&0,&0), SOME(&4,&8), SOME(&4,--(&8)), SOME(--(&4),&8),
   SOME(--(&4),--(&8))}`,
  REWRITE_TAC[GSYM SRA_W10_TORSION] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EC_RATIONAL_FINITE_TORSION THEN
  REWRITE_TAC[SRA_W10_FINITE; RATIONAL_NUM; RATIONAL_NEG_EQ;
              EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* W12: y^2 = x^3 - 4x^2 + 16x, isogenous to y^2 = x^3 + 8x^2 - 48x, whose   *)
(* points of order 4, (-4,16) and (12,48), have the classes -1 and 3. Every  *)
(* point of W12 is killed by 8 (the reduction mod 5 has 8 points), and the   *)
(* halves of the points of {O, (0,0), (4,8), (4,-8)} lie in that set: the    *)
(* x-coordinates of the halves of (4,8) are the roots of                     *)
(* (x^2 - 16x + 16)(x^2 + 16), and 3 is not a rational square.               *)
(* ------------------------------------------------------------------------- *)

let SRA_W12_COVER = prove
 (`!p. ec_curve(rational_field,&0,--(&4),&0,&16,&0) p
       ==> ?t w. t IN {NONE} /\ rational w /\
                 ec_isog2_alpha rational_field (--(&4),&16) p *
                 ec_isog2_alpha rational_field (--(&4),&16) t = w pow 2`,
  let tvals = [`NONE:(real#real)option`,1] in
  MP_TAC(SPECL [`--(&4):int`; `&16:int`; `{NONE:(real#real)option}`]
    SRA_ALPHA_COVER) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC INT_REDUCE_CONV;
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`] THEN
    REWRITE_TAC[IN_INSERT; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES;
                RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    SRA_WITNESS_TAC tvals;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`--(&4)`; `&16`; `x:real`; `y:real`; `d:int`; `m:int`;
                  `e:int`] SRA_POSITIVE_CLASS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SRA_INT_DIVIDES_16 o
      REWRITE_RULE[INT_DIVIDES_RNEG]) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN
    SRA_CLASS_TAC tvals]);;

let SRA_W12_COVER2 = prove
 (`!q. ec_curve(rational_field,&0,&8,&0,--(&48),&0) q
       ==> ?s w. s IN {NONE, SOME(&0,&0), SOME(--(&4),&16), SOME(&12,&48)} /\
                 rational w /\
                 ec_isog2_alpha rational_field (&8,--(&48)) q *
                 ec_isog2_alpha rational_field (&8,--(&48)) s = w pow 2`,
  let tvals = [`NONE:(real#real)option`,1; `SOME(&0:real,&0:real)`,-48;
               `SOME(--(&4):real,&16:real)`,-4;
               `SOME(&12:real,&48:real)`,12] in
  MP_TAC(SPECL [`&8:int`; `--(&48):int`;
                `{NONE, SOME(&0:real,&0:real), SOME(--(&4),&16),
                  SOME(&12,&48)}`] SRA_ALPHA_COVER) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC INT_REDUCE_CONV;
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`] THEN
    REWRITE_TAC[IN_INSERT; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES;
                RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    SRA_WITNESS_TAC tvals;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SRA_INT_DIVIDES_48 o
      REWRITE_RULE[INT_DIVIDES_RNEG]) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN
    SRA_CLASS_TAC tvals]);;

let SRA_W12_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,--(&4),&0,&16,&0)))`,
  MP_TAC(SPECL [`--(&4):int`; `&16:int`; `{NONE:(real#real)option}`;
                `{NONE, SOME(&0:real,&0:real), SOME(--(&4),&16),
                  SOME(&12,&48)}`] SRA_EC_ISOG2_FINITE) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * --(&4)) = &8`;
              REAL_ARITH `(--(&4)) pow 2 - &4 * &16 = --(&48)`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SRA_W12_COVER; SRA_W12_COVER2] THEN SRA_POINT_FACT_TAC);;

let SRA_RATIONAL_SQUARE_NE_3 = prove
 (`!u. rational u ==> ~(u pow 2 = &3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `u:real` RATIONAL_SQUARE_INTEGER) THEN
  ASM_REWRITE_TAC[INTEGER_CLOSED] THEN
  REWRITE_TAC[integer] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `&n pow 2 = &3` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[REAL_POW2_ABS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_EQ]] THEN
  DISJ_CASES_TAC(ARITH_RULE `n = 0 \/ n = 1 \/ 2 <= n`) THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPECL [`2`; `n:num`; `2`; `n:num`] LE_MULT2) THEN
    ASM_REWRITE_TAC[EXP_2] THEN ARITH_TAC]);;

let SRA_W12_HALVING = prove
 (`!Q. ec_curve(rational_field,&0,--(&4),&0,&16,&0) Q /\
       ec_add(rational_field,&0,--(&4),&0,&16,&0) Q Q IN
       {NONE, SOME(&0,&0), SOME(&4,&8), SOME(&4,--(&8))}
       ==> Q IN {NONE, SOME(&0,&0), SOME(&4,&8), SOME(&4,--(&8))}`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE
    [EC_CURVE_RATIONAL_SOME; REAL_MUL_LZERO; REAL_ADD_RID]) MP_TAC) THEN
  ASM_SIMP_TAC[EC_ADD_RATIONAL_A2A4; RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    SUBGOAL_THEN `y = &0` SUBST_ALL_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `x * ((x - &2) pow 2 + &12) = &0` MP_TAC THENL
     [UNDISCH_TAC `&0 pow 2 = x pow 3 + --(&4) * x pow 2 + &16 * x` THEN
      CONV_TAC REAL_RING;
      REWRITE_TAC[REAL_ENTIRE] THEN MP_TAC(SPEC `x - &2` REAL_LE_POW_2) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (TAUT
   `(a /\ b) \/ (c /\ d) \/ (c /\ e) ==> a \/ c`)) THEN
  SUBGOAL_THEN `~(y = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `(x - &4) * (x + &4) = &0` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`y pow 2 = x pow 3 + --(&4) * x pow 2 + &16 * x`;
        `((&3 * x pow 2 + &2 * --(&4) * x + &16) / (&2 * y)) pow 2 -
         --(&4) - (x + x) = &0`] THEN
      UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[REAL_ENTIRE; REAL_SUB_0; REAL_ARITH
       `x + &4 = &0 <=> x = --(&4)`] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
       [SUBGOAL_THEN `(y - &8) * (y + &8) = &0` MP_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
            lhs(concl th) = `(y:real) pow 2`)) THEN
          CONV_TAC REAL_RING;
          REWRITE_TAC[REAL_ENTIRE] THEN REAL_ARITH_TAC];
        MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          lhs(concl th) = `(y:real) pow 2`)) THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC]];
    MP_TAC(SPEC `(x - &8) / &4` SRA_RATIONAL_SQUARE_NE_3) THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
    SUBGOAL_THEN `(x pow 2 - &16 * x + &16) * (x pow 2 + &16) = &0`
    MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`y pow 2 = x pow 3 + --(&4) * x pow 2 + &16 * x`;
        `((&3 * x pow 2 + &2 * --(&4) * x + &16) / (&2 * y)) pow 2 -
         --(&4) - (x + x) = &4`] THEN
      UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[REAL_ENTIRE] THEN MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
      REWRITE_TAC[TAUT `p ==> q \/ r ==> s <=> p ==> (q ==> s) /\ (r ==> s)`]
      THEN REPEAT STRIP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          rand(concl th) = `&0`)) THEN CONV_TAC REAL_RING;
        ASM_REAL_ARITH_TAC]]]);;

let SRA_W12_EXPONENT = prove
 (`!Q. ec_curve(rational_field,&0,--(&4),&0,&16,&0) Q
       ==> group_pow (ec_group(rational_field,&0,--(&4),&0,&16,&0)) Q 8 =
           NONE`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `prime 5 /\ rat_pint 5 (&0) /\ rat_pint 5 (--(&4)) /\ rat_pint 5 (&16) /\
    ~rat_pmult 5 1 (ec_disc(rational_field,&0,--(&4),&0,&16,&0))`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN SXC_EC_FACT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`5`; `&0`; `--(&4)`; `&0`; `&16`; `&0`]
    EC_TORSION_REDUCTION_DIVIDES_ODD) THEN
  MP_TAC(SPECL [`5`; `&0`; `--(&4)`; `&0`; `&16`; `&0`]
    EC_REDUCE_GROUP_CARRIER) THEN
  MP_TAC(SPECL [`&0`; `--(&4)`; `&0`; `&16`; `&0`]
    EC_RATIONAL_FINITE_TORSION) THEN
  MP_TAC(SPECL [`&0`; `--(&4)`; `&0`; `&16`; `&0`] EC_RATIONAL_GROUP) THEN
  REWRITE_TAC[SRA_W12_FINITE; RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
  ASM_REWRITE_TAC[ARITH_EQ; EC_DISC_ISOG2_FORM] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV(RAND_CONV SXC_MODP_CARD_CONV))) THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `group_pow (ec_group(rational_field,&0,--(&4),&0,&16,&0)) Q
     (CARD(ec_curve(rational_field,&0,--(&4),&0,&16,&0))) = NONE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(rational_field,&0,--(&4),&0,&16,&0)`;
                   `Q:(real#real)option`] GROUP_POW_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[SRA_W12_FINITE] THEN ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,--(&4),&0,&16,&0)`;
                 `Q:(real#real)option`;
                 `CARD(ec_curve(rational_field,&0,--(&4),&0,&16,&0))`;
                 `k:num`] GROUP_POW_MUL) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC
   `group_id(ec_group(rational_field,&0,--(&4),&0,&16,&0)) = NONE` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GROUP_POW_ID]);;

let W12_POINTS = prove
 (`ec_curve(rational_field,&0,--(&4),&0,&16,&0) =
  {NONE, SOME(&0,&0), SOME(&4,&8), SOME(&4,--(&8))}`,
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `Q:(real#real)option` THEN
  EQ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[IN] THEN CONV_TAC SXC_EC_CURVE_CONV] THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN DISCH_TAC THEN
  MP_TAC(SPEC `Q:(real#real)option` SRA_W12_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&0`; `--(&4)`; `&0`; `&16`; `&0`] EC_RATIONAL_GROUP) THEN
  REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,--(&4),&0,&16,&0)` THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let cth = GEN_REWRITE_RULE (BINDER_CONV o RAND_CONV) [IN]
                (GEN_REWRITE_RULE I [EXTENSION] (el 1 ths)) in
    ASSUME_TAC cth THEN ASSUME_TAC(el 4 ths)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!R. ec_curve(rational_field,&0,--(&4),&0,&16,&0) R /\
        group_pow G R 2 IN
        {NONE, SOME(&0,&0), SOME(&4,&8), SOME(&4,--(&8))}
        ==> R IN {NONE, SOME(&0,&0), SOME(&4,&8), SOME(&4,--(&8))}`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SRA_W12_HALVING THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_pow G (R:(real#real)option) 2 IN
      {NONE, SOME(&0,&0), SOME(&4,&8), SOME(&4,--(&8))}` THEN
    ASM_SIMP_TAC[GROUP_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ec_curve(rational_field,&0,--(&4),&0,&16,&0) (group_pow G Q n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `group_pow G (Q:(real#real)option) n IN group_carrier G`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (group_pow G Q 4) 2 = group_pow G (Q:(real#real)option) 8 /\
    group_pow G (group_pow G Q 2) 2 = group_pow G (Q:(real#real)option) 4`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    CONV_TAC(LAND_CONV(RAND_CONV(REWR_CONV
     (ARITH_RULE `8 = 4 * 2`) ORELSEC REWR_CONV (ARITH_RULE `4 = 2 * 2`))))
    THEN MATCH_MP_TAC GROUP_POW_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPLICATE_TAC 3 (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[IN_INSERT]);;

(* ------------------------------------------------------------------------- *)
(* No torsion Z/2 x Z/10.                                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Isomorphisms preserve the number of points of order dividing n.           *)
(* ------------------------------------------------------------------------- *)

let SZA_ISOMORPHISM_POW_ID_CARD = prove
 (`!G H (f:A->B) n.
        group_isomorphism (G,H) f /\
        FINITE {x | x IN group_carrier G /\ group_pow G x n = group_id G}
        ==> CARD {y | y IN group_carrier H /\ group_pow H y n = group_id H} =
            CARD {x | x IN group_carrier G /\ group_pow G x n = group_id G}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier H /\ group_pow H y n = group_id H} =
    IMAGE (f:A->B)
     {x | x IN group_carrier G /\ group_pow G x n = group_id G}`
  SUBST1_TAC THENL
   [UNDISCH_TAC `group_isomorphism (G,H) (f:A->B)` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
      (LABEL_TAC "inj"))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
    FIRST_ASSUM(LABEL_TAC "pow" o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)
        MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXISTS_TAC `x:A` THEN
      ASM_REWRITE_TAC[] THEN REMOVE_THEN "inj" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_POW; GROUP_ID];
      DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
      CONJ_TAC THENL [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "pow" (MP_TAC o SPECL [`x:A`; `n:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    MESON_TAC[]]);;

let SZA_EC_TWO_TORSION_ISO = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 f.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        rational b1 /\ rational b2 /\ rational b3 /\ rational b4 /\
        rational b6 /\ ~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0) /\
        group_isomorphism (ec_group(rational_field,a1,a2,a3,a4,a6),
                           ec_group(rational_field,b1,b2,b3,b4,b6)) f
        ==> CARD {Q | ec_curve(rational_field,b1,b2,b3,b4,b6) Q /\
                      group_pow (ec_group(rational_field,b1,b2,b3,b4,b6))
                                Q 2 = NONE} =
            CARD {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                      group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                Q 2 = NONE}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `ec_group(rational_field,b1,b2,b3,b4,b6)`;
                 `f:(real#real)option->(real#real)option`; `2`]
    SZA_ISOMORPHISM_POW_ID_CARD) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  MP_TAC(SPECL [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `2`] EC_TORSION_CARD_LE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES; ARITH_EQ] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Full 2-torsion on Kubert's family for N = 10. The point 5P has            *)
(* x0 = -t^3 (t - 1) / (t^2 - 3t + 1), and p^2 - 16q is                      *)
(* (2t - 1)^5 (4t^2 - 2t - 1) / (t^2 - 3t + 1)^4.                            *)
(* ------------------------------------------------------------------------- *)

let SZA_TNF10_FULL2 = prove
 (`!b c t.
        rational t /\ ~(t pow 2 - &3 * t + &1 = &0) /\
        b = t pow 3 * (t - &1) * (&2 * t - &1) /
            (t pow 2 - &3 * t + &1) pow 2 /\
        c = --(t * (t - &1) * (&2 * t - &1)) / (t pow 2 - &3 * t + &1) /\
        ~(b = &0) /\ ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> (CARD {P | ec_curve(rational_field,&1 - c,--b,--b,&0,&0) P /\
                       group_pow (ec_group(rational_field,&1 - c,--b,--b,
                                           &0,&0)) P 2 = NONE} = 4 <=>
             ?u. rational u /\ u pow 2 = &8 * t pow 3 - &8 * t pow 2 + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&2 * t - &1 = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(b = &0)` THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`&1 - c`; `--b`; `--b`; `&0`; `&0`;
    `--(t pow 3 * (t - &1)) / (t pow 2 - &3 * t + &1)`;
    `--((&2 * t - &1) * (&4 * t pow 3 - &4 * t pow 2 - &2 * t + &1)) /
     (t pow 2 - &3 * t + &1) pow 2`;
    `t pow 3 * (t - &1) * (&2 * t - &1) pow 2 /
     (t pow 2 - &3 * t + &1) pow 3`] SKF_FULL2_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(RATIONAL_TAC THEN NO_TAC) THEN
    UNDISCH_TAC `~(t pow 2 - &3 * t + &1 = &0)` THEN CONV_TAC REAL_FIELD;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SKF_SQUARE_SCALE THEN
  EXISTS_TAC `(&2 * t - &1) pow 2 / (t pow 2 - &3 * t + &1) pow 2` THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    MAP_EVERY UNDISCH_TAC
     [`~(&2 * t - &1 = &0)`; `~(t pow 2 - &3 * t + &1 = &0)`] THEN
    CONV_TAC REAL_FIELD;
    UNDISCH_TAC `~(t pow 2 - &3 * t + &1 = &0)` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The rational points of y^2 = x^3 + 4x^2 - 16x give t = 0, 1/2 or 1.       *)
(* ------------------------------------------------------------------------- *)

let SZA_W10_PARAM = prove
 (`!t u. rational t /\ rational u /\
         u pow 2 = &8 * t pow 3 - &8 * t pow 2 + &1
         ==> t = &0 \/ t = &1 / &2 \/ t = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `SOME(&8 * t - &4,&8 * u) IN
    ec_curve(rational_field,&0,&4,&0,--(&16),&0)`
  MP_TAC THENL
   [REWRITE_TAC[IN; EC_CURVE_RATIONAL_SOME] THEN
    REPEAT CONJ_TAC THENL [RATIONAL_TAC; RATIONAL_TAC; ALL_TAC] THEN
    UNDISCH_TAC `u pow 2 = &8 * t pow 3 - &8 * t pow 2 + &1` THEN
    CONV_TAC REAL_RING;
    REWRITE_TAC[W10_POINTS; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* No Z/2 x Z/10.                                                            *)
(* ------------------------------------------------------------------------- *)

let MAZUR_NO_2X10 = prove
 (`!a1 a2 a3 a4 a6 P.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P = 10
        ==> ~(CARD {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                        group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                  Q 2 = NONE} = 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 2 = NONE) /\
    ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 3 = NONE)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_RATIONAL_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `P:(real#real)option`] TATE_NORMAL_FORM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`b:real`; `c:real`; `f:(real#real)option->(real#real)option`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_element_order (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                        (SOME(&0,&0)) = 10`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:(real#real)option->(real#real)option) P = SOME(&0,&0)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P =
      10` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:real`; `c:real`] KUBERT_10) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `&1 - c`; `--b`; `--b`; `&0`; `&0`;
                `f:(real#real)option->(real#real)option`]
    SZA_EC_TWO_TORSION_ISO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RATIONAL_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `t:real`] SZA_TNF10_FULL2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `u:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:real`; `u:real`] SZA_W10_PARAM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(b = &0)` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* No torsion Z/2 x Z/12.                                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The quartic s^2 = 12t^4 - 24t^3 + 20t^2 - 8t + 1 has no rational points   *)
(* with t <> 0, 1: Washington's map and [u,r,s,t] = [1,-8,4,-8] give the     *)
(* point (X,Y) of W12 below, and X = 0 or X = 4 leaves t = 0 or t = 1.       *)
(* ------------------------------------------------------------------------- *)

let SZB_W12_QUARTIC = prove
 (`!t u. rational t /\ rational u /\ ~(t = &0) /\ ~(t = &1)
         ==> ~(u pow 2 =
               (&2 * t pow 2 - &2 * t + &1) * (&6 * t pow 2 - &6 * t + &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `SOME((&8 * t pow 2 - &8 * t + &2 * u + &2) / t pow 2,
                    (--(&24) * t pow 3 + &40 * t pow 2 - (&8 * u + &24) * t +
                     &4 * u + &4) / t pow 3)`
    (REWRITE_RULE[EXTENSION] W12_POINTS)) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  REWRITE_TAC[IN; EC_CURVE_RATIONAL_SOME; option_DISTINCT; option_INJ;
              PAIR_EQ] THEN
  SUBGOAL_THEN
   `~((&8 * t pow 2 - &8 * t + &2 * u + &2) / t pow 2 = &0) /\
    ~((&8 * t pow 2 - &8 * t + &2 * u + &2) / t pow 2 = &4)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(t = &0)`; `~(t = &1)`;
      `u pow 2 =
       (&2 * t pow 2 - &2 * t + &1) * (&6 * t pow 2 - &6 * t + &1)`] THEN
    CONV_TAC REAL_FIELD;
    REPEAT CONJ_TAC THEN TRY RATIONAL_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`~(t = &0)`;
      `u pow 2 =
       (&2 * t pow 2 - &2 * t + &1) * (&6 * t pow 2 - &6 * t + &1)`] THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Kubert's family for N = 12 never has full rational 2-torsion. Here the    *)
(* point 6P has x0 = t (3t^2 - 3t + 1)/(t - 1) and                           *)
(* p^2 - 16 q = (2t - 1)^6 (2t^2 - 2t + 1)^3 (6t^2 - 6t + 1)/(t - 1)^12.     *)
(* ------------------------------------------------------------------------- *)

let SZB_TATE_12 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\
        group_element_order (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                            (SOME(&0,&0)) = 12
        ==> ~(CARD {P | ec_curve(rational_field,&1 - c,--b,--b,&0,&0) P /\
                        group_pow
                         (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                         P 2 = NONE} = 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] KUBERT_12) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(t - &1 = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(t = &1)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(t = &0) /\ ~(&2 * t - &1 = &0) /\
    ~(&2 * t pow 2 - &2 * t + &1 = &0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(b = &0)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div; REAL_ENTIRE; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`&1 - c`; `--b:real`; `--b:real`; `&0`; `&0`;
    `t * (&3 * t pow 2 - &3 * t + &1) / (t - &1)`;
    `(&2 * t - &1) * (&2 * t pow 2 - &2 * t + &1) *
     (&12 * t pow 4 - &20 * t pow 3 + &10 * t pow 2 - &1) / (t - &1) pow 6`;
    `--(t * (&2 * t - &1) pow 2 * (&2 * t pow 2 - &2 * t + &1) pow 2 *
        (&3 * t pow 2 - &3 * t + &1)) / (t - &1) pow 7`]
   SKF_FULL2_CARD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(RATIONAL_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(t - &1 = &0)` THEN CONV_TAC REAL_FIELD;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`(&2 * t - &1) pow 3 * (&2 * t pow 2 - &2 * t + &1) / (t - &1) pow 6`;
    `((&2 * t - &1) * (&2 * t pow 2 - &2 * t + &1) *
      (&12 * t pow 4 - &20 * t pow 3 + &10 * t pow 2 - &1) /
      (t - &1) pow 6) pow 2 -
     &16 * --(t * (&2 * t - &1) pow 2 * (&2 * t pow 2 - &2 * t + &1) pow 2 *
              (&3 * t pow 2 - &3 * t + &1)) / (t - &1) pow 7`;
    `(&2 * t pow 2 - &2 * t + &1) * (&6 * t pow 2 - &6 * t + &1)`]
   SKF_SQUARE_SCALE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RATIONAL_TAC;
      ASM_REWRITE_TAC[real_div; REAL_ENTIRE; REAL_POW_EQ_0; REAL_INV_EQ_0;
                      DE_MORGAN_THM; ARITH_EQ];
      UNDISCH_TAC `~(t - &1 = &0)` THEN CONV_TAC REAL_FIELD];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`] THEN
  X_GEN_TAC `u:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC SZB_W12_QUARTIC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* No elliptic curve over Q has torsion containing Z/2 x Z/12.               *)
(* ------------------------------------------------------------------------- *)

let MAZUR_NO_2X12 = prove
 (`!a1 a2 a3 a4 a6 P.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P = 12
        ==> ~(CARD {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                        group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                  Q 2 = NONE} = 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 2 = NONE) /\
    ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 3 = NONE)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_RATIONAL_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))]) THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `P:(real#real)option`] TATE_NORMAL_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (X_CHOOSE_THEN `c:real`
   (X_CHOOSE_THEN `f:(real#real)option->(real#real)option`
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `group_element_order (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                        (SOME(&0,&0)) = 12`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(real#real)option->(real#real)option) P = SOME(&0,&0)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {Q | ec_curve(rational_field,&1 - c,--b,--b,&0,&0) Q /\
              group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                        Q 2 = NONE} =
    CARD {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
              group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                        Q 2 = NONE}`
  (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC SZA_EC_TWO_TORSION_ISO THEN
    EXISTS_TAC `f:(real#real)option->(real#real)option` THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED];
    MATCH_MP_TAC SZB_TATE_12 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* No point of order 14.                                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* 7P and the condition 14P = O in the coordinates r = b / c,                *)
(* s = c^2 / (b - c) of the Tate normal form.                                *)
(* ------------------------------------------------------------------------- *)

let SZC_TNF_POW7_RS = prove
 (`!b c r s.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\
        rational r /\ rational s /\ b = r * s * (r - &1) /\ c = s * (r - &1) /\
        ~(r = s)
        ==> group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                      (SOME(&0,&0)) 7 =
            SOME(r * s * (s - &1) * (r - &1) * ((s - &2) * r + &1) /
                 (r - s) pow 2,
                 r pow 2 * s * (s - &1) pow 2 * (r - &1) pow 2 *
                 (r - s pow 2 + s - &1) / (r - s) pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `5`; `2`; `7`] SKC_TNF_POW_ADD) THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `r:real`; `s:real`] SKC_TNF_POW5_RS) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(r = &0) /\ ~(s = &0) /\ ~(r - &1 = &0) /\ ~(r - s = &0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(b = &0)` THEN UNDISCH_TAC `~(r:real = s)` THEN
    ASM_REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SKC_EC_ADD_CHORD THEN
  EXISTS_TAC `s * (r pow 2 - &3 * r + s + &1) / (r - s)` THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    RATIONAL_TAC;
    MAP_EVERY UNDISCH_TAC [`~(r = &0)`; `~(s = &0)`; `~(r - s = &0)`] THEN
    CONV_TAC REAL_RING;
    UNDISCH_TAC `~(r - s = &0)` THEN CONV_TAC REAL_FIELD;
    UNDISCH_TAC `~(r - s = &0)` THEN CONV_TAC REAL_FIELD;
    UNDISCH_TAC `~(r - s = &0)` THEN CONV_TAC REAL_FIELD]);;

let SZC_POW14_COND = prove
 (`!r s.
        ~(r = s)
        ==> r pow 2 * s * (s - &1) pow 2 * (r - &1) pow 2 *
            (r - s pow 2 + s - &1) / (r - s) pow 3 +
            r pow 2 * s * (s - &1) pow 2 * (r - &1) pow 2 *
            (r - s pow 2 + s - &1) / (r - s) pow 3 +
            (&1 - s * (r - &1)) * r * s * (s - &1) * (r - &1) *
            ((s - &2) * r + &1) / (r - s) pow 2 +
            --(r * s * (r - &1)) =
            --(r * s * (r - &1) pow 2 *
               ((s pow 3 - &5 * s pow 2 + &6 * s - &1) * r pow 2 +
                (s pow 4 - &3 * s pow 3 + &6 * s pow 2 - &7 * s + &1) * r +
                s)) / (r - s) pow 3`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(r - s = &0)` MP_TAC THENL
   [UNDISCH_TAC `~(r:real = s)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let SZC_TNF_POW14_RS = prove
 (`!b c r s.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0) /\
        rational r /\ rational s /\ b = r * s * (r - &1) /\ c = s * (r - &1) /\
        ~(r = s)
        ==> (group_pow (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
                       (SOME(&0,&0)) 14 = NONE <=>
             (s pow 3 - &5 * s pow 2 + &6 * s - &1) * r pow 2 +
             (s pow 4 - &3 * s pow 3 + &6 * s pow 2 - &7 * s + &1) * r + s =
             &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `7`; `7`; `14`] SKC_TNF_POW_ADD) THEN
  MP_TAC(SPECL [`b:real`; `c:real`; `r:real`; `s:real`] SZC_TNF_POW7_RS) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
  MP_TAC(SPECL [`r:real`; `s:real`] SZC_POW14_COND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(r = &0) /\ ~(s = &0) /\ ~(r - &1 = &0) /\ ~(r - s = &0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(b = &0)` THEN UNDISCH_TAC `~(r:real = s)` THEN
    ASM_REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[real_div; REAL_MUL_LNEG; REAL_NEG_EQ_0; REAL_ENTIRE;
                    REAL_INV_EQ_0; REAL_POW_EQ_0; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The rational points of the quartic w^2 = s^4 - 2 s^3 + 7 s^2 - 6 s + 1    *)
(* through W14, and the factor F14.                                          *)
(* ------------------------------------------------------------------------- *)

let SZC_QUARTIC = prove
 (`!s w. rational s /\ rational w /\
         w pow 2 = s pow 4 - &2 * s pow 3 + &7 * s pow 2 - &6 * s + &1
         ==> s = &0 \/ s = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s = &0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `SOME((&6 * s pow 2 - &6 * s + &2 * w + &2) / s pow 2,
         (--(&2) * s pow 3 + &14 * s pow 2 - (&6 * w + &18) * s +
          &4 * w + &4) / s pow 3) IN
    ec_curve(rational_field,&0,--(&11),&0,&32,&0)`
  MP_TAC THENL
   [REWRITE_TAC[IN; EC_CURVE_RATIONAL_SOME] THEN
    CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`w pow 2 = s pow 4 - &2 * s pow 3 + &7 * s pow 2 - &6 * s + &1`;
      `~(s = &0)`] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[W14_POINTS; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    MAP_EVERY UNDISCH_TAC
     [`w pow 2 = s pow 4 - &2 * s pow 3 + &7 * s pow 2 - &6 * s + &1`;
      `~(s = &0)`] THEN
    CONV_TAC REAL_FIELD]);;

let SZC_F14 = prove
 (`!r s. rational r /\ rational s /\
         (s pow 3 - &5 * s pow 2 + &6 * s - &1) * r pow 2 +
         (s pow 4 - &3 * s pow 3 + &6 * s pow 2 - &7 * s + &1) * r + s = &0
         ==> s = &0 \/ s = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s = &1` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SZC_QUARTIC THEN
  EXISTS_TAC
   `(&2 * (s pow 3 - &5 * s pow 2 + &6 * s - &1) * r +
     (s pow 4 - &3 * s pow 3 + &6 * s pow 2 - &7 * s + &1)) /
    (s - &1) pow 2` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RATIONAL_TAC;
    MAP_EVERY UNDISCH_TAC
     [`(s pow 3 - &5 * s pow 2 + &6 * s - &1) * r pow 2 +
       (s pow 4 - &3 * s pow 3 + &6 * s pow 2 - &7 * s + &1) * r + s = &0`;
      `~(s = &1)`] THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* No point of order 14 on the Tate normal form, and over Q.                 *)
(* ------------------------------------------------------------------------- *)

let SZC_TNF_NO_14 = prove
 (`!b c.
        rational b /\ rational c /\ ~(b = &0) /\
        ~(ec_disc(rational_field,&1 - c,--b,--b,&0,&0) = &0)
        ==> ~(group_element_order
               (ec_group(rational_field,&1 - c,--b,--b,&0,&0))
               (SOME(&0,&0)) = 14)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] TATE_NORMAL_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKB_TNF_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&1 - c,--b,--b,&0,&0)`;
                 `SOME(&0:real,&0:real)`] GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pow") THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKC_TNF_SMALL) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `c:real`] SKA_TATE_POW_7) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "no7" o REWRITE_RULE[] o
             CONV_RULE(ONCE_DEPTH_CONV DIVIDES_CONV)) THEN
  SUBGOAL_THEN
   `?r s. rational r /\ rational s /\ b = r * s * (r - &1) /\
          c = s * (r - &1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`b / c`; `c pow 2 / (b - c)`] THEN
    REPEAT CONJ_TAC THEN TRY RATIONAL_TAC THEN
    MAP_EVERY UNDISCH_TAC [`~(c = &0)`; `~(b:real = c)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `~(r = &0) /\ ~(s = &0) /\ ~(r - &1 = &0)` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `~(r * s * (r - &1) = &0)` THEN
    REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s = &1)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`r * s * (r - &1)`; `s * (r - &1)`; `r:real`; `s:real`]
      SKC_RS_BASIC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r:real = s)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "no7" MP_TAC THEN
    REWRITE_TAC[] THEN EXISTS_TAC `s:real` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`r * s * (r - &1)`; `s * (r - &1)`; `r:real`; `s:real`]
    SZC_TNF_POW14_RS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:real`; `s:real`] SZC_F14) THEN ASM_REWRITE_TAC[]);;

let MAZUR_NO_ORDER_14 = prove
 (`!a1 a2 a3 a4 a6 P.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))
        ==> ~(group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6))
                                  P = 14)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:(real#real)option`] GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `P:(real#real)option`] TATE_NORMAL_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC
   [`b:real`; `c:real`; `f:(real#real)option->(real#real)option`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:(real#real)option->(real#real)option`;
                 `ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `ec_group(rational_field,&1 - c,--b,--b,&0,&0)`;
                 `P:(real#real)option`]
                GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_MONOMORPHISM] THEN
  MATCH_MP_TAC SZC_TNF_NO_14 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* No point of order 15; the exclusions together.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* 5 is not the square of a rational number.                                 *)
(* ------------------------------------------------------------------------- *)

let SZD_NOT_SQUARE_5 = prove
 (`!w. rational w ==> ~(w pow 2 = &5)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `integer w` MP_TAC THENL
   [MATCH_MP_TAC RATIONAL_SQUARE_INTEGER THEN
    ASM_REWRITE_TAC[INTEGER_CLOSED];
    REWRITE_TAC[integer] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
  SUBGOAL_THEN `abs(w:real) pow 2 = &5` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_EQ; EXP_2] THEN DISCH_TAC THEN
  DISJ_CASES_TAC(ARITH_RULE `n <= 2 \/ 3 <= n`) THENL
   [MP_TAC(SPECL [`n:num`; `2`; `n:num`; `2`] LE_MULT2);
    MP_TAC(SPECL [`3`; `n:num`; `3`; `n:num`] LE_MULT2)] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* A rational point of order 3 is a root of the 3-division polynomial        *)
(* 3 x^4 + b2 x^3 + 3 b4 x^2 + 3 b6 x + b8: its double has the same x.       *)
(* ------------------------------------------------------------------------- *)

let SZD_ORDER3_PSI3 = prove
 (`!a1 a2 a3 a4 a6 x y.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        SOME(x,y) IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6))
                            (SOME(x,y)) = 3
        ==> rational x /\ rational y /\
            y pow 2 + a1 * x * y + a3 * y =
            x pow 3 + a2 * x pow 2 + a4 * x + a6 /\
            &3 * x pow 4 + (a1 pow 2 + &4 * a2) * x pow 3 +
            &3 * (&2 * a4 + a1 * a3) * x pow 2 +
            &3 * (a3 pow 2 + &4 * a6) * x +
            (a1 pow 2 * a6 + &4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 pow 2 -
             a4 pow 2) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `SOME(x:real,y:real)`] GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `3` th) THEN MP_TAC(SPEC `2` th)) THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `SOME(x:real,y:real)`] STN_GROUP_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rational x /\ rational y /\
    y pow 2 + a1 * x * y + a3 * y = x pow 3 + a2 * x pow 2 + a4 * x + a6`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:real,y:real) IN
      group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[IN; EC_CURVE_RATIONAL_SOME];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(&2 * y + a1 * x + a3 = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x,y))
                                               (SOME(x,y)) = NONE)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC STN_ADD_OPP THEN
    UNDISCH_TAC `&2 * y + a1 * x + a3 = &0` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?l. rational l /\
        l * (&2 * y + a1 * x + a3) =
        &3 * x pow 2 + &2 * a2 * x + a4 - a1 * y`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `(&3 * x pow 2 + &2 * a2 * x + a4 - a1 * y) /
      (&2 * y + a1 * x + a3)` THEN
    CONJ_TAC THENL [RATIONAL_TAC; ASM_SIMP_TAC[REAL_DIV_RMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) =
    SOME(l pow 2 + a1 * l - (a2 + x + x),
         --((l + a1) * (l pow 2 + a1 * l - (a2 + x + x)) + y - l * x) -
         a3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STN_ADD_TANGENT THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `l:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x,y))
     (ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y))) =
    NONE` THEN
  ASM_REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MAP_EVERY UNDISCH_TAC
   [`y pow 2 + a1 * x * y + a3 * y = x pow 3 + a2 * x pow 2 + a4 * x + a6`;
    `l * (&2 * y + a1 * x + a3) =
     &3 * x pow 2 + &2 * a2 * x + a4 - a1 * y`] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* On E(t,t): y^2 + (1 - t) x y - t y = x^3 - t x^2 the 3-division           *)
(* polynomial is x^3 (u^2 x^2 + 3 (u - 1)^2 x - (u - 1)^3) with t = u x; the *)
(* rational points of W15 leave four pairs (t,x), none of them with a        *)
(* rational y.                                                               *)
(* ------------------------------------------------------------------------- *)

let SZD_TX_CASES = prove
 (`!t x. rational t /\ rational x /\ ~(t = &0) /\
         &3 * x pow 4 + (t pow 2 - &6 * t + &1) * x pow 3 +
         &3 * (t pow 2 - t) * x pow 2 + &3 * t pow 2 * x - t pow 3 = &0
         ==> t = --(&1) / &8 /\ x = --(&1) / &6 \/
             t = &8 /\ x = --(&8) / &3 \/
             t = &1 / &2 /\ x = &1 / &4 \/
             t = --(&2) /\ x = --(&1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_CASES_TAC `x = &0` THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(t = &0)` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `?u. rational u /\ t = u * x`
   (X_CHOOSE_THEN `u:real` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
   [EXISTS_TAC `t / x` THEN CONJ_TAC THENL
     [RATIONAL_TAC; UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `u pow 2 * x pow 2 + &3 * (u - &1) pow 2 * x - (u - &1) pow 3 = &0`
  MP_TAC THENL
   [POP_ASSUM MP_TAC THEN UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_RING;
    DISCH_TAC] THEN
  SUBGOAL_THEN `~(u = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(u * x = &0)` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `u = &1` THENL
   [MAP_EVERY UNDISCH_TAC
     [`u = &1`; `~(x = &0)`;
      `u pow 2 * x pow 2 + &3 * (u - &1) pow 2 * x - (u - &1) pow 3 = &0`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SOME(&4 * u - &4,
         &4 * (&2 * u pow 2 * x + &3 * (u - &1) pow 2) / (u - &1)) IN
    ec_curve(rational_field,&0,&17,&0,&16,&0)`
  MP_TAC THENL
   [REWRITE_TAC[IN; EC_CURVE_RATIONAL_SOME] THEN REPEAT CONJ_TAC THENL
     [RATIONAL_TAC; RATIONAL_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(u = &1)`;
      `u pow 2 * x pow 2 + &3 * (u - &1) pow 2 * x - (u - &1) pow 3 = &0`] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[W15_POINTS; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    DISCH_TAC] THEN
  SUBGOAL_THEN `u = &3 / &4 \/ u = --(&3) \/ u = &2` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN MAP_EVERY UNDISCH_TAC [`~(u = &0)`; `~(u = &1)`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `u pow 2 * x pow 2 + &3 * (u - &1) pow 2 * x - (u - &1) pow 3 = &0` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING);;

let SZD_W_CASES = prove
 (`!t x w.
        rational w /\
        w pow 2 = &4 * x pow 3 + (t pow 2 - &6 * t + &1) * x pow 2 +
                  &2 * (t pow 2 - t) * x + t pow 2
        ==> ~(t = --(&1) / &8 /\ x = --(&1) / &6 \/
              t = &8 /\ x = --(&8) / &3 \/
              t = &1 / &2 /\ x = &1 / &4 \/
              t = --(&2) /\ x = --(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o CONV_RULE REAL_RAT_REDUCE_CONV o
                check (is_eq o concl)) THEN
  DISCH_TAC THENL
   [MP_TAC(SPEC `w:real` REAL_LE_POW_2) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    MP_TAC(SPEC `w:real` REAL_LE_POW_2) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    MP_TAC(SPEC `&8 * w` SZD_NOT_SQUARE_5) THEN
    ANTS_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    MP_TAC(SPEC `w:real` SZD_NOT_SQUARE_5) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* No rational point of order 3 on Kubert's curve E(t,t) of order 5.         *)
(* ------------------------------------------------------------------------- *)

let SZD_TNF5_NO_ORDER3 = prove
 (`!t P. rational t /\ ~(t = &0) /\
         ~(ec_disc(rational_field,&1 - t,--t,--t,&0,&0) = &0) /\
         P IN group_carrier(ec_group(rational_field,&1 - t,--t,--t,&0,&0))
         ==> ~(group_element_order
                (ec_group(rational_field,&1 - t,--t,--t,&0,&0)) P = 3)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`&1 - t`; `--t`; `--t`; `&0`; `&0`] EC_RATIONAL_GROUP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RATIONAL_CLOSED]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(el 2 (CONJUNCTS th))]) THEN
    REWRITE_TAC[GROUP_ELEMENT_ORDER_ID; ARITH_EQ];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&1 - t`; `--t`; `--t`; `&0`; `&0`; `x:real`; `y:real`]
    SZD_ORDER3_PSI3) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:real`; `x:real`; `&2 * y + (&1 - t) * x - t`]
    SZD_W_CASES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `y pow 2 + (&1 - t) * x * y + --t * y =
      x pow 3 + --t * x pow 2 + &0 * x + &0` THEN
    CONV_TAC REAL_RING;
    REWRITE_TAC[]] THEN
  MATCH_MP_TAC SZD_TX_CASES THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `&0` && free_in `(x:real) pow 4` (concl th))) THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* No rational point of order 15; the four exclusions together.              *)
(* ------------------------------------------------------------------------- *)

let MAZUR_NO_ORDER_15 = prove
 (`!a1 a2 a3 a4 a6 P.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))
        ==> ~(group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6))
                                  P = 15)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:(real#real)option`; `5`] GROUP_ELEMENT_ORDER_POW) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:(real#real)option`; `3`] GROUP_ELEMENT_ORDER_POW) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 3 IN
    group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
    group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 5 IN
    group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  ABBREV_TAC
   `Q = group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 3` THEN
  ABBREV_TAC
   `R = group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 5` THEN
  SUBGOAL_THEN
   `~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q 2 = NONE) /\
    ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q 3 = NONE)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                   `Q:(real#real)option`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `Q:(real#real)option`] TATE_NORMAL_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (X_CHOOSE_THEN `c:real`
   (X_CHOOSE_THEN `f:(real#real)option->(real#real)option`
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!X. X IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))
        ==> f X IN group_carrier(ec_group(rational_field,&1 - c,--b,--b,
                                          &0,&0)) /\
            group_element_order
             (ec_group(rational_field,&1 - c,--b,--b,&0,&0)) (f X) =
            group_element_order
             (ec_group(rational_field,a1,a2,a3,a4,a6)) X`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:(real#real)option` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_EPIMORPHISM) THEN
      REWRITE_TAC[group_epimorphism] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `b:real = c` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL [`b:real`; `c:real`] KUBERT_5) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(real#real)option`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `R:(real#real)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `(f:(real#real)option->(real#real)option) R`]
    SZD_TNF5_NO_ORDER3) THEN
  ASM_REWRITE_TAC[]);;

let MAZUR_EXCLUSIONS = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (!P. P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))
                 ==> ~(group_element_order
                        (ec_group(rational_field,a1,a2,a3,a4,a6)) P = 14) /\
                     ~(group_element_order
                        (ec_group(rational_field,a1,a2,a3,a4,a6)) P = 15)) /\
            (!P. P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
                 (group_element_order
                   (ec_group(rational_field,a1,a2,a3,a4,a6)) P = 10 \/
                  group_element_order
                   (ec_group(rational_field,a1,a2,a3,a4,a6)) P = 12)
                 ==> ~(CARD {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                                 group_pow
                                  (ec_group(rational_field,a1,a2,a3,a4,a6))
                                  Q 2 = NONE} = 4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  X_GEN_TAC `P:(real#real)option` THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MAZUR_NO_ORDER_14; MATCH_MP_TAC MAZUR_NO_ORDER_15] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
     [MATCH_MP_TAC MAZUR_NO_2X10; MATCH_MP_TAC MAZUR_NO_2X12] THEN
    EXISTS_TAC `P:(real#real)option` THEN ASM_REWRITE_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mazur2_iface;;
type_invention_error := ellport_mazur2_tie;;
