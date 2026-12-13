(* ========================================================================= *)
(* Laurent series by coefficients: constants, q-expansions and coefficient   *)
(* maps, for the algebraic theory of modular curves.                         *)
(*                                                                           *)
(* Laurent series over a field k are the elements z of laurent_field k of    *)
(* Elliptic/ecdivisor.ml, with coefficients laurent_coeff k i z for integers *)
(* i. laurent_of k c is the Laurent series with coefficients c, when c is    *)
(* zero below some bound (LAURENT_OF, LAURENT_OF_COEFF); laurent_const k c   *)
(* is the constant c (LAURENT_CONST); laurent_qexpand k n z is z(q^n)        *)
(* (LAURENT_QEXPAND); laurent_coeffmap (k,k') h z applies h to the           *)
(* coefficients of z (LAURENT_COEFFMAP), a ring homomorphism of the Laurent  *)
(* fields for a field homomorphism h (RING_HOMOMORPHISM_LAURENT_COEFFMAP).   *)
(*                                                                           *)
(* Statements: LAURENT_COEFFMAP_INJECTIVE, LAURENT_COEFFMAP_QEXPAND,         *)
(* LAURENT_COEFFEMB_INJECTIVE and LAURENT_COEFFEMB_QEXPAND (the same over Q, *)
(* the rational_field of Library/rational_field.ml), LAURENT_ORD_QEXPAND,    *)
(* LAURENT_ORD_COEFFMAP (for any field homomorphism),                        *)
(* LAURENT_POW_CHAR_QEXPAND (in characteristic p, z^p is the q-expansion by  *)
(* p of z with its coefficients raised to the p-th power) and                *)
(* LAURENT_QTWIST_INVARIANT_QEXPAND (a series fixed by q -> u q, for u of    *)
(* exact order n, is a q-expansion by n).                                    *)
(*                                                                           *)
(* Two riders of LAURENT_POW_CHAR_QEXPAND: in characteristic p, z^p is       *)
(* laurent_qexpand k p z when every coefficient c of z has c^p = c           *)
(* (LAURENT_POW_CHAR_QEXPAND_FIXED), and so when every coefficient of z is   *)
(* some ring_of_int k n (LAURENT_POW_CHAR_QEXPAND_INT).                      *)
(*                                                                           *)
(* On the coefficient embeddings: a series over a field k with a structure   *)
(* map h from Q, fixed coefficientwise by every ring automorphism of k over  *)
(* Q, is the image of a series over Q when the elements of k fixed by all of *)
(* them are rational (LAURENT_COEFFMAP_RANGE_OF_FIXED).                      *)
(*                                                                           *)
(* A series over k in the range of laurent_qexpand k l (l nonzero) and in    *)
(* that of the coefficient embedding is the coefficient embedding of a       *)
(* q-expansion by l of a series over Q (LAURENT_COEFFEMB_QEXPAND_INTER).     *)
(*                                                                           *)
(* The coefficient embedding Q((q)) -> l((q)) over a field l maps a          *)
(* Q-linearly independent set of series to an l-linearly independent one     *)
(* (algebra_module structures over Q and over l):                            *)
(* LAURENT_COEFFEMB_LINEAR_INDEPENDENT.                                      *)
(*                                                                           *)
(* Four new constants: laurent_of, laurent_const, laurent_qexpand and        *)
(* laurent_coeffmap. The local lemmas MC_INT_DIV_LMUL, MC_COEFF_SHIFT,       *)
(* MC_POWSER_SHIFT and MC_POWSER_FROB_* (integers and power series) stay     *)
(* with their users. The file needs Elliptic/ecdivisor.ml,                   *)
(* Library/rational_field.ml and Library/ring_groups.ml.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 39 theorems of this file are kept.  *)

needs "Elliptic/ecdivisor.ml";;
needs "Library/rational_field.ml";;
needs "Library/ring_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* Laurent series with given coefficients.                                   *)
(* ------------------------------------------------------------------------- *)

let laurent_of = new_definition
 `laurent_of (k:A ring) (c:int->A) =
        @z. z IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i z = c i`;;

let LAURENT_COEFF_BOUNDED = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> ?b. !i. i < b ==> laurent_coeff k i z = ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `m:num`] THEN STRIP_TAC THEN
  EXISTS_TAC `--(&m):int` THEN X_GEN_TAC `i:int` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFF_REP] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let LAURENT_OF = prove
 (`!(k:A ring) (c:int->A) b.
        field k /\ (!i. c i IN ring_carrier k) /\
        (!i. i < b ==> c i = ring_0 k)
        ==> laurent_of k c IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (laurent_of k c) = c i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[laurent_of] THEN
  CONV_TAC SELECT_CONV THEN
  ABBREV_TAC `m = num_of_int(abs b)` THEN
  SUBGOAL_THEN `--b <= &m:int` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\v:1->num. (c:int->A)(&(v one) - &m)) IN
                ring_carrier(powser_ring k (:1))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_div (laurent_field k)
      (laurent_embed k (\v:1->num. (c:int->A)(&(v one) - &m)))
      (ring_pow (laurent_field k) (laurent_t k) m)` THEN
  ASM_SIMP_TAC[LAURENT_COEFF_REP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[LRF_EMBED; LRF_T_POW];
    X_GEN_TAC `i:int` THEN REWRITE_TAC[COEFF] THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN AP_TERM_TAC THEN INT_ARITH_TAC;
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_INT_ARITH_TAC]]);;

let LAURENT_OF_COEFF = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_of k (\i. laurent_coeff k i z) = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `\i. laurent_coeff k i
                        (z:((1->num)->A)#((1->num)->A)->bool)`;
                 `b:int`] LAURENT_OF) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER] THEN STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[]);;

let LAURENT_COEFF_SUM = prove
 (`!(k:A ring) i f n.
        field k /\ (!j. j <= n ==> f j IN ring_carrier(laurent_field k))
        ==> laurent_coeff k i (ring_sum (laurent_field k) (0..n) f) =
            ring_sum k (0..n) (\j. laurent_coeff k i (f j))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; LE_REFL; LAURENT_COEFF_IN_CARRIER];
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= n ==> j <= SUC n`] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; LE_REFL; LE_0;
                 LAURENT_COEFF_IN_CARRIER; LAURENT_COEFF_ADD; RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Constant Laurent series.                                                  *)
(* ------------------------------------------------------------------------- *)

let laurent_const = new_definition
 `laurent_const (k:A ring) (c:A) = laurent_embed k (poly_const k c)`;;

let LAURENT_CONST = prove
 (`!k:A ring.
        field k
        ==> ring_homomorphism(k,laurent_field k) (laurent_const k) /\
            (!c. c IN ring_carrier k
                 ==> laurent_const k c IN ring_carrier(laurent_field k)) /\
            (!c i. c IN ring_carrier k
                   ==> laurent_coeff k i (laurent_const k c) =
                       if i = &0 then c else ring_0 k)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `laurent_const(k:A ring) = laurent_embed k o poly_const k`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; laurent_const]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_CONST; LAURENT_FIELD;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[laurent_const; LRF_EMBED; POWSER_CONST];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[laurent_const; LAURENT_COEFF_EMBED; POWSER_CONST;
                 COEFF_POLY_CONST] THEN
    ASM_CASES_TAC `i:int = &0` THEN
    ASM_REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `int_of_num`) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT]]);;

let LAURENT_CONST_1 = prove
 (`!k:A ring.
        field k ==> laurent_const k (ring_1 k) = ring_1(laurent_field k)`,
  SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_1]);;

(* The order of a power of a nonzero Laurent series.                         *)
let LAURENT_ORD_POW = prove
 (`!(k:A ring) z n.
        field k /\ z IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k))
        ==> laurent_ord k (ring_pow (laurent_field k) z n) =
            &n * laurent_ord k z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
   [REWRITE_TAC[INT_MUL_LZERO] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP LAURENT_CONST_1) THEN
    MATCH_MP_TAC LRF_ORD_UNIQUE THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_1; INT_LT_IMP_NE; FIELD_NONTRIVIAL];
    ASM_SIMP_TAC[LAURENT_ORD_MUL; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN CONV_TAC INT_RING]);;

(* A nonzero Laurent series of negative order is transcendental over the     *)
(* constants (the argument of MODULAR_JQ_TRANSCENDENTAL).                    *)
let LAURENT_TRANSCENDENTAL_ORD_NEG = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k)) /\ laurent_ord k z < &0
        ==> transcendental_over (k,laurent_field k) (laurent_const k) z`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[transcendental_over; algebraic_over; NOT_EXISTS_THM] THEN
  X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (q:(1->num)->A) IN ring_carrier k`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
    UNDISCH_TAC `(q:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> ~(laurent_const k c = ring_0(laurent_field(k:A ring))) /\
            laurent_ord k (laurent_const k c) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN STRIP_TAC THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&0)`) THEN
      ASM_SIMP_TAC[LRF_COEFF_0];
      MATCH_MP_TAC LRF_ORD_UNIQUE THEN ASM_SIMP_TAC[INT_LT_IMP_NE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
                 `laurent_const (k:A ring)`;
                 `\v:1. (z:((1->num)->A)#((1->num)->A)->bool)`;
                 `q:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = poly_deg (k:A ring) (q:(1->num)->A)` THEN
  SUBGOAL_THEN `~(coeff d (q:(1->num)->A) = ring_0 k)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC POLY_TOP_NONZERO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `e = laurent_ord (k:A ring) z` THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&d * e)`) THEN
  ASM_SIMP_TAC[LRF_COEFF_0; LAURENT_COEFF_SUM; RING_MUL; RING_POW] THEN
  SUBGOAL_THEN
   `ring_sum k (0..d)
      (\j. laurent_coeff k (&d * e)
             (ring_mul (laurent_field k) (laurent_const k (coeff j q))
                (ring_pow (laurent_field k) z j))) =
    ring_sum k (0..d)
      (\j. if j = d
           then laurent_coeff k (&d * e)
                  (ring_mul (laurent_field k)
                     (laurent_const k (coeff d (q:(1->num)->A)))
                     (ring_pow (laurent_field (k:A ring)) z d))
           else ring_0 k)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `coeff j (q:(1->num)->A) = ring_0 k` THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; LRF_COEFF_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `ring_mul (laurent_field k) (laurent_const k (coeff j q))
         (ring_pow (laurent_field k) z j):((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_ORD) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0; LAURENT_ORD_MUL; LAURENT_ORD_POW;
                 INT_ADD_LID] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(INT_ARITH `&0 < (&d - &j) * --e ==> &d * e < &j * e:int`) THEN
    MATCH_MP_TAC INT_LT_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_SUB_LT; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ASM_INT_ARITH_TAC];
    REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; LE_REFL]] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; RING_MUL; RING_POW] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_mul (laurent_field k) (laurent_const k (coeff d q))
       (ring_pow (laurent_field k) z d):((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
               INTEGRAL_DOMAIN_POW_EQ_0; LAURENT_ORD_MUL; LAURENT_ORD_POW;
               INT_ADD_LID] THEN
  MESON_TAC[]);;

(* A Laurent series algebraic over the constants is the constant of          *)
(* its coefficient 0.                                                        *)
let LAURENT_ALGEBRAIC_EQ_CONST = prove
 (`!(k:A ring) z.
        field k /\ algebraic_over (k,laurent_field k) (laurent_const k) z
        ==> z = laurent_const k (laurent_coeff k (&0) z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_over]) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (k,laurent_field k) (laurent_const (k:A ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension; ring_monomorphism] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&0)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = laurent_coeff (k:A ring) (&0) z` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC
   `y = ring_sub (laurent_field k) z (laurent_const (k:A ring) c)` THEN
  SUBGOAL_THEN
   `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (k,laurent_field k) (laurent_const k)
                   (y:((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC ALGEBRAIC_OVER_SUB THEN
    ASM_SIMP_TAC[ALGEBRAIC_OVER_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeff k (&0) (y:((1->num)->A)#((1->num)->A)->bool) = ring_0 k`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG] THEN
    ASM_SIMP_TAC[RING_ADD_RNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `y = ring_0(laurent_field(k:A ring))` MP_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                   `z:((1->num)->A)#((1->num)->A)->bool`;
                   `laurent_const (k:A ring) c`] RING_SUB_EQ_0) THEN
    ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `laurent_ord k (y:((1->num)->A)#((1->num)->A)->bool) < &0` THENL
   [MP_TAC(ISPECL [`k:A ring`; `y:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_TRANSCENDENTAL_ORD_NEG) THEN
    ASM_REWRITE_TAC[transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < laurent_ord k (y:((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `~(x < &0) /\ ~(x = &0) ==> &0 < x:int`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(laurent_coeff k (laurent_ord k y) y =
        ring_0(k:A ring))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_inv (laurent_field k) y:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_TRANSCENDENTAL_ORD_NEG) THEN
  ASM_SIMP_TAC[transcendental_over; ALGEBRAIC_OVER_INV; RING_INV;
               FIELD_INV_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `y:((1->num)->A)#((1->num)->A)->bool`;
    `ring_inv (laurent_field k) y:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV] THEN
  MP_TAC(ISPECL [`k:A ring`; `y:((1->num)->A)#((1->num)->A)->bool`; `0`]
    LAURENT_ORD_POW) THEN
  ASM_REWRITE_TAC[ring_pow; INT_MUL_LZERO] THEN
  ASM_INT_ARITH_TAC);;

let LAURENT_ALGEBRAIC_EXISTS_CONST = prove
 (`!(k:A ring) z.
        field k /\ algebraic_over (k,laurent_field k) (laurent_const k) z
        ==> ?c. c IN ring_carrier k /\ z = laurent_const k c`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `laurent_coeff (k:A ring) (&0) z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN ASM_MESON_TAC[algebraic_over];
    MATCH_MP_TAC LAURENT_ALGEBRAIC_EQ_CONST THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion z(q) -> z(q^n).                                           *)
(* ------------------------------------------------------------------------- *)

let laurent_qexpand = new_definition
 `laurent_qexpand (k:A ring) (n:num) z =
        laurent_of k (\i. if &n divides i then laurent_coeff k (i div &n) z
                          else ring_0 k)`;;

let MC_INT_DIV_LMUL = prove
 (`!n q. ~(n = 0) ==> (&n * q) div &n = q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THEN
  EXISTS_TAC `&0:int` THEN
  REWRITE_TAC[INT_LE_REFL; INT_ABS_NUM; INT_OF_NUM_LT] THEN
  CONJ_TAC THENL [INT_ARITH_TAC; ASM_ARITH_TAC]);;

let LAURENT_QEXPAND = prove
 (`!(k:A ring) n z.
        field k /\ ~(n = 0) /\ z IN ring_carrier(laurent_field k)
        ==> laurent_qexpand k n z IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (laurent_qexpand k n z) =
                if &n divides i then laurent_coeff k (i div &n) z
                else ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  REWRITE_TAC[laurent_qexpand] THEN
  MP_TAC(ISPECL [`k:A ring`;
     `\i. if &n divides i
          then laurent_coeff k (i div &n)
                 (z:((1->num)->A)#((1->num)->A)->bool)
          else ring_0 k`; `&n * b:int`] LAURENT_OF) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; RING_0];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [int_divides]) THEN
    ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `&0:int < &n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
    ASM_MESON_TAC[INT_LT_LMUL_EQ]]);;

let LAURENT_QEXPAND_1 = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_qexpand k 1 z = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; ARITH_EQ; INT_DIVIDES_1; INT_DIV_1]);;

let LAURENT_ORD_QEXPAND = prove
 (`!(k:A ring) n z.
        field k /\ ~(n = 0) /\ z IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k))
        ==> laurent_ord k (laurent_qexpand k n z) = &n * laurent_ord k z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LRF_ORD_UNIQUE THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INT_DIVIDES_RMUL; INT_DIVIDES_REFL; MC_INT_DIV_LMUL];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [int_divides]) THEN
    ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `&0:int < &n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
    ASM_MESON_TAC[INT_LT_LMUL_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficient maps.                                                         *)
(* ------------------------------------------------------------------------- *)

let laurent_coeffmap = new_definition
 `laurent_coeffmap (k:A ring,k':B ring) (h:A->B) z =
        laurent_of k' (\i. h(laurent_coeff k i z))`;;

let LAURENT_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) z.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k,k') h z IN ring_carrier(laurent_field k') /\
            !i. laurent_coeff k' i (laurent_coeffmap (k,k') h z) =
                h(laurent_coeff k i z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  REWRITE_TAC[laurent_coeffmap] THEN
  MP_TAC(ISPECL [`k':B ring`;
     `\i. (h:A->B)(laurent_coeff k i
                     (z:((1->num)->A)#((1->num)->A)->bool))`;
     `b:int`] LAURENT_OF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `i:int` THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
      DISCH_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0]];
    SIMP_TAC[]]);;

let LAURENT_COEFFMAP_INJECTIVE = prove
 (`!(k:A ring) (k':B ring) (h:A->B).
        field k /\ field k' /\ ring_homomorphism(k,k') h
        ==> !z w. z IN ring_carrier(laurent_field k) /\
                  w IN ring_carrier(laurent_field k) /\
                  laurent_coeffmap (k,k') h z = laurent_coeffmap (k,k') h w
                  ==> z = w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,k':B ring) h` MP_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k':B ring) i`) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP]);;

let LAURENT_COEFFMAP_QEXPAND = prove
 (`!(k:A ring) (k':B ring) (h:A->B) n z.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\ ~(n = 0) /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k,k') h (laurent_qexpand k n z) =
            laurent_qexpand k' n (laurent_coeffmap (k,k') h z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `k':B ring` THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_QEXPAND] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let LAURENT_ORD_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) z.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\
        z IN ring_carrier(laurent_field k) /\ ~(z = ring_0(laurent_field k))
        ==> laurent_ord k' (laurent_coeffmap (k,k') h z) = laurent_ord k z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LRF_ORD_UNIQUE THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,k':B ring) h` MP_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(laurent_coeff (k:A ring) (laurent_ord k z) z = ring_0 k)` THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; RING_0] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0]]);;

let LAURENT_COEFFMAP_CONST = prove
 (`!(k:A ring) (k':B ring) (h:A->B) c.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\
        c IN ring_carrier k
        ==> laurent_coeffmap (k,k') h (laurent_const k c) =
            laurent_const k' (h c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier k'` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_CONST] THEN
  X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let LAURENT_COEFFMAP_REP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) s m.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\
        s IN ring_carrier(powser_ring k (:1))
        ==> laurent_coeffmap (k,k') h
             (ring_div (laurent_field k) (laurent_embed k s)
                (ring_pow (laurent_field k) (laurent_t k) m)) =
            ring_div (laurent_field k') (laurent_embed k' (h o s))
              (ring_pow (laurent_field k') (laurent_t k') m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((h:A->B) o s) IN ring_carrier(powser_ring k' (:1))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_RING_POWERSERIES_CARRIER_COMPOSE]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; RING_DIV; LRF_EMBED; LRF_T_POW;
               LAURENT_COEFF_REP] THEN
  X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[COEFF; o_THM] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let RING_HOMOMORPHISM_LAURENT_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B).
        field k /\ field k' /\ ring_homomorphism(k,k') h
        ==> ring_homomorphism(laurent_field k,laurent_field k')
                             (laurent_coeffmap (k,k') h)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; RING_0; LRF_COEFF_0] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    ASM_SIMP_TAC[GSYM LAURENT_CONST_1; LAURENT_COEFFMAP_CONST;
                 RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]);
    X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; RING_NEG; LAURENT_COEFF_NEG] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
                                       LAURENT_COEFF_IN_CARRIER]);
    MAP_EVERY X_GEN_TAC [`x:((1->num)->A)#((1->num)->A)->bool`;
                         `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; RING_ADD; LAURENT_COEFF_ADD] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                                       LAURENT_COEFF_IN_CARRIER]);
    MAP_EVERY X_GEN_TAC [`x:((1->num)->A)#((1->num)->A)->bool`;
                         `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`;
                   `y:((1->num)->A)#((1->num)->A)->bool`; `0`]
      LRF_REP_COMMON) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `s':(1->num)->A`; `m:num`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LRF_REP_MUL; LAURENT_COEFFMAP_REP;
                 LRW_POLY_MUL_IN_CARRIER] THEN
    SUBGOAL_THEN
     `((h:A->B) o s) IN ring_carrier(powser_ring k' (:1)) /\
      ((h:A->B) o s') IN ring_carrier(powser_ring k' (:1))`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_RING_POWERSERIES_CARRIER_COMPOSE]; ALL_TAC] THEN
    ASM_SIMP_TAC[LRF_REP_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `(:1)`]
      RING_HOMOMORPHISM_POWSER_RINGS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:(1->num)->A`; `s':(1->num)->A`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Coefficient embeddings of Q((q)).                                         *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFEMB_INJECTIVE = prove
 (`!(l:B ring) (h:real->B).
        field l /\ ring_homomorphism(rational_field,l) h
        ==> !z w. z IN ring_carrier(laurent_field rational_field) /\
                  w IN ring_carrier(laurent_field rational_field) /\
                  laurent_coeffmap (rational_field,l) h z =
                  laurent_coeffmap (rational_field,l) h w
                  ==> z = w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let LAURENT_COEFFEMB_QEXPAND = prove
 (`!(l:B ring) (h:real->B) n z.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
        z IN ring_carrier(laurent_field rational_field)
        ==> laurent_coeffmap (rational_field,l) h
              (laurent_qexpand rational_field n z) =
            laurent_qexpand l n (laurent_coeffmap (rational_field,l) h z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD]);;

let LAURENT_COEFFMAP_RANGE_OF_FIXED = prove
 (`!(k:A ring) (h:real->A) f.
        field k /\ ring_homomorphism(rational_field,k) h /\
        (!c. c IN ring_carrier k /\
             (!s. ring_automorphism k s /\
                  (!r. r IN ring_carrier rational_field ==> s(h r) = h r)
                  ==> s c = c)
             ==> ?r. r IN ring_carrier rational_field /\ h r = c) /\
        f IN ring_carrier(laurent_field k) /\
        (!s. ring_automorphism k s /\
             (!r. r IN ring_carrier rational_field ==> s(h r) = h r)
             ==> laurent_coeffmap (k,k) s f = f)
        ==> ?g. g IN ring_carrier(laurent_field rational_field) /\
                laurent_coeffmap (rational_field,k) h g = f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ?a. a IN ring_carrier rational_field /\
            (h:real->A) a = laurent_coeff k i f`
  MP_TAC THENL
   [X_GEN_TAC `i:int` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER] THEN
    X_GEN_TAC `s:A->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `s:A->A`;
                   `f:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFFMAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT2) THEN
    SUBGOAL_THEN `laurent_coeffmap (k,k) (s:A->A) f = f`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; MESON_TAC[]];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `a:int->real` THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  ABBREV_TAC
   `cf = \i. if laurent_coeff (k:A ring) i f = ring_0 k
             then ring_0 rational_field
             else (a:int->real) i` THEN
  MP_TAC(ISPECL [`rational_field`; `cf:int->real`; `b:int`] LAURENT_OF) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "cf" THEN REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    CONJ_TAC THEN X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[RING_0];
    STRIP_TAC] THEN
  EXISTS_TAC `laurent_of rational_field cf` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD] THEN
  X_GEN_TAC `i:int` THEN EXPAND_TAC "cf" THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0]);;

let LAURENT_COEFFEMB_LINEAR_INDEPENDENT =
  let LI_COEFF_CONST_MUL = prove
   (`!(k:A ring) c (z:((1->num)->A)#((1->num)->A)->bool) i.
       field k /\ c IN ring_carrier k /\ z IN ring_carrier(laurent_field k)
       ==> laurent_coeff k i (ring_mul (laurent_field k)
           (laurent_const k c) z) =
           ring_mul k c (laurent_coeff k i z)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?n. !j. j < --(&n) ==>
              laurent_coeff k j (z:((1->num)->A)#((1->num)->A)->bool)
                  = ring_0 k`
    (X_CHOOSE_THEN `n:num` (LABEL_TAC "zb")) THENL
     [MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
        LAURENT_COEFF_BOUNDED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
      EXISTS_TAC `num_of_int(abs b)` THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!j. j < --(&n) ==> laurent_coeff k j (laurent_const k (c:A)) =
      ring_0 k`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `j < --(&n):int` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_const k (c:A)`;
                   `z:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
          LAURENT_COEFF_MUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN
      SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) {j:int | --(&n) <= j /\ j <= i + &n}
        (\j. if j = &0 then ring_mul k (c:A) (laurent_coeff k i
          (z:((1->num)->A)#((1->num)->A)->bool)) else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_SUB_RZERO]
          THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
      REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "zb" (MP_TAC o SPEC `i:int`) THEN
      ANTS_TAC THENL
       [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER]
         THEN
        INT_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]) in
  let LI_COEFF_RING_SUM = prove
   (`!(k:A ring) (f:X->((1->num)->A)#((1->num)->A)->bool) i t.
       field k /\ FINITE t /\
       (!x. x IN t ==> f x IN ring_carrier(laurent_field k))
       ==> laurent_coeff k i (ring_sum (laurent_field k) t f) =
           ring_sum k t (\x. laurent_coeff k i (f x))`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; LRF_COEFF_0] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM; LAURENT_COEFF_IN_CARRIER; LAURENT_COEFF_ADD]) in
  let LI_SUM_SUB_RMUL = prove
   (`!(r:R ring) (s:X->bool) (c:X->R) u v w.
       FINITE s /\ w IN ring_carrier r /\
       (!x. x IN s ==> c x IN ring_carrier r /\ u x IN ring_carrier r /\
                       v x IN ring_carrier r)
       ==> ring_sum r s
             (\x. ring_mul r (c x) (ring_sub r (u x) (ring_mul r (v x) w))) =
           ring_sub r (ring_sum r s (\x. ring_mul r (c x) (u x)))
                      (ring_mul r (ring_sum r s (\x. ring_mul r (c x)
                          (v x))) w)`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r s (\x:X. ring_sub r (ring_mul r ((c:X->R) x) (u x))
                            (ring_mul r (ring_mul r (c x) (v x)) (w:R)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_MUL_ASSOC; RING_MUL];
      MP_TAC(ISPECL [`r:R ring`; `\x:X. ring_mul r ((c:X->R) x) (u x)`;
        `\x:X. ring_mul r (ring_mul r ((c:X->R) x) (v x)) (w:R)`; `s:X->bool`]
        RING_SUM_SUB) THEN REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_RMUL
          THEN ASM_SIMP_TAC[RING_MUL]]) in
  let LI_ZSUM = GEN_ALL(REWRITE_RULE[COND_ID]
    (INST [`ring_0 (r:A ring)`,`a:A`] (SPEC_ALL RING_SUM_DELTA))) in
  let LI_INDEP_NONZERO = prove
   (`!(k0:K ring) (f:X->I->K) a s.
       field k0 /\ a IN s /\ (!x i. x IN s ==> f x i IN ring_carrier k0) /\
       (!c. (!x. x IN s ==> c x IN ring_carrier k0) /\
            (!i. ring_sum k0 s (\x. ring_mul k0 (c x) (f x i)) = ring_0 k0)
            ==> !x. x IN s ==> c x = ring_0 k0)
       ==> ?i0. ~(f a i0 = ring_0 k0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    DISCH_THEN(MP_TAC o SPEC
      `\x:X. if x = a then ring_1 k0 else ring_0 (k0:K ring)`) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~r ==> p) /\ (~r ==> ~q) ==> (p ==> q) ==> r`) THEN
    CONJ_TAC THENL
     [DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
      CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        X_GEN_TAC `i:I` THEN
        TRANS_TAC EQ_TRANS
         `ring_sum k0 s
            (\x:X. if x = a then (f:X->I->K) a i else ring_0 (k0:K ring))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
          ASM_REWRITE_TAC[RING_SUM_DELTA; RING_0; COND_ID; LI_ZSUM]]];
      DISCH_TAC THEN DISCH_THEN(MP_TAC o SPEC `a:X`) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]]) in
  let LI_RL0 = RING_RULE
   `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
              ==> ring_add r (ring_mul r (ring_neg r x) y) (ring_mul r x y) =
                  ring_0 r` in
  let LI_RL1 = RING_RULE
   `!r x y z w:A.
      x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
      w IN ring_carrier r /\ ring_add r (ring_mul r y w) x = ring_0 r
      ==> ring_sub r x (ring_mul r z w) =
          ring_neg r (ring_mul r (ring_add r y z) w)` in
  let LI_RL2 = RING_RULE
   `!r x:A. x IN ring_carrier r /\ ring_0 r = ring_neg r x ==> x = ring_0 r` in
  let LI_RL3 = RING_RULE `!r:A ring. ring_neg r (ring_0 r) = ring_0 r` in
  let LI_CAR = [RING_SUB; RING_MUL; RING_DIV; RING_ADD; RING_NEG; RING_SUM] in
  let LI_DIVMUL = prove
   (`!r x y:A. field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
               ~(y = ring_0 r)
               ==> ring_sub r x (ring_mul r (ring_div r x y) y) = ring_0 r`,
    SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
             RING_MUL_RID; RING_SUB_REFL]) in
  let LI_COORD_INDEPENDENT = prove
   (`!(k0:K ring) (k:A ring) (h:K->A) (t:X->bool).
       field k0 /\ field k /\ ring_homomorphism(k0,k) h /\ FINITE t
       ==> !f:X->I->K.
            (!x i. x IN t ==> f x i IN ring_carrier k0) /\
            (!c. (!x. x IN t ==> c x IN ring_carrier k0) /\
                 (!i. ring_sum k0 t (\x. ring_mul k0 (c x) (f x i)) = ring_0 k0)
                 ==> !x. x IN t ==> c x = ring_0 k0)
            ==> !d. (!x. x IN t ==> d x IN ring_carrier k) /\
                    (!i. ring_sum k t (\x. ring_mul k (d x) (h(f x i))) =
                         ring_0 k)
                    ==> !x. x IN t ==> d x = ring_0 k`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    SUBGOAL_THEN `!y. y IN ring_carrier k0 ==> (h:K->A) y IN ring_carrier k`
    (LABEL_TAC "hc") THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
         THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SPEC_TAC(`t:X->bool`,`t:X->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    CONJ_TAC THENL [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:X`; `t:X->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun ih ->
     X_GEN_TAC `f:X->I->K` THEN
     DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc") (fun ind ->
      X_GEN_TAC `d:X->A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dc") (LABEL_TAC "ds")) THEN
      SUBGOAL_THEN `(!i. (f:X->I->K) a i IN ring_carrier k0) /\
                    (!x i. x IN t ==> (f:X->I->K) x i IN ring_carrier k0) /\
                    (d:X->A) a IN ring_carrier k /\
                    (!x. x IN t ==> (d:X->A) x IN ring_carrier k)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
      SUBGOAL_THEN `?i0:I. ~((f:X->I->K) a i0 = ring_0 k0)` MP_TAC
      THENL
       [MATCH_MP_TAC LI_INDEP_NONZERO THEN EXISTS_TAC `(a:X) INSERT t` THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_INSERT]; USE_THEN "fc" ACCEPT_TAC;
          ACCEPT_TAC ind];
        ALL_TAC] THEN
      REMOVE_THEN "fc" (K ALL_TAC) THEN REMOVE_THEN "dc" (K ALL_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `i0:I` (fun nz ->
      SUBGOAL_THEN `~((h:K->A) ((f:X->I->K) a i0) = ring_0 k)` MP_TAC THENL
       [MP_TAC(ISPECL [`k0:K ring`; `k:A ring`; `h:K->A`]
          FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
        ASM_SIMP_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN DISCH_TAC THEN
        MP_TAC nz THEN ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
        ALL_TAC] THEN
      DISCH_THEN(fun hnz ->
      MP_TAC(SPEC
       `\x:X i:I. ring_sub k0 ((f:X->I->K) x i)
           (ring_mul k0 (ring_div k0 (f x i0) (f a i0)) (f a i))` ih) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_SUB; RING_MUL; RING_DIV];
          ALL_TAC] THEN
        X_GEN_TAC `c:X->K` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cs")) THEN
        MP_TAC(SPEC
         `\x:X. if x = a
                then ring_neg k0 (ring_sum k0 t (\y. ring_mul k0 ((c:X->K) y)
                       (ring_div k0 ((f:X->I->K) y i0) (f a i0))))
                else c x` ind) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [CONJ_TAC THENL
           [REWRITE_TAC[FORALL_IN_INSERT] THEN
            CONJ_TAC THENL [ASM_SMT_TAC[RING_NEG; RING_SUM]; ALL_TAC] THEN
            X_GEN_TAC `x:X` THEN DISCH_TAC THEN COND_CASES_TAC THEN
            ASM_SMT_TAC[];
            ALL_TAC] THEN
          X_GEN_TAC `i:I` THEN
          ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_NEG; RING_SUM] THEN
          SUBGOAL_THEN
           `!e:K. ring_sum k0 t (\x:X. ring_mul k0
                    (if x = a then e else (c:X->K) x) ((f:X->I->K) x i)) =
                  ring_sum k0 t (\x. ring_mul k0 (c x) (f x i))`
          (fun th -> REWRITE_TAC[th]) THENL
           [GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN
            DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
            ASM_SMT_TAC[];
            ALL_TAC] THEN
          MP_TAC(ISPECL [`k0:K ring`; `t:X->bool`; `c:X->K`;
            `\x:X. (f:X->I->K) x i`;
            `\y:X. ring_div k0 ((f:X->I->K) y i0) (f a i0)`;
            `(f:X->I->K) a i`] LI_SUM_SUB_RMUL) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV]; REWRITE_TAC[]] THEN
          DISCH_THEN(fun th ->
            USE_THEN "cs" (MP_TAC o REWRITE_RULE[th] o SPEC `i:I`)) THEN
          ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUM; RING_MUL; RING_DIV] THEN
          DISCH_THEN SUBST1_TAC THEN
          ASM_SIMP_TAC[LI_RL0; RING_SUM; RING_MUL; RING_DIV];
          DISCH_TAC THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `x:X`) THEN
          ASM_REWRITE_TAC[IN_INSERT] THEN COND_CASES_TAC THEN ASM_SMT_TAC[]];
        DISCH_THEN(fun ihg ->
          SUBGOAL_THEN
           `!i. ring_sum k t (\x:X. ring_mul k ((d:X->A) x)
                  ((h:K->A) (ring_sub k0 ((f:X->I->K) x i)
                     (ring_mul k0 (ring_div k0 (f x i0) (f a i0)) (f a i))))) =
                ring_neg k (ring_mul k (ring_add k (d a) (ring_sum k t
                    (\x:X. ring_mul k ((d:X->A) x) ((h:K->A) (ring_div k0
                        ((f:X->I->K) x i0) (f a i0)))))) (h (f a i)))`
          (LABEL_TAC "ki") THENL
           [X_GEN_TAC `i:I` THEN
            TRANS_TAC EQ_TRANS
             `ring_sum k t (\x:X. ring_mul k ((d:X->A) x)
                (ring_sub k ((h:K->A) ((f:X->I->K) x i))
                  (ring_mul k (h (ring_div k0 (f x i0) (f a i0)))
                              (h (f a i)))))` THEN
            CONJ_TAC THENL
             [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
              REWRITE_TAC[] THEN AP_TERM_TAC THEN
              SUBGOAL_THEN `ring_div k0 ((f:X->I->K) x i0)
                  (f a i0) IN ring_carrier k0 /\
                            (f:X->I->K) x i IN ring_carrier k0 /\
                            (f:X->I->K) a i IN ring_carrier k0`
              STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_DIV]; ALL_TAC] THEN
              MP_TAC(ISPECL [`(f:X->I->K) x i`;
                `ring_mul k0 (ring_div k0 ((f:X->I->K) x i0) (f a i0)) (f a i)`]
                (MATCH_MP RING_HOMOMORPHISM_SUB
                    (ASSUME `ring_homomorphism(k0:K ring,k:A ring)
                        (h:K->A)`))) THEN
              ANTS_TAC THENL [ASM_SMT_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC]
                  THEN
              AP_TERM_TAC THEN MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(k0:K ring,k:A ring) (h:K->A)`))
                      THEN
              ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            MP_TAC(ISPECL [`k:A ring`; `t:X->bool`; `d:X->A`;
              `\x:X. (h:K->A) ((f:X->I->K) x i)`;
              `\x:X. (h:K->A) (ring_div k0 ((f:X->I->K) x i0) (f a i0))`;
              `(h:K->A) ((f:X->I->K) a i)`] LI_SUM_SUB_RMUL) THEN
            ANTS_TAC THENL
             [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SMT_TAC LI_CAR;
              REWRITE_TAC[]] THEN
            DISCH_THEN SUBST1_TAC THEN
            REMOVE_THEN "ds" (MP_TAC o SPEC `i:I`) THEN
            SIMP_TAC[RING_SUM_CLAUSES; ASSUME `FINITE(t:X->bool)`;
                     ASSUME `~((a:X) IN t)`] THEN DISCH_TAC THEN
            MATCH_MP_TAC LI_RL1 THEN REPEAT CONJ_TAC THEN
            TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SMT_TAC LI_CAR;
            ALL_TAC] THEN
          SUBGOAL_THEN `ring_add k ((d:X->A) a) (ring_sum k t
              (\x:X. ring_mul k ((d:X->A) x) ((h:K->A) (ring_div k0
                  ((f:X->I->K) x i0) (f a i0))))) = ring_0 k` (LABEL_TAC "e0")
          THENL
           [USE_THEN "ki" (MP_TAC o SPEC `i0:I`) THEN
            SUBGOAL_THEN
             `ring_sum k t (\x:X. ring_mul k ((d:X->A) x)
                ((h:K->A) (ring_sub k0 ((f:X->I->K) x i0)
                   (ring_mul k0 (ring_div k0 (f x i0) (f a i0)) (f a i0))))) =
              ring_0 k`
            SUBST1_TAC THENL
             [TRANS_TAC EQ_TRANS `ring_sum k t (\x:X. ring_0 (k:A ring))` THEN
              CONJ_TAC THENL
               [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC
                   THEN
                REWRITE_TAC[] THEN
                SUBGOAL_THEN `ring_sub k0 ((f:X->I->K) x i0)
                    (ring_mul k0 (ring_div k0 (f x i0) (f a i0)) (f a i0)) =
                    ring_0 k0` SUBST1_TAC THENL
                 [MATCH_MP_TAC LI_DIVMUL THEN ASM_REWRITE_TAC[nz] THEN
                  ASM_SMT_TAC[];
                  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
                      (ASSUME `ring_homomorphism(k0:K ring,k:A ring)
                          (h:K->A)`)] THEN
                  MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SMT_TAC[]];
                REWRITE_TAC[LI_ZSUM]];
              ALL_TAC] THEN
            DISCH_TAC THEN
            SUBGOAL_THEN
             `ring_mul k (ring_add k ((d:X->A) a) (ring_sum k t
                 (\x:X. ring_mul k ((d:X->A) x) ((h:K->A) (ring_div k0
                     ((f:X->I->K) x i0) (f a i0)))))) ((h:K->A) (f a i0)) =
              ring_0 k`
            MP_TAC THENL
             [MATCH_MP_TAC LI_RL2 THEN CONJ_TAC THENL
               [ASM_SMT_TAC LI_CAR; FIRST_ASSUM ACCEPT_TAC];
              MP_TAC(ISPECL [`k:A ring`;
                `ring_add k ((d:X->A) a) (ring_sum k t (\x:X. ring_mul k
                    ((d:X->A) x) ((h:K->A) (ring_div k0 ((f:X->I->K) x i0)
                        (f a i0)))))`;
                `(h:K->A) ((f:X->I->K) a i0)`] FIELD_MUL_EQ_0) THEN
              ANTS_TAC THENL [ASM_SMT_TAC LI_CAR; DISCH_THEN SUBST1_TAC] THEN
              MP_TAC hnz THEN CONV_TAC TAUT];
            ALL_TAC] THEN
          MP_TAC(SPEC `d:X->A` ihg) THEN ANTS_TAC THENL
           [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
            X_GEN_TAC `i:I` THEN USE_THEN "ki" (fun th -> REWRITE_TAC[th]) THEN
            USE_THEN "e0" (fun th -> REWRITE_TAC[th]) THEN
            SUBGOAL_THEN `ring_mul k (ring_0 k) ((h:K->A) ((f:X->I->K) a i)) =
                          ring_0 k` SUBST1_TAC THENL
             [MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SMT_TAC[];
              REWRITE_TAC[LI_RL3]];
            DISCH_TAC] THEN
          REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "e0" MP_TAC THEN
          SUBGOAL_THEN `ring_sum k t (\x:X. ring_mul k ((d:X->A) x) ((h:K->A)
              (ring_div k0 ((f:X->I->K) x i0) (f a i0))))
                  = ring_0 k` SUBST1_TAC THENL
           [TRANS_TAC EQ_TRANS `ring_sum k t (\x:X. ring_0 (k:A ring))` THEN
            CONJ_TAC THENL
             [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
              REWRITE_TAC[] THEN
              SUBGOAL_THEN `(d:X->A) x = ring_0 k` SUBST1_TAC THENL
               [ASM_SMT_TAC[];
                MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SMT_TAC LI_CAR];
              REWRITE_TAC[LI_ZSUM]];
            ASM_SMT_TAC[RING_ADD_RZERO]])]))))))) in
  prove
   (`!(l:B ring) (h:real->B) s.
          field l /\ ring_homomorphism(rational_field,l) h /\
          module_independent rational_field
            (algebra_module (rational_field,laurent_field rational_field)
                            (laurent_const rational_field)) s
          ==> module_independent l
                (algebra_module (l,laurent_field l) (laurent_const l))
                (IMAGE (laurent_coeffmap (rational_field,l) h) s)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[algebra_module; module_independent; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (fun qi ->
    ASSUME_TAC FIELD_RATIONAL_FIELD THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[LAURENT_COEFFMAP; SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[GSYM IMP_CONJ] THEN
    REWRITE_TAC[FORALL_FINITE_SUBSET_IMAGE] THEN
    X_GEN_TAC `t0:(((1->num)->real)#((1->num)->real)->bool)->bool`
        THEN STRIP_TAC THEN X_GEN_TAC
            `c:(((1->num)->B)#((1->num)->B)->bool)->B` THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_IMAGE] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o
      find_term (can (PART_MATCH (lhand o rand) RING_SUM_IMAGE)) o snd) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC
         [`x:(((1->num)->real)#((1->num)->real)->bool)`;
             `y:(((1->num)->real)#((1->num)->real)->bool)`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `h:real->B`] LAURENT_COEFFEMB_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[SUBSET];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]] THEN
    DISCH_THEN(LABEL_TAC "sl") THEN
    MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`;
        `t0:(((1->num)->real)#((1->num)->real)->bool)->bool`]
      (INST_TYPE [`:int`,`:I`] LI_COORD_INDEPENDENT)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPEC `\x:(((1->num)->real)#((1->num)->real)->bool) i.
        laurent_coeff rational_field i x`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[LAURENT_COEFF_IN_CARRIER; SUBSET]; ALL_TAC] THEN
      X_GEN_TAC `e:(((1->num)->real)#((1->num)->real)->bool)->real`
          THEN STRIP_TAC THEN
      MATCH_MP_TAC qi THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
      MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `rational_field` THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD; RING_SUM; RING_0] THEN
      X_GEN_TAC `i:int` THEN
      REWRITE_TAC[MATCH_MP LRF_COEFF_0 FIELD_RATIONAL_FIELD] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) LI_COEFF_RING_SUM o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN
        ASM_SMT_TAC[RING_MUL; LAURENT_CONST; SUBSET; FIELD_RATIONAL_FIELD];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
      TRANS_TAC EQ_TRANS `ring_sum rational_field t0
        (\x:(((1->num)->real)#((1->num)->real)->bool). ring_mul rational_field
            (e x) (laurent_coeff rational_field i x))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ
           THEN X_GEN_TAC `x:(((1->num)->real)#((1->num)->real)->bool)`
               THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC LI_COEFF_CONST_MUL THEN
        ASM_SMT_TAC[FIELD_RATIONAL_FIELD; SUBSET];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o ISPEC `\x:(((1->num)->real)#((1->num)->real)->bool).
        (c:(((1->num)->B)#((1->num)->B)->bool)->B) (laurent_coeffmap
            (rational_field,l) (h:real->B) x)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
    USE_THEN "sl" (MP_TAC o AP_TERM `laurent_coeff (l:B ring) i`) THEN
    REWRITE_TAC[MATCH_MP LRF_COEFF_0 (ASSUME `field(l:B ring)`)] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LI_COEFF_RING_SUM o
      lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[RING_MUL; LAURENT_CONST; LAURENT_COEFFMAP; SUBSET];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
    MATCH_MP_TAC(MESON[] `(a:B) = b ==> a = z ==> b = z`) THEN
    MATCH_MP_TAC RING_SUM_EQ
        THEN X_GEN_TAC `x:(((1->num)->real)#((1->num)->real)->bool)`
            THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `laurent_coeffmap (rational_field,l)
        (h:real->B) x IN ring_carrier(laurent_field l) /\
      (!i. laurent_coeff l i (laurent_coeffmap (rational_field,l)
          (h:real->B) x) = h(laurent_coeff rational_field i x))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC LAURENT_COEFFMAP THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_mul l ((c:(((1->num)->B)#((1->num)->B)->bool)->B)
        (laurent_coeffmap (rational_field,l) (h:real->B) x))
      (laurent_coeff l i (laurent_coeffmap (rational_field,l) (h:real->B) x))`
          THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LI_COEFF_CONST_MUL THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[]])))));;

(* ------------------------------------------------------------------------- *)
(* The p-th power map in characteristic p.                                   *)
(* ------------------------------------------------------------------------- *)

let MC_COEFF_SHIFT = prove
 (`!(s:(1->num)->A) i.
        coeff i (\m:1->num. coeff (m one + 1) s) = coeff (i + 1) s`,
  REWRITE_TAC[COEFF]);;

let MC_POWSER_SHIFT = prove
 (`!(k:A ring) s.
        s IN ring_carrier(powser_ring k (:1))
        ==> (\m:1->num. coeff (m one + 1) s) IN
            ring_carrier(powser_ring k (:1)) /\
            s = poly_add k (poly_const k (coeff 0 s))
                  (poly_mul k (poly_var k one)
                     (\m:1->num. coeff (m one + 1) s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LRW_POWSER1_CARRIER; MC_COEFF_SHIFT] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_powerseries (k:A ring) (\m:1->num. coeff (m one + 1) s)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POWERSERIES_COEFF; MC_COEFF_SHIFT]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_CONST; COEFF_POLY_VAR_MUL;
               MC_COEFF_SHIFT] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD_LZERO] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let MC_POWSER_FROB_DECOMP = prove
 (`!(k:A ring) p s.
        prime p /\ ring_char k = p /\
        s IN ring_carrier(powser_ring k (:1))
        ==> poly_pow k s p =
            poly_add k (poly_const k (ring_pow k (coeff 0 s) p))
              (poly_mul k (poly_pow k (poly_var k one) p)
                 (poly_pow k (\m:1->num. coeff (m one + 1) s) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(1->num)->A`] MC_POWSER_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = \m:1->num. coeff (m one + 1) (s:(1->num)->A)` THEN
  ABBREV_TAC `c = coeff 0 (s:(1->num)->A)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_MESON_TAC[LRW_POWSER1_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN `ring_char(powser_ring (k:A ring) (:1)) = p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_MONOMORPHISM_POWSER_CONST) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_const k (c:A) IN ring_carrier(powser_ring k (:1)) /\
    poly_var k one IN ring_carrier(powser_ring (k:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`; `1`;
                 `poly_const (k:A ring) c :(1->num)->A`;
                 `ring_mul (powser_ring (k:A ring) (:1)) (poly_var k one)
                    (t:(1->num)->A)`]
    FROBENIUS_ADD_POWER) THEN
  ASM_SIMP_TAC[EXP_1; RING_MUL; RING_MUL_POW] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POWSER_CONST) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `p:num`] o
    MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let MC_POWSER_FROB_STEP = prove
 (`!(k:A ring) p s d.
        prime p /\ ring_char k = p /\
        s IN ring_carrier(powser_ring k (:1))
        ==> coeff d (poly_pow k s p) =
            ring_add k (if d = 0 then ring_pow k (coeff 0 s) p else ring_0 k)
             (if d < p then ring_0 k
              else coeff (d - p)
                    (poly_pow k (\m:1->num. coeff (m one + 1) s) p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `s:(1->num)->A`]
    MC_POWSER_FROB_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN
   `ring_powerseries (k:A ring)
      (poly_pow k (\m:1->num. coeff (m one + 1) s) p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POWERSERIES_POW THEN
    REWRITE_TAC[RING_POWERSERIES_COEFF; MC_COEFF_SHIFT] THEN
    ASM_MESON_TAC[LRW_POWSER1_CARRIER];
    ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_CONST; COEFF_POLY_VARPOW_MUL]]);;

let MC_POWSER_FROB_COEFF_MUL = prove
 (`!(k:A ring) p q s.
        prime p /\ ring_char k = p /\
        s IN ring_carrier(powser_ring k (:1))
        ==> coeff (p * q) (poly_pow k s p) = ring_pow k (coeff q s) p`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN X_GEN_TAC `s:(1->num)->A` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [LRW_POWSER1_CARRIER]) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `s:(1->num)->A`]
    MC_POWSER_FROB_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; LT_NZ] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_POW];
    MP_TAC(ISPECL [`k:A ring`; `s:(1->num)->A`] MC_POWSER_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `\m:1->num. coeff (m one + 1) (s:(1->num)->A)`) THEN
    ASM_REWRITE_TAC[MC_COEFF_SHIFT] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_EQ_0; ADD_SUB2;
                    ARITH_RULE `~(p + n < p:num)`; ADD1] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_POW]]);;

let MC_POWSER_FROB_COEFF_NDIV = prove
 (`!(k:A ring) p j s.
        prime p /\ ring_char k = p /\
        s IN ring_carrier(powser_ring k (:1)) /\ ~(p divides j)
        ==> coeff j (poly_pow k s p) = ring_0 k`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN X_GEN_TAC `s:(1->num)->A` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(j = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `s:(1->num)->A`; `j:num`]
    MC_POWSER_FROB_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(1->num)->A`] MC_POWSER_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j - p:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
    `\m:1->num. coeff (m one + 1) (s:(1->num)->A)`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `~(p divides (j:num))` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    DISCH_TAC THEN SUBGOAL_THEN `j = (j - p) + p:num` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_MESON_TAC[DIVIDES_ADD; DIVIDES_REFL]];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]]);;

let MC_POWSER_FROB_ICOEFF = prove
 (`!(k:A ring) p s (e:int).
        prime p /\ ring_char k = p /\
        s IN ring_carrier(powser_ring k (:1))
        ==> (if &0 <= e then coeff (num_of_int e) (poly_pow k s p)
             else ring_0 k) =
            if &p divides e
            then ring_pow k (if &0 <= e div &p
                             then coeff (num_of_int(e div &p)) s
                             else ring_0 k) p
            else ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= (e:int)` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT) THEN
    ABBREV_TAC `n = num_of_int e` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM num_divides; INT_OF_NUM_DIV; INT_POS;
                NUM_OF_INT_OF_NUM] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST1_TAC o
        REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[DIV_MULT; MC_POWSER_FROB_COEFF_MUL];
      ASM_MESON_TAC[MC_POWSER_FROB_COEFF_NDIV]];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides]) THEN
    ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN
    SUBGOAL_THEN `~(&0 <= (d:int))` (fun th -> REWRITE_TAC[th]) THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(&0 <= &p * (d:int))` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC INT_LE_MUL THEN
      ASM_REWRITE_TAC[INT_POS];
      ASM_REWRITE_TAC[RING_POW_ZERO]]]);;

let LAURENT_POW_CHAR_QEXPAND = prove
 (`!(k:A ring) p z.
        field k /\ prime p /\ ring_char k = p /\
        z IN ring_carrier(laurent_field k)
        ==> ring_pow (laurent_field k) z p =
            laurent_coeffmap (k,k) (\x. ring_pow k x p)
                             (laurent_qexpand k p z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\x:A. ring_pow k x p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`;
                 `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\x:A. ring_pow k x p`;
                 `laurent_qexpand (k:A ring) p z`] LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  X_GEN_TAC `i:int` THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `m:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field k)
      (ring_div (laurent_field k) (laurent_embed k s)
         (ring_pow (laurent_field k) (laurent_t k) m)) p =
    ring_div (laurent_field k)
      (laurent_embed k (ring_pow (powser_ring k (:1)) s p))
      (ring_pow (laurent_field k) (laurent_t (k:A ring)) (m * p))`
  SUBST1_TAC THENL
   [MP_TAC(ISPEC `laurent_field (k:A ring)` RING_PULL_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`laurent_embed (k:A ring) s`;
      `ring_pow (laurent_field k) (laurent_t (k:A ring)) m`; `p:num`] o
     CONJUNCT1) THEN
    ASM_SIMP_TAC[LRF_EMBED; LRF_T_POW] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_REP; RING_POW] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES] THEN
  ASM_SIMP_TAC[MC_POWSER_FROB_ICOEFF] THEN
  ASM_CASES_TAC `&p divides (i:int)` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `d:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides]) THEN
    SUBGOAL_THEN `&p * d + &(m * p):int = &p * (d + &m)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MC_INT_DIV_LMUL; INTEGER_RULE `!a b:int. a divides a * b`];
    SUBGOAL_THEN `~(&p divides (i + &(m * p):int))`
     (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `~(&p divides (i:int))` THEN
      REWRITE_TAC[CONTRAPOS_THM; GSYM INT_OF_NUM_MUL] THEN
      MATCH_ACCEPT_TAC(INTEGER_RULE
       `!a b c:int. a divides b + c * a ==> a divides b`);
      ASM_REWRITE_TAC[RING_POW_ZERO]]]);;

(* Over a field k of characteristic p: the coefficients of z^p.              *)
let LAURENT_COEFF_POW_CHAR = prove
 (`!(k:A ring) p z i.
        field k /\ prime p /\ ring_char k = p /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i (ring_pow (laurent_field k) z p) =
            if &p divides i then ring_pow k (laurent_coeff k (i div &p) z) p
            else ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\x:A. ring_pow k x p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`;
                 `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_POW_CHAR_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`;
                 `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\x:A. ring_pow k x p`;
                 `laurent_qexpand (k:A ring) p z`] LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_POW_ZERO]);;

let LAURENT_POW_CHAR_QEXPAND_FIXED = prove
 (`!(k:A ring) p z.
        field k /\ prime p /\ ring_char k = p /\
        z IN ring_carrier(laurent_field k) /\
        (!i. ring_pow k (laurent_coeff k i z) p = laurent_coeff k i z)
        ==> ring_pow (laurent_field k) z p = laurent_qexpand k p z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\x:A. ring_pow k x p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`;
                 `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_POW_CHAR_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`;
                 `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\x:A. ring_pow k x p`;
                 `laurent_qexpand (k:A ring) p z`] LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_POW_ZERO]);;

(* Over a field k; a Laurent series over the integers mapped to k is here a  *)
(* series whose coefficients are all of the form ring_of_int k n.            *)
let LAURENT_POW_CHAR_QEXPAND_INT = prove
 (`!(k:A ring) p z.
        field k /\ prime p /\ ring_char k = p /\
        z IN ring_carrier(laurent_field k) /\
        (!i. ?n. laurent_coeff k i z = ring_of_int k n)
        ==> ring_pow (laurent_field k) z p = laurent_qexpand k p z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\x:A. ring_pow k x p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_POW_CHAR_QEXPAND_FIXED THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:int` SUBST1_TAC o SPEC `i:int`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:int` o MATCH_MP
    RING_HOMOMORPHISM_RING_OF_INT) THEN
  REWRITE_TAC[]);;
