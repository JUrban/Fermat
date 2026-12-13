(* ========================================================================= *)
(* Kummer theory of the rational field in cocycle form: the general part.    *)
(*                                                                           *)
(* For a Galois extension (k,l) h, finite or not, a crossed homomorphism c   *)
(* of the Galois group into l^x that is trivial on the pointwise stabilizer  *)
(* of a finite set is g |-> g(b)/b for some b in l^x                         *)
(* (GALOIS_HILBERT_90_FINITE_LEVEL, Hilbert's Theorem 90 in the form of      *)
(* kummer.ml's GALOIS_CONTINUOUS_CROSSED_HOMOMORPHISMS_UNIT_GROUP), and if   *)
(* its values are n-th roots of unity then b^n lies in h(k)                  *)
(* (GALOIS_KUMMER_FINITE_LEVEL).                                             *)
(*                                                                           *)
(* Over an algebraic closure k of the rational field (k algebraically closed *)
(* of characteristic 0, Galois over its prime field) and a place (v,m) of k  *)
(* over a prime r: if b^q = u w with u rational and w a unit of v, and the   *)
(* inertia group of the place fixes b, then u is a unit of Z_(r) times the   *)
(* q-th power of a rational, that is, q divides ord_r(u)                     *)
(* (QBAR_INERTIA_FIXED_ROOT_UNIT_CLASS, by the discrete valuation ring of    *)
(* the inertia field of flatkummer.ml's QBAR_INERTIA_DVR_DATUM, in which r   *)
(* is a uniformizer: an element fixed by the inertia group is a power of r   *)
(* times a unit of v, QBAR_INERTIA_FIXED_DECOMPOSITION). A nonzero rational  *)
(* that is a unit of Z_(r) times a q-th power for every prime r is plus or   *)
(* minus a q-th power (PRIME_SUBFIELD_POWER_CLASS_GLOBAL: the integers are a *)
(* principal ideal domain with units 1 and -1, here through the index theory *)
(* of Library/prime.ml: a positive number all of whose prime indices are     *)
(* divisible by q is a q-th power, PERFECT_POWER_INDEX).                     *)
(* ========================================================================= *)

needs "FLT/flatkummer.ml";;
needs "FLT/kummer.ml";;

let mg_kummer_rational_base_saved_interface = !the_interface;;
let mg_kummer_rational_base_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Perfect powers by indices.                                                *)
(* ------------------------------------------------------------------------- *)

let PERFECT_POWER_INDEX = prove
 (`!q n. ~(n = 0) /\ (!r. prime r ==> q divides index r n)
         ==> ?t. n = t EXP q`,
  GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "idx")) THEN
  ASM_CASES_TAC `n = 1` THENL
   [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[EXP_ONE]; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(index r n = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INDEX_EQ_0] THEN ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0) /\ q <= index r n` STRIP_ASSUME_TAC THENL
   [USE_THEN "idx" (MP_TAC o C MATCH_MP (ASSUME `prime r`) o SPEC `r:num`) THEN
    ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r EXP q) divides n` MP_TAC THENL
   [ASM_REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX]; ALL_TAC] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(r EXP q = 0) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0]; ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `m:num`) THEN
  ANTS_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m = 1 * m`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
    MATCH_MP_TAC(ARITH_RULE `~(x = 0) /\ ~(x = 1) ==> 1 < x`) THEN
    ASM_REWRITE_TAC[EXP_EQ_1] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `r':num` THEN DISCH_TAC THEN
    REMOVE_THEN "idx" (MP_TAC o SPEC `r':num`) THEN
    ASM_SIMP_TAC[INDEX_MUL; INDEX_EXP] THEN
    SPEC_TAC(`index r' m`,`y:num`) THEN SPEC_TAC(`index r' r`,`x:num`) THEN
    CONV_TAC NUMBER_RULE;
    DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST1_TAC) THEN
    EXISTS_TAC `r * t` THEN REWRITE_TAC[MULT_EXP]]);;

(* ------------------------------------------------------------------------- *)
(* The units of Z_(r) as fractions.                                          *)
(* ------------------------------------------------------------------------- *)

let FIELD_DIV_MUL_DENOMINATOR = prove
 (`!(k:A ring) x y.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        ~(y = ring_0 k)
        ==> ring_mul k (ring_div k x y) y = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_RID]);;

let RAT_LOCALIZED_AT_UNIT_FRACTION = prove
 (`!(k:A ring) r w.
        field k /\ ring_char k = 0 /\ prime r /\
        ring_unit (subring_generated k (rat_localized_at k r)) w
        ==> ?a b:int. ~(&r divides a) /\ ~(&r divides b) /\
                      w = ring_div k (ring_of_int k a) (ring_of_int k b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:num`] RAT_LOCALIZED_AT_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_unit (subring_generated k (rat_localized_at k r)) (w:A)` THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
  REWRITE_TAC[rat_localized_at; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `b':int` STRIP_ASSUME_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN `~(b:int = &0) /\ ~(b':int = &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_MESON_TAC[INTEGER_RULE `!d:int. d divides &0`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:int) * a' = b * b'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(a:int) * a'`; `(b:int) * b'`]
      RING_OF_INT_EQ_CHAR_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_OF_INT_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `!k w w' A B A' B':A.
          w IN ring_carrier k /\ w' IN ring_carrier k /\
          A IN ring_carrier k /\ B IN ring_carrier k /\
          A' IN ring_carrier k /\ B' IN ring_carrier k /\
          ring_mul k w B = A /\ ring_mul k w' B' = A' /\
          ring_mul k w w' = ring_1 k
          ==> ring_mul k A A' = ring_mul k B B'`) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_div k (ring_of_int k a) (ring_of_int k b):A`;
      `ring_inv k (ring_div k (ring_of_int k a) (ring_of_int k b)):A`] THEN
    REWRITE_TAC[RING_OF_INT] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[RING_DIV; RING_OF_INT];
      SIMP_TAC[RING_INV; RING_DIV; RING_OF_INT];
      MATCH_MP_TAC FIELD_DIV_MUL_DENOMINATOR THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_OF_INT_EQ_0_CHAR_0];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_DIV_MUL_DENOMINATOR THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_OF_INT_EQ_0_CHAR_0];
      MATCH_MP_TAC RING_MUL_RINV THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&r:int) divides b * b'` MP_TAC THENL
   [UNDISCH_TAC `(a:int) * a' = b * b'` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[INTEGER_RULE `!d a b:int. d divides a ==> d divides a * b`];
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The integers are a principal ideal domain with units 1 and -1, in the     *)
(* form used here: a fraction a / b that is, for every prime r, an r-unit    *)
(* times a q-th power, has |a b^(q-1)| a q-th power.                         *)
(* ------------------------------------------------------------------------- *)

let INT_PERFECT_POWER_LOCAL = prove
 (`!q (a:int) (b:int).
        ~(q = 0) /\ ~(a = &0) /\ ~(b = &0) /\
        (!r. prime r
             ==> ?a1 b1 a3 b3:int.
                    ~(&r divides a1) /\ ~(&r divides b1) /\ ~(b3 = &0) /\
                    a * b1 * b3 pow q = b * a1 * a3 pow q)
        ==> ?t. abs(a * b pow (q - 1)) = &t pow q`,
  GEN_TAC THEN MP_TAC(SPEC `q:num` num_CASES) THEN
  ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  REWRITE_TAC[SUC_SUB1] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loc"))) THEN
  SUBGOAL_THEN `?na nb. abs(a:int) = &na /\ abs(b:int) = &nb`
  STRIP_ASSUME_TAC THENL
   [MESON_TAC[INT_OF_NUM_EXISTS; INT_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(na = 0) /\ ~(nb = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_ABS_ZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_OF_NUM_POW; INT_OF_NUM_MUL;
                  INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC PERFECT_POWER_INDEX THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  REMOVE_THEN "loc" (MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `a3:int`; `b3:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?m1 n1 m3 n3. abs(a1:int) = &m1 /\ abs(b1:int) = &n1 /\
                  abs(a3:int) = &m3 /\ abs(b3:int) = &n3`
  STRIP_ASSUME_TAC THENL
   [MESON_TAC[INT_OF_NUM_EXISTS; INT_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(r divides m1) /\ ~(r divides n1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[num_divides; INT_DIVIDES_RABS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(m1 = 0) /\ ~(n1 = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n3 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_ABS_ZERO]; ALL_TAC] THEN
  UNDISCH_TAC `(a:int) * b1 * b3 pow SUC m = b * a1 * a3 pow SUC m` THEN
  DISCH_THEN(MP_TAC o AP_TERM `abs:int->int`) THEN
  ASM_REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_OF_NUM_POW; INT_OF_NUM_MUL;
                  INT_OF_NUM_EQ] THEN
  ASM_CASES_TAC `m3 = 0` THENL
   [ASM_REWRITE_TAC[EXP; MULT_CLAUSES; MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `index r`) THEN
  ASM_SIMP_TAC[INDEX_MUL; INDEX_EXP; INDEX_ZERO; MULT_EQ_0; EXP_EQ_0;
               ADD_CLAUSES] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!q x y z:num. x + q * y = q * z ==> q divides x`) THEN
  MAP_EVERY EXISTS_TAC [`index r n3`; `index r nb + index r m3`] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[MULT_CLAUSES; LEFT_ADD_DISTRIB] THEN
  ARITH_TAC);;

let PRIME_SUBFIELD_POWER_CLASS_GLOBAL = prove
 (`!(k:A ring) q u.
        field k /\ ring_char k = 0 /\ ~(q = 0) /\
        u IN ring_carrier(subfield_generated k {}) /\ ~(u = ring_0 k) /\
        (!r. prime r
             ==> ?w c. ring_unit
                        (subring_generated k (rat_localized_at k r)) w /\
                       c IN ring_carrier(subfield_generated k {}) /\
                       u = ring_mul k w (ring_pow k c q))
        ==> ?t. t IN ring_carrier(subfield_generated k {}) /\
                (u = ring_pow k t q \/ u = ring_neg k (ring_pow k t q))`,
  GEN_TAC THEN GEN_TAC THEN MP_TAC(SPEC `q:num` num_CASES) THEN
  ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN X_GEN_TAC `u:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "loc"))))) THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` PRIME_SUBFIELD_CHAR_0) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "Q") THEN
  USE_THEN "Q" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN `~(a:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_div k (ring_of_int k (&0)) (ring_of_int k b):A = ring_0 k)` THEN
    REWRITE_TAC[RING_OF_INT_0; ring_div] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_int k b:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_div k (ring_of_int k a) (ring_of_int k b))
               (ring_of_int k b):A = ring_of_int k a`
  (LABEL_TAC "uB") THENL
   [MATCH_MP_TAC FIELD_DIV_MUL_DENOMINATOR THEN ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`SUC m`; `a:int`; `b:int`] INT_PERFECT_POWER_LOCAL) THEN
  ASM_REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN ANTS_TAC THENL
   [X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    REMOVE_THEN "loc" (MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` (X_CHOOSE_THEN `c:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
    USE_THEN "Q" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a3:int` (X_CHOOSE_THEN `b3:int`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    MP_TAC(ISPECL [`k:A ring`; `r:num`; `w:A`]
      RAT_LOCALIZED_AT_UNIT_FRACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:int` (X_CHOOSE_THEN `b1:int`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`a1:int`; `b1:int`; `a3:int`; `b3:int`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(b1:int = &0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      ASM_MESON_TAC[INTEGER_RULE `!d:int. d divides &0`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(a:int) * b1 * b3 pow SUC m`;
                   `(b:int) * a1 * a3 pow SUC m`] RING_OF_INT_EQ_CHAR_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_POW] THEN
    MATCH_MP_TAC(RING_RULE
     `!k A B A1 B1 A3q B3q u w cq:A.
          A IN ring_carrier k /\ B IN ring_carrier k /\
          A1 IN ring_carrier k /\ B1 IN ring_carrier k /\
          A3q IN ring_carrier k /\ B3q IN ring_carrier k /\
          u IN ring_carrier k /\ w IN ring_carrier k /\
          cq IN ring_carrier k /\
          ring_mul k u B = A /\ ring_mul k w B1 = A1 /\
          ring_mul k cq B3q = A3q /\ u = ring_mul k w cq
          ==> ring_mul k A (ring_mul k B1 B3q) =
              ring_mul k B (ring_mul k A1 A3q)`) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_div k (ring_of_int k a) (ring_of_int k b):A`;
      `ring_div k (ring_of_int k a1) (ring_of_int k b1):A`;
      `ring_pow k (ring_div k (ring_of_int k a3) (ring_of_int k b3))
                  (SUC m):A`] THEN
    SIMP_TAC[RING_OF_INT; RING_POW; RING_DIV] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FIELD_DIV_MUL_DENOMINATOR THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_OF_INT_EQ_0_CHAR_0];
      SIMP_TAC[GSYM RING_MUL_POW; RING_DIV; RING_OF_INT] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC FIELD_DIV_MUL_DENOMINATOR THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_OF_INT_EQ_0_CHAR_0];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` (MP_TAC o MATCH_MP (INT_ARITH
   `!x y:int. abs x = y ==> x = y \/ x = --y`))) THEN
  SUBGOAL_THEN
   `ring_mul k
     (ring_pow k (ring_div k (ring_of_int k (&t)) (ring_of_int k b)) (SUC m))
     (ring_pow k (ring_of_int k b) (SUC m)):A =
    ring_pow k (ring_of_int k (&t)) (SUC m)`
  (LABEL_TAC "tq") THENL
   [SIMP_TAC[GSYM RING_MUL_POW; RING_DIV; RING_OF_INT] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC FIELD_DIV_MUL_DENOMINATOR THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_div k (ring_of_int k a) (ring_of_int k b))
               (ring_pow k (ring_of_int k b) (SUC m)):A =
    ring_mul k (ring_of_int k a) (ring_pow k (ring_of_int k b) m)`
  (LABEL_TAC "uq") THENL
   [REWRITE_TAC[ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_DIV; RING_OF_INT; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k /\
          ring_mul k x (ring_pow k (ring_of_int k b) (SUC m)) =
          ring_mul k (ring_of_int k a) (ring_pow k (ring_of_int k b) m)
          ==> ring_div k (ring_of_int k a) (ring_of_int k b) = x`
  (LABEL_TAC "uniq") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `ring_pow k (ring_of_int k b) (SUC m):A`] THEN
    ASM_SIMP_TAC[RING_DIV; RING_OF_INT; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (MP_TAC o AP_TERM `ring_of_int (k:A ring)`)) THEN
  REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_POW; RING_OF_INT_NEG] THEN
  DISCH_TAC THEN
  EXISTS_TAC `ring_div k (ring_of_int k (&t)) (ring_of_int k b):A` THEN
  (CONJ_TAC THENL
    [MAP_EVERY EXISTS_TAC [`&t:int`; `b:int`] THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THENL
   [DISJ1_TAC THEN REMOVE_THEN "uniq" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_POW; RING_DIV; RING_OF_INT];
    DISJ2_TAC THEN REMOVE_THEN "uniq" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_POW; RING_DIV; RING_OF_INT; RING_NEG;
                 RING_MUL_LNEG]]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert's Theorem 90 and Kummer theory for crossed homomorphisms that     *)
(* are trivial on the pointwise stabilizer of a finite set (the              *)
(* continuous ones).                                                         *)
(* ------------------------------------------------------------------------- *)

let GALOIS_HILBERT_90_FINITE_LEVEL = prove
 (`!(h:A->B) k l c s.
        galois_extension(k,l) h /\ FINITE s /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> c g IN ring_carrier l /\ ~(c g = ring_0 l)) /\
        (!g g'. g IN group_carrier(galois_group(k,l) h) /\
                g' IN group_carrier(galois_group(k,l) h)
                ==> c(g o g') = ring_mul l (c g) (g(c g'))) /\
        (!g. g IN group_carrier(galois_group(k,l) h) /\
             (!x. x IN s ==> g x = x)
             ==> c g = ring_1 l)
        ==> ?b. b IN ring_carrier l /\ ~(b = ring_0 l) /\
                !g. g IN group_carrier(galois_group(k,l) h)
                    ==> g b = ring_mul l (c g) b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val")
     (CONJUNCTS_THEN2 (LABEL_TAC "coc") (LABEL_TAC "lev"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier(galois_group(k,l) (h:A->B))) (c:(B->B)->B) IN
    continuous_crossed_homomorphisms (galois_group(k,l) h)
     (krull_topology(k,l) h)
     (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x)`
  MP_TAC THENL
   [SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS;
             TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; FST; UNIT_GROUP;
                  RESTRICTION_IN_EXTENSIONAL; CONJUNCT2 GALOIS_GROUP] THEN
      ASM_SIMP_TAC[RESTRICTION; GALOIS_GROUP_COMPOSE; FIELD_UNIT];
      ALL_TAC] THEN
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    EXISTS_TAC
     `{f:B->B | f IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !x. x IN s ==> f x = g x}` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[krull_topology] THEN
      MATCH_MP_TAC OPEN_IN_POINTWISE_TOPOLOGY_AGREE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    X_GEN_TAC `f:B->B` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `(g:B->B) permutes ring_carrier l /\ ring_homomorphism(l,l) g`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(g:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
      REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(inverse g o f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->B) = (g:B->B) o (inverse g o f)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_MESON_TAC[PERMUTES_INVERSES];
      ALL_TAC] THEN
    USE_THEN "coc" (fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN `(c:(B->B)->B) (inverse (g:B->B) o (f:B->B)) = ring_1 l`
    SUBST1_TAC THENL
     [USE_THEN "lev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[o_THM] THEN
      ASM_SMT_TAC[PERMUTES_INVERSES];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GALOIS_CONTINUOUS_CROSSED_HOMOMORPHISMS_UNIT_GROUP] THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE; FST; UNIT_GROUP;
              IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
  EXISTS_TAC `b:B` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [MATCH_MP FIELD_UNIT (ASSUME `field(l:B ring)`)]) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:B->B) b IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GALOIS_GROUP; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_RID]);;

let GALOIS_KUMMER_FINITE_LEVEL = prove
 (`!(h:A->B) k l n c s.
        galois_extension(k,l) h /\ FINITE s /\ ~(n = 0) /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> c g IN ring_carrier l /\ ring_pow l (c g) n = ring_1 l) /\
        (!g g'. g IN group_carrier(galois_group(k,l) h) /\
                g' IN group_carrier(galois_group(k,l) h)
                ==> c(g o g') = ring_mul l (c g) (g(c g'))) /\
        (!g. g IN group_carrier(galois_group(k,l) h) /\
             (!x. x IN s ==> g x = x)
             ==> c g = ring_1 l)
        ==> ?b. b IN ring_carrier l /\ ~(b = ring_0 l) /\
                ring_pow l b n IN IMAGE h (ring_carrier k) /\
                !g. g IN group_carrier(galois_group(k,l) h)
                    ==> g b = ring_mul l (c g) b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "val")
     (CONJUNCTS_THEN2 (LABEL_TAC "coc") (LABEL_TAC "lev")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:(B->B)->B`;
                 `s:B->bool`] GALOIS_HILBERT_90_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    REMOVE_THEN "val" (MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow l (ring_0 l:B) n = ring_1 l` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING; TRIVIAL_RING_10];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    FIXED_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_SIMP_TAC[RING_POW] THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (g:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_LID; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The elements fixed by the inertia group of a place over r are powers of r *)
(* times units of the place.                                                 *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_FIXED_DECOMPOSITION = prove
 (`!(k:A ring) r v m b.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime r /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &r divides n) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        (!s. s IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> s b = b)
        ==> ?i j e. ring_unit (subring_generated k v) e /\
                    ring_mul k (ring_pow k (ring_of_num k r) j) b =
                    ring_mul k (ring_pow k (ring_of_num k r) i) e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:num`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_DVR_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN SUBST1_TAC THEN
  INTRO_TAC "@d. dsub dv Zd dvr pid irr nonu galeq frac roots" THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k (d:A->bool)) = d /\
                d SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  REMOVE_THEN "frac" (MP_TAC o SPEC `b:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A` (X_CHOOSE_THEN `b0:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))))) THEN
  SUBGOAL_THEN `(b0:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul k b0 b:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (d:A->bool)`; `ring_of_num k r:A`;
                 `ring_mul k b0 b:A`] DVR_IRREDUCIBLE_UNIT_POW) THEN
  MP_TAC(ISPECL [`subring_generated k (d:A->bool)`; `ring_of_num k r:A`;
                 `b0:A`] DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `e2:A`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `e1:A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`i:num`; `j:num`; `ring_mul k e1 (ring_inv k e2):A`] THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier k /\ e2 IN ring_carrier k /\
    ring_inv k e1 IN v /\ ring_inv k e2 IN v /\ e1 IN v /\ e2 IN v`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; IN_SUBRING_MUL; RING_UNIT_MUL;
                 RING_UNIT_INV; RING_INV_MUL; RING_INV; RING_INV_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `!k Pi Pj e1 e2 e2i b:A.
        Pi IN ring_carrier k /\ Pj IN ring_carrier k /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\
        e2i IN ring_carrier k /\ b IN ring_carrier k /\
        ring_mul k (ring_mul k Pj e2) b = ring_mul k Pi e1 /\
        ring_mul k e2 e2i = ring_1 k
        ==> ring_mul k Pj b = ring_mul k Pi (ring_mul k e1 e2i)`) THEN
  EXISTS_TAC `e2:A` THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_NUM; RING_INV; RING_MUL_RINV] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The valuation criterion: if the inertia group at a place over r fixes b,  *)
(* and b^q = u w with u rational and w a unit of the place, then u is a unit *)
(* of Z_(r) times the q-th power of a rational: q divides ord_r(u).          *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_FIXED_ROOT_UNIT_CLASS = prove
 (`!(k:A ring) q r v m b u w.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime r /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &r divides n) /\
        ~(q = 0) /\ b IN ring_carrier k /\
        u IN ring_carrier(subfield_generated k {}) /\ ~(u = ring_0 k) /\
        ring_unit (subring_generated k v) w /\
        ring_pow k b q = ring_mul k u w /\
        (!s. s IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> s b = b)
        ==> ?w' c. ring_unit
                     (subring_generated k (rat_localized_at k r)) w' /\
                   c IN ring_carrier(subfield_generated k {}) /\
                   u = ring_mul k w' (ring_pow k c q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (k:A ring) {}) subfield_of k /\
    ring_carrier(subfield_generated (k:A ring) {}) subring_of k /\
    ring_carrier(subfield_generated (k:A ring) {}) SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_SUBFIELD_GENERATED; SUBFIELD_IMP_SUBRING_OF;
                  subring_of];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_unit (subring_generated k v) (w:A)` THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ w IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(b:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow k (ring_0 k:A) q = ring_mul k u w` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN ASM_SMT_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:num`; `v:A->bool`; `m:A->bool`; `b:A`]
    QBAR_INERTIA_FIXED_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
   (X_CHOOSE_THEN `e:A` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_of_num k r) i IN
    ring_carrier(subfield_generated (k:A ring) {}) /\
    ring_pow k (ring_of_num k r) j IN
    ring_carrier(subfield_generated (k:A ring) {}) /\
    ~(ring_pow k (ring_of_num k r) i:A = ring_0 k) /\
    ~(ring_pow k (ring_of_num k r) j:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW; IN_SUBRING_NUM; INTEGRAL_DOMAIN_POW_EQ_0;
                 RING_OF_NUM] THEN
    ASM_SMT_TAC[RING_CHAR_EQ_0; PRIME_0];
    ALL_TAC] THEN
  ABBREV_TAC `Pi:A = ring_pow k (ring_of_num k r) i` THEN
  ABBREV_TAC `Pj:A = ring_pow k (ring_of_num k r) j` THEN
  ABBREV_TAC `Q = ring_carrier(subfield_generated (k:A ring) {})` THEN
  SUBGOAL_THEN `(Pi:A) IN ring_carrier k /\ Pj IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k Pj q) (ring_mul k u w):A =
    ring_mul k (ring_pow k Pi q) (ring_pow k e q)`
  (LABEL_TAC "rel") THENL
   [UNDISCH_TAC `ring_mul k Pj b:A = ring_mul k Pi e` THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x:A. ring_pow k x q`) THEN
    ASM_SIMP_TAC[RING_MUL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k w (ring_inv k w):A = ring_1 k /\
    ring_mul k (ring_pow k Pi q) (ring_inv k (ring_pow k Pi q)) = ring_1 k /\
    ring_mul k (ring_pow k Pj q) (ring_pow k (ring_inv k Pj) q) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_RINV];
      MATCH_MP_TAC FIELD_MUL_RINV THEN
      ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
      ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV;
                   RING_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k e q) (ring_inv k w):A IN v /\
    ring_unit k (ring_mul k (ring_pow k e q) (ring_inv k w):A) /\
    ring_inv k (ring_mul k (ring_pow k e q) (ring_inv k w)):A IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV_MUL; RING_INV_POW; RING_INV_INV; RING_POW; RING_INV;
                 IN_SUBRING_MUL; IN_SUBRING_POW; RING_UNIT_MUL; RING_UNIT_POW;
                 RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k e q) (ring_inv k w):A IN Q`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (ring_pow k e q) (ring_inv k w):A =
      ring_mul k u (ring_mul k (ring_pow k Pj q)
                               (ring_inv k (ring_pow k Pi q)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!k u w wi Piq Piqi Pjq eq:A.
          u IN ring_carrier k /\ w IN ring_carrier k /\
          wi IN ring_carrier k /\ Piq IN ring_carrier k /\
          Piqi IN ring_carrier k /\ Pjq IN ring_carrier k /\
          eq IN ring_carrier k /\
          ring_mul k Piq Piqi = ring_1 k /\ ring_mul k w wi = ring_1 k /\
          ring_mul k Pjq (ring_mul k u w) = ring_mul k Piq eq
          ==> ring_mul k eq wi = ring_mul k u (ring_mul k Pjq Piqi)`) THEN
      MAP_EVERY EXISTS_TAC [`w:A`; `ring_pow k Pi q:A`] THEN
      ASM_SIMP_TAC[RING_POW; RING_INV];
      MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[IN_SUBFIELD_POW; IN_SUBFIELD_INV]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k (ring_pow k e q) (ring_inv k w):A`;
    `ring_mul k Pi (ring_inv k Pj):A`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `r:num`] RAT_LOCALIZED_AT_DVR) THEN
    MP_TAC(ISPECL [`k:A ring`; `r:num`; `v:A->bool`; `m:A->bool`]
      RAT_LOCALIZED_AT_PLACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[IN_INTER] THEN MATCH_MP_TAC IN_SUBFIELD_INV THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_INV];
    ASM_SIMP_TAC[RING_MUL_POW; RING_INV] THEN
    MATCH_MP_TAC(RING_RULE
     `!k u w wi Piq Pjq Pjqi eq:A.
        u IN ring_carrier k /\ w IN ring_carrier k /\
        wi IN ring_carrier k /\ Piq IN ring_carrier k /\
        Pjq IN ring_carrier k /\ Pjqi IN ring_carrier k /\
        eq IN ring_carrier k /\
        ring_mul k Pjq Pjqi = ring_1 k /\ ring_mul k w wi = ring_1 k /\
        ring_mul k Pjq (ring_mul k u w) = ring_mul k Piq eq
        ==> u = ring_mul k (ring_mul k eq wi) (ring_mul k Piq Pjqi)`) THEN
    MAP_EVERY EXISTS_TAC [`w:A`; `ring_pow k Pj q:A`] THEN
    ASM_SIMP_TAC[RING_POW; RING_INV]]);;

the_interface := mg_kummer_rational_base_saved_interface;;
type_invention_error := mg_kummer_rational_base_saved_tie;;
