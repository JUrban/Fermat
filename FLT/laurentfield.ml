(* ========================================================================= *)
(* Laurent series k((t)) = Frac(k[[t]]) over a field k: the embedding of     *)
(* k[[t]], the variable t, coefficients for integer exponents and the order  *)
(* of a Laurent series, with their algebra (LAURENT_ lemmas, LRF_ helpers).  *)
(*                                                                           *)
(* The file needs only Library/ringtheory.ml.                                *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Fractions in the fraction ring of an integral domain.                     *)
(* ------------------------------------------------------------------------- *)

let FRACTION_RING_FRACTION = prove
 (`!(r:A ring) z.
        integral_domain r /\ z IN ring_carrier(fraction_ring r)
        ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                  ~(b = ring_0 r) /\
                  ring_mul (fraction_ring r) z
                    (ring_fractionate r {x | ring_regular r x} b) =
                  ring_fractionate r {x | ring_regular r x} a`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[fraction_ring; RING_LOCALIZATION_CARRIER; RING_MULTSYS_REGULAR] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier r /\ ~(b = ring_0 r)` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[INTEGRAL_DOMAIN_REGULAR; ring_regular]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_fractionate] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_MUL; RING_MULTSYS_REGULAR; IN_ELIM_THM;
               RING_REGULAR_1] THEN
  ASM_SIMP_TAC[GSYM RING_LOCALEQUIV_EQUIV; RING_MULTSYS_REGULAR; IN_ELIM_THM;
               RING_REGULAR_1; RING_MUL; RING_1; RING_REGULAR_MUL] THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV; RING_MULTSYS_REGULAR; IN_ELIM_THM;
               RING_REGULAR_1; RING_MUL; RING_1; RING_REGULAR_MUL] THEN
  EXISTS_TAC `ring_1 r:A` THEN REWRITE_TAC[RING_REGULAR_1] THEN
  ASM_SIMP_TAC[RING_MUL; RING_1; RING_REGULAR_IN_CARRIER] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Laurent series k((t)) as the fraction field of k[[t]], the variable t,    *)
(* coefficients (for integer exponents) and the order of a Laurent series.   *)
(* ------------------------------------------------------------------------- *)

let laurent_field = define
 `laurent_field (k:A ring) = fraction_ring(powser_ring k (:1))`;;

let laurent_embed = define
 `laurent_embed (k:A ring) =
        ring_fractionate (powser_ring k (:1))
                         {s | ring_regular (powser_ring k (:1)) s}`;;

let laurent_t = define
 `laurent_t (k:A ring) = laurent_embed k (poly_var k one)`;;

let laurent_coeff = define
 `laurent_coeff (k:A ring) (i:int) z =
        @c. ?s m. s IN ring_carrier(powser_ring k (:1)) /\
                  z = ring_div (laurent_field k) (laurent_embed k s)
                        (ring_pow (laurent_field k) (laurent_t k) m) /\
                  c = if &0 <= i + &m then coeff (num_of_int(i + &m)) s
                      else ring_0 k`;;

let laurent_ord = define
 `laurent_ord (k:A ring) z =
        @n:int. ~(laurent_coeff k n z = ring_0 k) /\
                !i. i < n ==> laurent_coeff k i z = ring_0 k`;;

(* ------------------------------------------------------------------------- *)
(* Power series in one variable: the carrier by coefficients.                *)
(* ------------------------------------------------------------------------- *)

let LRW_POWSER1_CARRIER = prove
 (`!(k:A ring) (p:(1->num)->A).
        p IN ring_carrier(powser_ring k (:1)) <=>
        !i. coeff i p IN ring_carrier k`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; RING_POWERSERIES_COEFF]);;

(* ------------------------------------------------------------------------- *)
(* Laurent series: coefficients and orders.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Power series over k and the Laurent field.                                *)
(* ------------------------------------------------------------------------- *)

let LRF_BASICS = prove
 (`!k:A ring.
        field k
        ==> integral_domain(powser_ring k (:1)) /\
            field(laurent_field k) /\
            ring_monomorphism(powser_ring k (:1),laurent_field k)
                             (laurent_embed k) /\
            poly_var k one IN ring_carrier(powser_ring k (:1)) /\
            ~(poly_var k one = poly_0 k) /\
            laurent_t k IN ring_carrier(laurent_field k) /\
            ~(laurent_t k = ring_0(laurent_field k))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `integral_domain(powser_ring (k:A ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POWSER_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(powser_ring (k:A ring) (:1),laurent_field k)
                     (laurent_embed k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[laurent_field; laurent_embed; RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var (k:A ring) one IN ring_carrier(powser_ring k (:1)) /\
    ~(poly_var k one = poly_0 k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_VAR_UNIV; GSYM FUN_EQ_COEFF; COEFF_POLY_VAR;
                COEFF_POLY_0; NOT_FORALL_THM] THEN
    EXISTS_TAC `1:num` THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[laurent_field; FRACTION_FIELD]; ALL_TAC] THEN
  REWRITE_TAC[laurent_t] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`; `laurent_field(k:A ring)`;
                   `laurent_embed(k:A ring)`; `poly_var (k:A ring) one`]
           RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* Embedding, powers of t, field identities, factorization t^m u.            *)
(* ------------------------------------------------------------------------- *)

let LRF_POWSER_CLOSED = prove
 (`!k:A ring.
        poly_0 k IN ring_carrier(powser_ring k (:1)) /\
        poly_1 k IN ring_carrier(powser_ring k (:1)) /\
        (!s. s IN ring_carrier(powser_ring k (:1))
             ==> poly_neg k s IN ring_carrier(powser_ring k (:1))) /\
        (!s s'. s IN ring_carrier(powser_ring k (:1)) /\
                s' IN ring_carrier(powser_ring k (:1))
                ==> poly_add k s s' IN ring_carrier(powser_ring k (:1)) /\
                    poly_mul k s s' IN ring_carrier(powser_ring k (:1))) /\
        (!m. poly_pow k (poly_var k one) m IN
             ring_carrier(powser_ring k (:1)))`,
  GEN_TAC THEN REWRITE_TAC[POWSER_CLAUSES] THEN
  SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
  GEN_TAC THEN MATCH_MP_TAC RING_POW THEN REWRITE_TAC[POWSER_VAR_UNIV]);;

let LRF_EMBED = prove
 (`!k:A ring.
        field k
        ==> (!s. s IN ring_carrier(powser_ring k (:1))
                 ==> laurent_embed k s IN ring_carrier(laurent_field k)) /\
            laurent_embed k (poly_0 k) = ring_0(laurent_field k) /\
            laurent_embed k (poly_1 k) = ring_1(laurent_field k) /\
            (!s. s IN ring_carrier(powser_ring k (:1))
                 ==> laurent_embed k (poly_neg k s) =
                     ring_neg (laurent_field k) (laurent_embed k s)) /\
            (!s s'. s IN ring_carrier(powser_ring k (:1)) /\
                    s' IN ring_carrier(powser_ring k (:1))
                    ==> laurent_embed k (poly_add k s s') =
                        ring_add (laurent_field k) (laurent_embed k s)
                                 (laurent_embed k s')) /\
            (!s s'. s IN ring_carrier(powser_ring k (:1)) /\
                    s' IN ring_carrier(powser_ring k (:1))
                    ==> laurent_embed k (poly_mul k s s') =
                        ring_mul (laurent_field k) (laurent_embed k s)
                                 (laurent_embed k s')) /\
            (!m. laurent_embed k (poly_pow k (poly_var k one) m) =
                 ring_pow (laurent_field k) (laurent_t k) m)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LRF_BASICS) THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring (k:A ring) (:1),laurent_field k)
                     (laurent_embed k)`
  (LABEL_TAC "hom") THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[POWSER_CLAUSES; laurent_t] THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                 MATCH_MP RING_HOMOMORPHISM_1 th;
                 MATCH_MP RING_HOMOMORPHISM_NEG th;
                 MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let LRF_T_POW = prove
 (`!(k:A ring) m.
        field k
        ==> ring_pow (laurent_field k) (laurent_t k) m IN
            ring_carrier(laurent_field k) /\
            ~(ring_pow (laurent_field k) (laurent_t k) m =
              ring_0(laurent_field k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LRF_BASICS) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]);;

let LRF_DIV_ADD = prove
 (`!f:B ring a b c.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_add f (ring_div f a c) (ring_div f b c) =
            ring_div f (ring_add f a b) c`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LRF_DIV_NEG = prove
 (`!f:B ring a c.
        field f /\ a IN ring_carrier f /\
        c IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_neg f (ring_div f a c) = ring_div f (ring_neg f a) c`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LRF_DIV_MUL = prove
 (`!f:B ring a b c d.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(c = ring_0 f) /\ ~(d = ring_0 f)
        ==> ring_mul f (ring_div f a c) (ring_div f b d) =
            ring_div f (ring_mul f a b) (ring_mul f c d)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LRF_MUL_DIV = prove
 (`!f:B ring a b c.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_mul f b (ring_div f a c) = ring_div f (ring_mul f b a) c`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LRF_DIV_DIV = prove
 (`!f:B ring a c d.
        field f /\ a IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(c = ring_0 f) /\ ~(d = ring_0 f)
        ==> ring_div f (ring_div f a c) d = ring_div f a (ring_mul f c d)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LRF_DIV_01 = prove
 (`!f:B ring c.
        field f /\ c IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_div f (ring_1 f) c = ring_inv f c /\
            ring_div f (ring_0 f) c = ring_0 f`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LRF_RING_CANCEL = prove
 (`!r:B ring z t u v a.
        z IN ring_carrier r /\ t IN ring_carrier r /\ u IN ring_carrier r /\
        v IN ring_carrier r /\ a IN ring_carrier r /\
        ring_mul r z (ring_mul r t u) = a /\ ring_mul r u v = ring_1 r
        ==> ring_mul r z t = ring_mul r a v`,
  RING_TAC);;

let LRF_POWSER_FACTOR = prove
 (`!(k:A ring) s.
        field k /\ s IN ring_carrier(powser_ring k (:1)) /\ ~(s = poly_0 k)
        ==> ?m u. u IN ring_carrier(powser_ring k (:1)) /\
                  ring_unit (powser_ring k (:1)) u /\
                  s = poly_mul k (poly_pow k (poly_var k one) m) u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?d. ~(coeff d (s:(1->num)->A) = ring_0 k)` MP_TAC THENL
   [UNDISCH_TAC `~(s:(1->num)->A = poly_0 k)` THEN
    REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_0; NOT_FORALL_THM];
    GEN_REWRITE_TAC LAND_CONV [num_WOP]] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "min" o REWRITE_RULE[]))) THEN
  EXISTS_TAC `d:num` THEN
  ABBREV_TAC `u = \mon:1->num. coeff (mon one + d) (s:(1->num)->A)` THEN
  SUBGOAL_THEN `!j. coeff j (u:(1->num)->A) = coeff (j + d) s`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[COEFF]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:(1->num)->A) IN ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(s:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
    ASM_REWRITE_TAC[LRW_POWSER1_CARRIER] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `u:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
    MP_TAC(SPEC `u:(1->num)->A` COEFF_0) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN
    UNDISCH_TAC `(s:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
    REWRITE_TAC[LRW_POWSER1_CARRIER] THEN SIMP_TAC[];
    REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `j:num` THEN
    SUBGOAL_THEN `ring_powerseries k (u:(1->num)->A)` ASSUME_TAC THENL
     [UNDISCH_TAC `(u:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
      REWRITE_TAC[LRW_POWSER1_CARRIER; RING_POWERSERIES_COEFF];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COEFF_POLY_VARPOW_MUL] THEN
    COND_CASES_TAC THENL
     [USE_THEN "min" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SUB_ADD; GSYM NOT_LT]]]);;

(* ------------------------------------------------------------------------- *)
(* The representation s / t^m.                                               *)
(* ------------------------------------------------------------------------- *)

let LRF_SETUP_TAC =
  FIRST_ASSUM(fun th ->
    if concl th = `field(k:A ring)` then
      STRIP_ASSUME_TAC(MATCH_MP LRF_EMBED th) THEN
      STRIP_ASSUME_TAC(MATCH_MP LRF_BASICS th)
    else NO_TAC);;

let LAURENT_FIELD = prove
 (`!k:A ring.
        field k
        ==> field(laurent_field k) /\
            ring_monomorphism(powser_ring k (:1),laurent_field k)
                             (laurent_embed k)`,
  SIMP_TAC[LRF_BASICS]);;

let LAURENT_REP = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> ?s m. s IN ring_carrier(powser_ring k (:1)) /\
                  z = ring_div (laurent_field k) (laurent_embed k s)
                        (ring_pow (laurent_field k) (laurent_t k) m)`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`;
                 `z:((1->num)->A)#((1->num)->A)->bool`]
         FRACTION_RING_FRACTION) THEN
  ASM_REWRITE_TAC[GSYM laurent_field; GSYM laurent_embed] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_RING_CLAUSES)] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:(1->num)->A`] LRF_POWSER_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `u:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `v = ring_inv (powser_ring k (:1)) (u:(1->num)->A)` THEN
  SUBGOAL_THEN
   `(v:(1->num)->A) IN ring_carrier(powser_ring k (:1)) /\
    poly_mul k u v = poly_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[POWSER_CLAUSES] THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`poly_mul k a (v:(1->num)->A)`; `m:num`] THEN
  ASM_SIMP_TAC[LRF_POWSER_CLOSED] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(prove
   (`!f x y z:B.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\ ~(y = ring_0 f) /\ ring_mul f z y = x
        ==> ring_div f x y = z`,
    REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
  ASM_SIMP_TAC[LRF_T_POW; LRF_POWSER_CLOSED] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `laurent_field(k:A ring)` LRF_RING_CANCEL) THEN
  EXISTS_TAC `laurent_embed k (u:(1->num)->A)` THEN
  ASM_SIMP_TAC[LRF_T_POW] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k)
      (ring_pow (laurent_field k) (laurent_t k) m)
      (laurent_embed k (u:(1->num)->A)) = laurent_embed k b /\
    ring_mul (laurent_field k) (laurent_embed k u) (laurent_embed k v) =
    laurent_embed k (poly_mul k u v)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[LRF_POWSER_CLOSED]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients.                                                             *)
(* ------------------------------------------------------------------------- *)

let LRF_COEFF_SHIFT = prove
 (`!(k:A ring) s n j.
        s IN ring_carrier(powser_ring k (:1))
        ==> (if &0 <= j
             then coeff (num_of_int j)
                        (poly_mul k s (poly_pow k (poly_var k one) n))
             else ring_0 k) =
            (if &0 <= j - &n then coeff (num_of_int(j - &n)) s
             else ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries k (s:(1->num)->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `(s:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
    REWRITE_TAC[LRW_POWSER1_CARRIER; RING_POWERSERIES_COEFF];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= (j:int)` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `J:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
    ASM_SIMP_TAC[COEFF_POLY_MUL_VARPOW; NUM_OF_INT_OF_NUM] THEN
    REWRITE_TAC[INT_SUB_LE; INT_OF_NUM_LE; GSYM NOT_LT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM NOT_LT; NUM_OF_INT_OF_NUM];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~(&0 <= (j:int))` THEN UNDISCH_TAC `&0 <= (j:int) - &n` THEN
    INT_ARITH_TAC]);;

let LRF_COEFF_EQ_REP = prove
 (`!(k:A ring) s s' m m'.
        s IN ring_carrier(powser_ring k (:1)) /\
        s' IN ring_carrier(powser_ring k (:1))
        ==> ((!i. (if &0 <= i + &m then coeff (num_of_int(i + &m)) s
                   else ring_0 k) =
                  (if &0 <= i + &m' then coeff (num_of_int(i + &m')) s'
                   else ring_0 k)) <=>
             poly_mul k s (poly_pow k (poly_var k one) m') =
             poly_mul k s' (poly_pow k (poly_var k one) m))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
    X_GEN_TAC `d:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(1->num)->A`; `m':num`; `&d:int`]
      LRF_COEFF_SHIFT) THEN
    MP_TAC(ISPECL [`k:A ring`; `s':(1->num)->A`; `m:num`; `&d:int`]
      LRF_COEFF_SHIFT) THEN
    ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&d - &m' - &m:int`) THEN
    REWRITE_TAC[INT_ARITH `(d - m' - m) + m:int = d - m'`;
                INT_ARITH `(d - m' - m) + m':int = d - m`];
    DISCH_TAC THEN X_GEN_TAC `i:int` THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(1->num)->A`; `m':num`;
                   `i + &m + &m':int`] LRF_COEFF_SHIFT) THEN
    MP_TAC(ISPECL [`k:A ring`; `s':(1->num)->A`; `m:num`;
                   `i + &m + &m':int`] LRF_COEFF_SHIFT) THEN
    ASM_REWRITE_TAC[INT_ARITH `(i + m + m') - m':int = i + m`;
                    INT_ARITH `(i + m + m') - m:int = i + m'`] THEN
    SMT_TAC[]]);;

let LRF_DIV_EQ = prove
 (`!(k:A ring) s s' m m'.
        field k /\ s IN ring_carrier(powser_ring k (:1)) /\
        s' IN ring_carrier(powser_ring k (:1))
        ==> (ring_div (laurent_field k) (laurent_embed k s)
               (ring_pow (laurent_field k) (laurent_t k) m) =
             ring_div (laurent_field k) (laurent_embed k s')
               (ring_pow (laurent_field k) (laurent_t k) m') <=>
             poly_mul k s (poly_pow k (poly_var k one) m') =
             poly_mul k s' (poly_pow k (poly_var k one) m))`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN
  ASM_SIMP_TAC[LRF_T_POW; prove
   (`!f x y x' y':B.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        x' IN ring_carrier f /\ y' IN ring_carrier f /\
        ~(y = ring_0 f) /\ ~(y' = ring_0 f)
        ==> (ring_div f x y = ring_div f x' y' <=>
             ring_mul f x y' = ring_mul f x' y)`,
    REPEAT STRIP_TAC THEN FIELD_TAC)] THEN
  SUBGOAL_THEN
   `!x n. x IN ring_carrier(powser_ring (k:A ring) (:1))
          ==> ring_mul (laurent_field k) (laurent_embed k x)
                (ring_pow (laurent_field k) (laurent_t k) n) =
              laurent_embed k (poly_mul k x (poly_pow k (poly_var k one) n))`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [ASM_SIMP_TAC[LRF_POWSER_CLOSED]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`;
                       `laurent_field(k:A ring)`]
    RING_MONOMORPHISM_INJECTIVE_EQ) THEN
  ASM_SIMP_TAC[LRF_POWSER_CLOSED; ETA_AX]);;

let LAURENT_COEFF_REP = prove
 (`!(k:A ring) s m i.
        field k /\ s IN ring_carrier(powser_ring k (:1))
        ==> laurent_coeff k i
              (ring_div (laurent_field k) (laurent_embed k s)
                 (ring_pow (laurent_field k) (laurent_t k) m)) =
            if &0 <= i + &m then coeff (num_of_int(i + &m)) s else ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_coeff] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `c:A` THEN BETA_TAC THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`s':(1->num)->A`; `m':num`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(1->num)->A`; `s':(1->num)->A`;
                   `m:num`; `m':num`] LRF_DIV_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(1->num)->A`; `s':(1->num)->A`;
                   `m:num`; `m':num`] LRF_COEFF_EQ_REP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM o SPEC `i:int`);
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`s:(1->num)->A`; `m:num`] THEN
    ASM_REWRITE_TAC[]]);;

let LAURENT_COEFF_EMBED = prove
 (`!(k:A ring) s i.
        field k /\ s IN ring_carrier(powser_ring k (:1))
        ==> laurent_coeff k i (laurent_embed k s) =
            if &0 <= i then coeff (num_of_int i) s else ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(1->num)->A`; `0:num`; `i:int`]
    LAURENT_COEFF_REP) THEN
  ASM_SIMP_TAC[ring_pow; RING_DIV_1; LRF_EMBED; INT_ADD_RID]);;

let LAURENT_COEFF_IN_CARRIER = prove
 (`!(k:A ring) z i.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i z IN ring_carrier k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_REP] THEN COND_CASES_TAC THEN
  REWRITE_TAC[RING_0] THEN ASM_MESON_TAC[LRW_POWSER1_CARRIER]);;

let LAURENT_COEFF_EQ = prove
 (`!(k:A ring) z w.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        (!i. laurent_coeff k i z = laurent_coeff k i w)
        ==> z = w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s':(1->num)->A` (X_CHOOSE_THEN `m':num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->A` (X_CHOOSE_THEN `m:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  REMOVE_THEN "c" MP_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFF_REP; LRF_COEFF_EQ_REP; LRF_DIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Common denominators and the ring operations on representations.           *)
(* ------------------------------------------------------------------------- *)

let LRF_RING_POW_SHIFT = prove
 (`!r:B ring s x m p.
        s IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r s (ring_pow r x (m + p)) =
            ring_mul r (ring_mul r s (ring_pow r x p)) (ring_pow r x m)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
  MP_TAC(ISPECL [`r:B ring`; `x:B`; `m:num`] RING_POW) THEN
  MP_TAC(ISPECL [`r:B ring`; `x:B`; `p:num`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_pow r (x:B) m`,`a:B`) THEN
  SPEC_TAC(`ring_pow r (x:B) p`,`b:B`) THEN
  RING_TAC);;

let LRF_REP_SHIFT = prove
 (`!(k:A ring) s m p.
        field k /\ s IN ring_carrier(powser_ring k (:1))
        ==> ring_div (laurent_field k) (laurent_embed k s)
              (ring_pow (laurent_field k) (laurent_t k) m) =
            ring_div (laurent_field k)
              (laurent_embed k
                 (poly_mul k s (poly_pow k (poly_var k one) p)))
              (ring_pow (laurent_field k) (laurent_t k) (m + p))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LRF_DIV_EQ; LRF_POWSER_CLOSED] THEN
  REWRITE_TAC[POWSER_CLAUSES] THEN MATCH_MP_TAC LRF_RING_POW_SHIFT THEN
  ASM_REWRITE_TAC[POWSER_VAR_UNIV]);;

let LRF_REP_COMMON = prove
 (`!(k:A ring) z w n.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k)
        ==> ?s s' m. s IN ring_carrier(powser_ring k (:1)) /\
                     s' IN ring_carrier(powser_ring k (:1)) /\
                     n <= m /\
                     z = ring_div (laurent_field k) (laurent_embed k s)
                           (ring_pow (laurent_field k) (laurent_t k) m) /\
                     w = ring_div (laurent_field k) (laurent_embed k s')
                           (ring_pow (laurent_field k) (laurent_t k) m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:(1->num)->A` (X_CHOOSE_THEN `m2:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:(1->num)->A` (X_CHOOSE_THEN `m1:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`poly_mul k s1 (poly_pow k (poly_var k one) (m2 + n)):(1->num)->A`;
    `poly_mul k s2 (poly_pow k (poly_var k one) (m1 + n)):(1->num)->A`;
    `m1 + m2 + n:num`] THEN
  ASM_SIMP_TAC[LRF_POWSER_CLOSED; ARITH_RULE `n <= m1 + m2 + n:num`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LRF_REP_SHIFT THEN ASM_REWRITE_TAC[];
    SUBST1_TAC(ARITH_RULE `m1 + m2 + n:num = m2 + m1 + n`) THEN
    MATCH_MP_TAC LRF_REP_SHIFT THEN ASM_REWRITE_TAC[]]);;

let LRF_REP_ADD = prove
 (`!(k:A ring) s s' m.
        field k /\ s IN ring_carrier(powser_ring k (:1)) /\
        s' IN ring_carrier(powser_ring k (:1))
        ==> ring_add (laurent_field k)
              (ring_div (laurent_field k) (laurent_embed k s)
                 (ring_pow (laurent_field k) (laurent_t k) m))
              (ring_div (laurent_field k) (laurent_embed k s')
                 (ring_pow (laurent_field k) (laurent_t k) m)) =
            ring_div (laurent_field k) (laurent_embed k (poly_add k s s'))
              (ring_pow (laurent_field k) (laurent_t k) m)`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC LRF_DIV_ADD THEN ASM_SIMP_TAC[LRF_T_POW]);;

let LRF_REP_NEG = prove
 (`!(k:A ring) s m.
        field k /\ s IN ring_carrier(powser_ring k (:1))
        ==> ring_neg (laurent_field k)
              (ring_div (laurent_field k) (laurent_embed k s)
                 (ring_pow (laurent_field k) (laurent_t k) m)) =
            ring_div (laurent_field k) (laurent_embed k (poly_neg k s))
              (ring_pow (laurent_field k) (laurent_t k) m)`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC LRF_DIV_NEG THEN ASM_SIMP_TAC[LRF_T_POW]);;

let LRF_REP_MUL = prove
 (`!(k:A ring) s s' m m'.
        field k /\ s IN ring_carrier(powser_ring k (:1)) /\
        s' IN ring_carrier(powser_ring k (:1))
        ==> ring_mul (laurent_field k)
              (ring_div (laurent_field k) (laurent_embed k s)
                 (ring_pow (laurent_field k) (laurent_t k) m))
              (ring_div (laurent_field k) (laurent_embed k s')
                 (ring_pow (laurent_field k) (laurent_t k) m')) =
            ring_div (laurent_field k) (laurent_embed k (poly_mul k s s'))
              (ring_pow (laurent_field k) (laurent_t k) (m + m'))`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
  MATCH_MP_TAC LRF_DIV_MUL THEN ASM_SIMP_TAC[LRF_T_POW]);;

let LRF_REP_TMUL = prove
 (`!(k:A ring) s m p.
        field k /\ s IN ring_carrier(powser_ring k (:1))
        ==> ring_mul (laurent_field k)
              (ring_pow (laurent_field k) (laurent_t k) p)
              (ring_div (laurent_field k) (laurent_embed k s)
                 (ring_pow (laurent_field k) (laurent_t k) m)) =
            ring_div (laurent_field k)
              (laurent_embed k
                 (poly_mul k s (poly_pow k (poly_var k one) p)))
              (ring_pow (laurent_field k) (laurent_t k) m)`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN
  ASM_SIMP_TAC[LRF_POWSER_CLOSED] THEN
  TRANS_TAC EQ_TRANS
   `ring_div (laurent_field k)
      (ring_mul (laurent_field k)
         (ring_pow (laurent_field k) (laurent_t k) p)
         (laurent_embed k (s:(1->num)->A)))
      (ring_pow (laurent_field k) (laurent_t k) m)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LRF_MUL_DIV THEN ASM_SIMP_TAC[LRF_T_POW];
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[LRF_T_POW]]);;

let LRF_REP_TDIV = prove
 (`!(k:A ring) s m p.
        field k /\ s IN ring_carrier(powser_ring k (:1))
        ==> ring_div (laurent_field k)
              (ring_div (laurent_field k) (laurent_embed k s)
                 (ring_pow (laurent_field k) (laurent_t k) m))
              (ring_pow (laurent_field k) (laurent_t k) p) =
            ring_div (laurent_field k) (laurent_embed k s)
              (ring_pow (laurent_field k) (laurent_t k) (m + p))`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
  MATCH_MP_TAC LRF_DIV_DIV THEN ASM_SIMP_TAC[LRF_T_POW]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of sums, negatives and powers of t.                          *)
(* ------------------------------------------------------------------------- *)

let LRF_T_POW_EMBED = prove
 (`!(k:A ring) m.
        field k
        ==> ring_pow (laurent_field k) (laurent_t k) m =
            laurent_embed k (poly_pow k (poly_var k one) m)`,
  SIMP_TAC[LRF_EMBED]);;

let LAURENT_COEFF_ADD = prove
 (`!(k:A ring) z w i.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i (ring_add (laurent_field k) z w) =
            ring_add k (laurent_coeff k i z) (laurent_coeff k i w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                 `w:((1->num)->A)#((1->num)->A)->bool`; `0:num`]
    LRF_REP_COMMON) THEN
  ASM_REWRITE_TAC[LE_0; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `s':(1->num)->A`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))) THEN
  ASM_SIMP_TAC[LRF_REP_ADD; LAURENT_COEFF_REP; LRF_POWSER_CLOSED] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COEFF_POLY_ADD] THEN
  SIMP_TAC[RING_ADD_LZERO; RING_0]);;

let LAURENT_COEFF_NEG = prove
 (`!(k:A ring) z i.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i (ring_neg (laurent_field k) z) =
            ring_neg k (laurent_coeff k i z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[LRF_REP_NEG; LAURENT_COEFF_REP; LRF_POWSER_CLOSED] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COEFF_POLY_NEG; RING_NEG_0]);;

let LAURENT_COEFF_T_POW = prove
 (`!(k:A ring) m i.
        field k
        ==> laurent_coeff k i (ring_pow (laurent_field k) (laurent_t k) m) =
            (if i = &m then ring_1 k else ring_0 k) /\
            laurent_coeff k i
              (ring_inv (laurent_field k)
                 (ring_pow (laurent_field k) (laurent_t k) m)) =
            (if i = --(&m) then ring_1 k else ring_0 k)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[LRF_T_POW_EMBED; LAURENT_COEFF_EMBED; LRF_POWSER_CLOSED;
                 COEFF_POLY_VARPOW] THEN
    ASM_CASES_TAC `&0 <= (i:int)` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC o
        GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
      REWRITE_TAC[NUM_OF_INT_OF_NUM; INT_OF_NUM_EQ];
      SUBGOAL_THEN `~(i:int = &m)` (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `~(&0 <= (i:int))` THEN INT_ARITH_TAC];
    SUBGOAL_THEN
     `ring_inv (laurent_field k)
        (ring_pow (laurent_field k) (laurent_t k) m) =
      ring_div (laurent_field k) (laurent_embed k (poly_1 (k:A ring)))
        (ring_pow (laurent_field k) (laurent_t k) m)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LRF_EMBED; LRF_DIV_01; LRF_T_POW; LRF_BASICS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_REP; LRF_POWSER_CLOSED; COEFF_POLY_1] THEN
    ASM_CASES_TAC `&0 <= i + &m:int` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `num_of_int(i + &m) = 0 <=> i = --(&m)` SUBST1_TAC THENL
       [ONCE_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN INT_ARITH_TAC;
        REWRITE_TAC[]];
      SUBGOAL_THEN `~(i = --(&m):int)` (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `~(&0 <= i + &m:int)` THEN INT_ARITH_TAC]]);;

let LAURENT_COEFF_MUL_T_POW = prove
 (`!(k:A ring) z m i.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i
              (ring_mul (laurent_field k)
                 (ring_pow (laurent_field k) (laurent_t k) m) z) =
            laurent_coeff k (i - &m) z /\
            laurent_coeff k i
              (ring_div (laurent_field k) z
                 (ring_pow (laurent_field k) (laurent_t k) m)) =
            laurent_coeff k (i + &m) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `p:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[LRF_REP_TMUL; LRF_REP_TDIV; LAURENT_COEFF_REP;
               LRF_POWSER_CLOSED] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LRF_COEFF_SHIFT] THEN
    REWRITE_TAC[INT_ARITH `(i + p) - m:int = (i - m) + p`];
    REWRITE_TAC[GSYM INT_OF_NUM_ADD;
                INT_ARITH `i + p + m:int = (i + m) + p`]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of products.                                                 *)
(* ------------------------------------------------------------------------- *)

let LRF_COEFF_MUL_REP = prove
 (`!(k:A ring) s s' m i.
        s IN ring_carrier(powser_ring k (:1)) /\
        s' IN ring_carrier(powser_ring k (:1))
        ==> (if &0 <= i + &(m + m)
             then coeff (num_of_int(i + &(m + m))) (poly_mul k s s')
             else ring_0 k) =
            ring_sum k {j | --(&m) <= j /\ j <= i + &m}
              (\j. ring_mul k
                    (if &0 <= j + &m then coeff (num_of_int(j + &m)) s
                     else ring_0 k)
                    (if &0 <= (i - j) + &m
                     then coeff (num_of_int((i - j) + &m)) s'
                     else ring_0 k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  ASM_CASES_TAC `&0 <= i + &m + &m:int` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `N:num` o
      GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; COEFF_POLY_MUL] THEN
    SUBGOAL_THEN
     `{j:int | --(&m) <= j /\ j <= i + &m} = IMAGE (\a. &a - &m:int) (0..N)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `j:int` THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `num_of_int(j + &m)` THEN
        SUBGOAL_THEN `&(num_of_int(j + &m)) = j + &m` ASSUME_TAC THENL
         [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC;
        DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(a:num) <= N` THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
        ASM_INT_ARITH_TAC];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INT_ARITH `x - m:int = y - m <=> x = y`; INT_OF_NUM_EQ] THEN
      MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0; o_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(&a - &m) + &m:int = &a /\ (i - (&a - &m)) + &m:int = &(N - a)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN ASM_INT_ARITH_TAC;
      REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM]];
    SUBGOAL_THEN `{j:int | --(&m) <= j /\ j <= i + &m} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      UNDISCH_TAC `~(&0 <= i + &m + &m:int)` THEN INT_ARITH_TAC;
      REWRITE_TAC[RING_SUM_CLAUSES]]]);;

let LAURENT_COEFF_MUL = prove
 (`!(k:A ring) z w n i.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        (!j. j < --(&n) ==> laurent_coeff k j z = ring_0 k) /\
        (!j. j < --(&n) ==> laurent_coeff k j w = ring_0 k)
        ==> laurent_coeff k i (ring_mul (laurent_field k) z w) =
            ring_sum k {j | --(&n) <= j /\ j <= i + &n}
              (\j. ring_mul k (laurent_coeff k j z)
                              (laurent_coeff k (i - j) w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "z")
      (LABEL_TAC "w"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                 `w:((1->num)->A)#((1->num)->A)->bool`; `n:num`]
    LRF_REP_COMMON) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `s':(1->num)->A`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")))) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) {j | --(&m) <= j /\ j <= i + &m}
      (\j. ring_mul k (laurent_coeff k j z) (laurent_coeff k (i - j) w))` THEN
  CONJ_TAC THENL
   [REMOVE_THEN "rep" (CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[LRF_REP_MUL; LAURENT_COEFF_REP; LRF_POWSER_CLOSED] THEN
    MATCH_MP_TAC LRF_COEFF_MUL_REP THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "rep" (K ALL_TAC) THEN
    MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [UNDISCH_TAC `n:num <= m` THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
      INT_ARITH_TAC;
      X_GEN_TAC `j:int` THEN STRIP_TAC THEN
      SUBGOAL_THEN `j < --(&n) \/ i - j < --(&n):int` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~(--(&n) <= j /\ j <= i + &n:int)` THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER];
        ASM_SIMP_TAC[RING_MUL_RZERO; LAURENT_COEFF_IN_CARRIER]]]]);;

(* ------------------------------------------------------------------------- *)
(* The order of a Laurent series.                                            *)
(* ------------------------------------------------------------------------- *)

let LRF_COEFF_0 = prove
 (`!(k:A ring) i.
        field k ==> laurent_coeff k i (ring_0(laurent_field k)) = ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(laurent_field k) = laurent_embed k (poly_0(k:A ring))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[LRF_EMBED]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_EMBED; LRF_POWSER_CLOSED; COEFF_POLY_0;
               COND_ID]);;

let LRF_ORD_UNIQUE = prove
 (`!(k:A ring) z n.
        ~(laurent_coeff k n z = ring_0 k) /\
        (!i. i < n ==> laurent_coeff k i z = ring_0 k)
        ==> laurent_ord k z = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_ord] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `n':int` THEN BETA_TAC THEN
  EQ_TAC THENL
   [STRIP_TAC THEN REWRITE_TAC[GSYM INT_LE_ANTISYM; GSYM INT_NOT_LT] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let LRF_ORD_EXISTS = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k))
        ==> ?n. ~(laurent_coeff k n z = ring_0 k) /\
                !i. i < n ==> laurent_coeff k i z = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_CASES_TAC `(s:(1->num)->A) = poly_0 k` THENL
   [ASM_SIMP_TAC[LRF_EMBED; LRF_DIV_01; LRF_T_POW; LRF_BASICS]; DISCH_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_REP] THEN
  SUBGOAL_THEN `?d. ~(coeff d (s:(1->num)->A) = ring_0 k)` MP_TAC THENL
   [UNDISCH_TAC `~(s:(1->num)->A = poly_0 k)` THEN
    REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_0; NOT_FORALL_THM];
    GEN_REWRITE_TAC LAND_CONV [num_WOP]] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "min" o REWRITE_RULE[]))) THEN
  EXISTS_TAC `&d - &m:int` THEN
  ASM_REWRITE_TAC[INT_SUB_ADD; INT_POS; NUM_OF_INT_OF_NUM] THEN
  X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN USE_THEN "min" MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  UNDISCH_TAC `i < &d - &m:int` THEN INT_ARITH_TAC);;

let LAURENT_ORD = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k))
        ==> ~(laurent_coeff k (laurent_ord k z) z = ring_0 k) /\
            !i. i < laurent_ord k z ==> laurent_coeff k i z = ring_0 k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC o
    MATCH_MP LRF_ORD_EXISTS) THEN
  SUBGOAL_THEN
   `laurent_ord k (z:((1->num)->A)#((1->num)->A)->bool) = n`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LRF_ORD_UNIQUE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Orders of products and sums.                                              *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ORD_MUL = prove
 (`!(k:A ring) z w.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k)) /\ ~(w = ring_0(laurent_field k))
        ==> laurent_ord k (ring_mul (laurent_field k) z w) =
            laurent_ord k z + laurent_ord k w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = laurent_ord k (z:((1->num)->A)#((1->num)->A)->bool)` THEN
  ABBREV_TAC `b = laurent_ord k (w:((1->num)->A)#((1->num)->A)->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z")) THEN
  ABBREV_TAC `n = num_of_int(abs a + abs b)` THEN
  SUBGOAL_THEN `--(&n) <= (a:int) /\ --(&n) <= (b:int)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&n = abs a + abs b:int` MP_TAC THENL
     [EXPAND_TAC "n" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
      INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[RIGHT_FORALL_IMP_THM]
   (ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
            `w:((1->num)->A)#((1->num)->A)->bool`; `n:num`]
    LAURENT_COEFF_MUL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `j:int` THEN
    DISCH_TAC THENL
     [REMOVE_THEN "z" MATCH_MP_TAC; REMOVE_THEN "w" MATCH_MP_TAC] THEN
    ASM_INT_ARITH_TAC;
    DISCH_TAC] THEN
  MATCH_MP_TAC LRF_ORD_UNIQUE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sum k {j | --(&n) <= j /\ j <= (a + b) + &n}
        (\j. ring_mul k (laurent_coeff k j z)
                        (laurent_coeff k ((a + b) - j) w)) =
      ring_sum k {j | --(&n) <= j /\ j <= (a + b) + &n}
        (\j. if j = a
             then ring_mul k (laurent_coeff k a z) (laurent_coeff k b w)
             else ring_0 (k:A ring))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      BETA_TAC THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[INT_ARITH `(a + b) - a:int = b`]; ALL_TAC] THEN
      SUBGOAL_THEN `j < a \/ (a + b) - j < b:int` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~(j:int = a)` THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER];
        ASM_SIMP_TAC[RING_MUL_RZERO; LAURENT_COEFF_IN_CARRIER]];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    SUBGOAL_THEN `a <= (a + b) + &n:int` ASSUME_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER; FIELD_MUL_EQ_0];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `j:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `j < a \/ i - j < b:int` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `i < a + b:int` THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER];
      ASM_SIMP_TAC[RING_MUL_RZERO; LAURENT_COEFF_IN_CARRIER]]]);;

let LAURENT_ORD_ADD = prove
 (`!(k:A ring) z w.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        ~(ring_add (laurent_field k) z w = ring_0(laurent_field k))
        ==> min (laurent_ord k z) (laurent_ord k w) <=
            laurent_ord k (ring_add (laurent_field k) z w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_add (laurent_field k) z
                    (w:((1->num)->A)#((1->num)->A)->bool)`]
    LAURENT_ORD) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  ABBREV_TAC
   `c = laurent_ord k (ring_add (laurent_field k) z
                        (w:((1->num)->A)#((1->num)->A)->bool))` THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_ADD] THEN
  REWRITE_TAC[GSYM INT_NOT_LT; INT_LT_MIN; CONTRAPOS_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_coeff k c (z:((1->num)->A)#((1->num)->A)->bool) = ring_0 k /\
    laurent_coeff k c (w:((1->num)->A)#((1->num)->A)->bool) = ring_0 k`
  (fun th -> SIMP_TAC[th; RING_ADD_LZERO; RING_0]) THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `z = ring_0(laurent_field(k:A ring))` THEN
    ASM_SIMP_TAC[LRF_COEFF_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_ORD) THEN
    ASM_SIMP_TAC[];
    ASM_CASES_TAC `w = ring_0(laurent_field(k:A ring))` THEN
    ASM_SIMP_TAC[LRF_COEFF_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_ORD) THEN
    ASM_SIMP_TAC[]]);;
