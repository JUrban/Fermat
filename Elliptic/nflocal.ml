(* ========================================================================= *)
(* Local conditions in finite precision at every prime of a number field,    *)
(* including those over 2, and at the real places.                           *)
(*                                                                           *)
(* Hensel's lemma at every nonzero prime P (NF_HENSEL): a root of a          *)
(* P-integral polynomial f modulo P^(2m+1) with v(f') <= m lifts to roots    *)
(* modulo every power of P. Hence squares are decided at precision           *)
(* 2 v_P(2) + 1 (NF_PSQUARE_PRECISION, NF_PSQUARE_ONE), conics at an         *)
(* explicit precision (NF_CONIC_LOCSOLV_PRECISION), and approximate          *)
(* solutions of the 2-coverings of nfselmer.ml lift when z2, z3 are not too  *)
(* divisible (NF_FULL2_LOCSOLV_APPROX).                                      *)
(*                                                                           *)
(* At a real embedding the coordinate of the 2-descent belonging to the      *)
(* smallest root is positive (NF_EC_FULL2_DESCENT_REAL), which refines the   *)
(* Selmer group (nf_full2_selmer_real) and its rank bound                    *)
(* (NF_EC_FULL2_SELMER_REAL_RANK_BOUND). As a test, the refined Selmer group *)
(* of y^2 = x^3 - x over Q has 4 elements, with the conditions at 2 and at   *)
(* the real place (EC_X3_MINUS_X_SELMER_REAL), so the rank is 0.             *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfselmer.ml";;
needs "Elliptic/shlapentokh.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nflocal_iface = !the_interface;;
let ellport_nflocal_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A polynomial with coefficients c 0, ..., c n, and its formal derivative, *)
(* evaluated at x.                                                           *)

let nf_polyval = new_definition
 `nf_polyval (k:A ring) n (c:num->A) x =
        ring_sum k (0..n) (\i. ring_mul k (c i) (ring_pow k x i))`;;

let nf_polyder = new_definition
 `nf_polyder (k:A ring) n (c:num->A) x =
        ring_sum k (1..n)
          (\i. ring_mul k (ring_of_num k i)
                 (ring_mul k (c i) (ring_pow k x (i - 1))))`;;

(* The real embeddings of k (real_embeddings, ANT/infinite_places.ml): the   *)
(* complex embeddings with real values.                                      *)

let IN_REAL_EMBEDDINGS = prove
 (`!k (g:A->complex).
        g IN real_embeddings k <=>
        g IN complex_embeddings k /\ !x. x IN ring_carrier k ==> real(g x)`,
  REWRITE_TAC[real_embeddings; IN_ELIM_THM]);;

(* The sign conditions of the 2-descent at a real embedding g: the           *)
(* coordinate belonging to the smallest of the roots e1, e2, e3 is positive  *)
(* (for e3 the coordinate x - e3, whose class is that of d1 d2).             *)

let nf_full2_realcond = new_definition
 `nf_full2_realcond (k:A ring) (g:A->complex) (e1,e2,e3) (d1,d2) <=>
        (Re(g e1) < Re(g e2) /\ Re(g e1) < Re(g e3) ==> &0 < Re(g d1)) /\
        (Re(g e2) < Re(g e1) /\ Re(g e2) < Re(g e3) ==> &0 < Re(g d2)) /\
        (Re(g e3) < Re(g e1) /\ Re(g e3) < Re(g e2)
         ==> &0 < Re(g d1) * Re(g d2))`;;

(* The 2-Selmer group with the conditions at the real places.                *)

let nf_full2_selmer_real = new_definition
 `nf_full2_selmer_real (k:A ring) (e1,e2,e3) =
        {(c1,c2) | (c1,c2) IN nf_full2_selmer k (e1,e2,e3) /\
                   !g d1 d2. g IN real_embeddings k /\ d1 IN c1 /\ d2 IN c2
                             ==> nf_full2_realcond k g (e1,e2,e3) (d1,d2)}`;;

(* ------------------------------------------------------------------------- *)
(* Hensel's lemma at every prime.                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Polynomials given by coefficients: recursion on the degree.               *)
(* ------------------------------------------------------------------------- *)

let SHN_POLYVAL_0 = prove
 (`!k:A ring c x. c 0 IN ring_carrier k ==> nf_polyval k 0 c x = c 0`,
  SIMP_TAC[nf_polyval; RING_SUM_CLAUSES_NUMSEG; ring_pow; RING_MUL_RID;
           RING_MUL; RING_1]);;

let SHN_POLYVAL_SUC = prove
 (`!k:A ring n c x.
        c (SUC n) IN ring_carrier k /\ x IN ring_carrier k
        ==> nf_polyval k (SUC n) c x =
            ring_add k (nf_polyval k n c x)
                       (ring_mul k (c (SUC n)) (ring_pow k x (SUC n)))`,
  SIMP_TAC[nf_polyval; RING_SUM_CLAUSES_NUMSEG; LE_0; RING_MUL; RING_POW]);;

let SHN_POLYDER_0 = prove
 (`!k:A ring c x. nf_polyder k 0 c x = ring_0 k`,
  REWRITE_TAC[nf_polyder; RING_SUM_CLAUSES_NUMSEG; ARITH_EQ]);;

let SHN_POLYDER_SUC = prove
 (`!k:A ring n c x.
        c (SUC n) IN ring_carrier k /\ x IN ring_carrier k
        ==> nf_polyder k (SUC n) c x =
            ring_add k (nf_polyder k n c x)
              (ring_mul k (ring_of_num k (SUC n))
                 (ring_mul k (c (SUC n)) (ring_pow k x n)))`,
  SIMP_TAC[nf_polyder; RING_SUM_CLAUSES_NUMSEG; RING_MUL; RING_POW;
           RING_OF_NUM; SUC_SUB1; ARITH_RULE `1 <= SUC n`]);;

let SHN_POLY_CARRIER = prove
 (`!k:A ring n c x.
        nf_polyval k n c x IN ring_carrier k /\
        nf_polyder k n c x IN ring_carrier k`,
  REWRITE_TAC[nf_polyval; nf_polyder; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Ring identities.                                                          *)
(* ------------------------------------------------------------------------- *)

let SHN_POW_SUB_ID = prove
 (`!r:A ring x y a b.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r (ring_mul r x a) (ring_mul r y b) =
            ring_add r (ring_mul r x (ring_sub r a b))
                       (ring_mul r b (ring_sub r x y))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_TAYLOR_ONE_ID = prove
 (`!r:A ring x h.
        x IN ring_carrier r /\ h IN ring_carrier r
        ==> ring_sub r
              (ring_sub r (ring_pow r (ring_add r x h) (SUC 0))
                          (ring_pow r x (SUC 0)))
              (ring_mul r (ring_mul r (ring_of_num r (SUC 0))
                                      (ring_pow r x 0)) h) =
            ring_0 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_pow; ring_of_num] THEN RING_TAC);;

let SHN_TAYLOR_SUC_ID = prove
 (`!r:A ring x h i.
        x IN ring_carrier r /\ h IN ring_carrier r
        ==> ring_sub r
              (ring_sub r (ring_pow r (ring_add r x h) (SUC(SUC i)))
                          (ring_pow r x (SUC(SUC i))))
              (ring_mul r (ring_mul r (ring_of_num r (SUC(SUC i)))
                                      (ring_pow r x (SUC i))) h) =
            ring_add r
              (ring_mul r (ring_add r x h)
                (ring_sub r
                  (ring_sub r (ring_pow r (ring_add r x h) (SUC i))
                              (ring_pow r x (SUC i)))
                  (ring_mul r (ring_mul r (ring_of_num r (SUC i))
                                          (ring_pow r x i)) h)))
              (ring_mul r (ring_mul r (ring_of_num r (SUC i))
                                      (ring_pow r x i))
                          (ring_pow r h 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_pow; ring_of_num] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_add r x h:A`; `i:num`] RING_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `i:num`] RING_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `i:num`] RING_OF_NUM) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  SPEC_TAC(`ring_pow r (ring_add r x h) i:A`,`y:A`) THEN
  SPEC_TAC(`ring_pow r x i:A`,`w:A`) THEN
  SPEC_TAC(`ring_of_num r i:A`,`c:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC);;

let SHN_POLY_STEP_ID = prove
 (`!r:A ring a1 a0 b a y1 y0 i z h.
        a1 IN ring_carrier r /\ a0 IN ring_carrier r /\
        b IN ring_carrier r /\ a IN ring_carrier r /\
        y1 IN ring_carrier r /\ y0 IN ring_carrier r /\
        i IN ring_carrier r /\ z IN ring_carrier r /\ h IN ring_carrier r
        ==> ring_sub r
              (ring_sub r (ring_add r a1 (ring_mul r a y1))
                          (ring_add r a0 (ring_mul r a y0)))
              (ring_mul r (ring_add r b (ring_mul r i (ring_mul r a z))) h) =
            ring_add r (ring_sub r (ring_sub r a1 a0) (ring_mul r b h))
              (ring_mul r a
                (ring_sub r (ring_sub r y1 y0)
                            (ring_mul r (ring_mul r i z) h)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_DER_STEP_ID = prove
 (`!r:A ring b1 b0 i a z1 z0.
        b1 IN ring_carrier r /\ b0 IN ring_carrier r /\
        i IN ring_carrier r /\ a IN ring_carrier r /\
        z1 IN ring_carrier r /\ z0 IN ring_carrier r
        ==> ring_sub r (ring_add r b1 (ring_mul r i (ring_mul r a z1)))
                       (ring_add r b0 (ring_mul r i (ring_mul r a z0))) =
            ring_add r (ring_sub r b1 b0)
                       (ring_mul r (ring_mul r i a) (ring_sub r z1 z0))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_NEWTON_ID = prove
 (`!r:A ring f1 f0 d e.
        f1 IN ring_carrier r /\ f0 IN ring_carrier r /\
        d IN ring_carrier r /\ e IN ring_carrier r /\
        ring_mul r d e = ring_1 r
        ==> ring_sub r (ring_sub r f1 f0)
                       (ring_mul r d (ring_mul r (ring_neg r f0) e)) = f1`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_SHIFT_ID = prove
 (`!r:A ring x h x0.
        x IN ring_carrier r /\ h IN ring_carrier r /\ x0 IN ring_carrier r
        ==> ring_sub r (ring_add r x h) x0 =
            ring_add r (ring_sub r x x0) h`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_BACK_ID = prove
 (`!r:A ring d e.
        d IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_sub r d (ring_sub r d e) = e`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_ZERO_ID = prove
 (`!r:A ring a h.
        a IN ring_carrier r /\ h IN ring_carrier r
        ==> ring_sub r (ring_sub r a a) (ring_mul r (ring_0 r) h) =
            ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Levels of differences of powers and of Taylor remainders.                 *)
(* ------------------------------------------------------------------------- *)

let SHN_PMULT_LMUL = prove
 (`!k:A ring P j a y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P a /\ nf_pmult k P j y
        ==> nf_pmult k P j (ring_mul k a y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `j:num`; `a:A`; `y:A`]
    NF_PMULT_MUL) THEN
  ASM_REWRITE_TAC[NF_PMULT_0; ADD_CLAUSES]);;

let SHN_PMULT_PINT = prove
 (`!k:A ring P j x. nf_pmult k P j x ==> nf_pint k P x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NF_PMULT_0] THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[LE_0]);;

let SHN_POW_SUB = prove
 (`!k:A ring P j x y i.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P x /\ nf_pint k P y /\
        nf_pmult k P j (ring_sub k x y)
        ==> nf_pmult k P j (ring_sub k (ring_pow k x i) (ring_pow k y i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_SUB_REFL; RING_1; NF_PMULT_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow] THEN
  ASM_SIMP_TAC[SHN_POW_SUB_ID; RING_POW] THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC SHN_PMULT_LMUL THEN ASM_SIMP_TAC[]);;

let SHN_POW_TAYLOR = prove
 (`!k:A ring P j x h i.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P x /\ nf_pmult k P j h
        ==> nf_pmult k P (2 * j)
              (ring_sub k
                (ring_sub k (ring_pow k (ring_add k x h) (SUC i))
                            (ring_pow k x (SUC i)))
                (ring_mul k (ring_mul k (ring_of_num k (SUC i))
                                        (ring_pow k x i)) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SHN_PMULT_PINT) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (h:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[SHN_TAYLOR_ONE_ID; NF_PMULT_ZERO]; ALL_TAC] THEN
  ASM_SIMP_TAC[SHN_TAYLOR_SUC_ID] THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC SHN_PMULT_LMUL THEN ASM_SIMP_TAC[NF_PMULT_POW]);;

let SHN_POLY_TAYLOR = prove
 (`!k:A ring P n c x h j.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!i. i <= n ==> nf_pint k P (c i)) /\
        nf_pint k P x /\ nf_pmult k P j h
        ==> nf_pmult k P (2 * j)
              (ring_sub k
                (ring_sub k (nf_polyval k n c (ring_add k x h))
                            (nf_polyval k n c x))
                (ring_mul k (nf_polyder k n c x) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SHN_PMULT_PINT) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (h:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `!i. i <= (n:num) ==> nf_pint k P ((c:num->A) i)` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `nf_pint k P ((c:num->A) 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
    ASM_SIMP_TAC[SHN_POLYVAL_0; SHN_POLYDER_0; SHN_ZERO_ID; NF_PMULT_ZERO];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "c") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "c" MATCH_MP_TAC THEN
    UNDISCH_TAC `(i:num) <= n` THEN ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `nf_pint k P ((c:num->A) (SUC n))` ASSUME_TAC THENL
   [USE_THEN "c" MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  ASM_SIMP_TAC[SHN_POLYVAL_SUC; SHN_POLYDER_SUC; RING_ADD] THEN
  ASM_SIMP_TAC[SHN_POLY_STEP_ID; SHN_POLY_CARRIER; RING_ADD; RING_POW;
               RING_OF_NUM] THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SHN_PMULT_LMUL THEN ASM_SIMP_TAC[SHN_POW_TAYLOR]);;

let SHN_POLYDER_SUB = prove
 (`!k:A ring P n c x y j.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!i. i <= n ==> nf_pint k P (c i)) /\
        nf_pint k P x /\ nf_pint k P y /\ nf_pmult k P j (ring_sub k x y)
        ==> nf_pmult k P j
              (ring_sub k (nf_polyder k n c x) (nf_polyder k n c y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `!i. i <= (n:num) ==> nf_pint k P ((c:num->A) i)` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[SHN_POLYDER_0] THEN
    SIMP_TAC[RING_SUB_REFL; RING_0; NF_PMULT_ZERO];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "c") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "c" MATCH_MP_TAC THEN
    UNDISCH_TAC `(i:num) <= n` THEN ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `nf_pint k P ((c:num->A) (SUC n))` ASSUME_TAC THENL
   [USE_THEN "c" MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  ASM_SIMP_TAC[SHN_POLYDER_SUC] THEN
  ASM_SIMP_TAC[SHN_DER_STEP_ID; SHN_POLY_CARRIER; RING_POW;
               RING_OF_NUM] THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SHN_PMULT_LMUL THEN ASM_SIMP_TAC[SHN_POW_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Newton's iteration and Hensel's lemma.                                    *)
(* ------------------------------------------------------------------------- *)

let SHN_PMULT_DIV = prove
 (`!k:A ring P a b y d.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        d IN ring_carrier k /\ ~nf_pmult k P (b + 1) d /\
        nf_pmult k P (a + b) y
        ==> nf_pmult k P a (ring_mul k y (ring_inv k d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NF_PMULT_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pmult]; ALL_TAC] THEN
  ASM_CASES_TAC `y:A = ring_0 k` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; NF_PMULT_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_inv k d:A) IN ring_carrier k /\
                ~(ring_inv k d = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `nf_pmult k P (a + b) (y:A)` THEN
  UNDISCH_TAC `~nf_pmult k P (b + 1) (d:A)` THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; NUMBER_FIELD_VALUATION_MUL;
               NUMBER_FIELD_VALUATION_INV; GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

let SHN_NEWTON_STEP = prove
 (`!k:A ring P n c x0 m x j.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!i. i <= n ==> nf_pint k P (c i)) /\ nf_pint k P x0 /\
        ~nf_pmult k P (m + 1) (nf_polyder k n c x0) /\
        nf_pint k P x /\ nf_pmult k P (m + 1) (ring_sub k x x0) /\
        nf_pmult k P (j + 2 * m + 1) (nf_polyval k n c x)
        ==> ?x'. nf_pint k P x' /\
                 nf_pmult k P (m + 1) (ring_sub k x' x0) /\
                 nf_pmult k P (SUC j + 2 * m + 1) (nf_polyval k n c x')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~nf_pmult k P (m + 1) (nf_polyder k n c (x:A))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~nf_pmult k P (m + 1) (nf_polyder k n c (x0:A))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `nf_polyder k n c (x:A)`;
                   `nf_polyder k n c (x0:A)`] SHN_BACK_ID) THEN
    REWRITE_TAC[SHN_POLY_CARRIER] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SHN_POLYDER_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nf_polyder k n c (x:A) = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NF_PMULT_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P (m + 1 + j)
      (ring_mul k (ring_neg k (nf_polyval k n c (x:A)))
                  (ring_inv k (nf_polyder k n c x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SHN_PMULT_DIV THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[SHN_POLY_CARRIER] THEN
    MATCH_MP_TAC NF_PMULT_NEG THEN MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `j + 2 * m + 1` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SHN_PMULT_PINT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `ring_add k x (ring_mul k (ring_neg k (nf_polyval k n c (x:A)))
                             (ring_inv k (nf_polyder k n c x)))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[SHN_SHIFT_ID] THEN
    MATCH_MP_TAC NF_PMULT_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `m + 1 + j` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MP_TAC(ISPECL
     [`k:A ring`;
      `nf_polyval k n c
         (ring_add k x (ring_mul k (ring_neg k (nf_polyval k n c (x:A)))
                                   (ring_inv k (nf_polyder k n c x))))`;
      `nf_polyval k n c (x:A)`; `nf_polyder k n c (x:A)`;
      `ring_inv k (nf_polyder k n c (x:A))`] SHN_NEWTON_ID) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SHN_POLY_CARRIER; RING_INV; FIELD_MUL_RINV];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2 * (m + 1 + j)` THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SHN_POLY_TAYLOR THEN ASM_REWRITE_TAC[]]);;

let NF_HENSEL = prove
 (`!k:A ring P n c x0 m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!i. i <= n ==> nf_pint k P (c i)) /\ nf_pint k P x0 /\
        ~nf_pmult k P (m + 1) (nf_polyder k n c x0) /\
        nf_pmult k P (2 * m + 1) (nf_polyval k n c x0)
        ==> !N. ?x. nf_pint k P x /\ nf_pmult k P (m + 1) (ring_sub k x x0) /\
                    nf_pmult k P N (nf_polyval k n c x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. ?x:A. nf_pint k P x /\ nf_pmult k P (m + 1) (ring_sub k x x0) /\
              nf_pmult k P (j + 2 * m + 1) (nf_polyval k n c x)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `x0:A` THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      SUBGOAL_THEN `(x0:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_MESON_TAC[nf_pint]; ASM_SIMP_TAC[RING_SUB_REFL; NF_PMULT_ZERO]];
      FIRST_X_ASSUM(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC SHN_NEWTON_STEP THEN EXISTS_TAC `x:A` THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `N:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC o SPEC `N:num`) THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `N + 2 * m + 1` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Squares at every prime.                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The valuation of 2, and the polynomial X^2 - u.                          *)
(* ------------------------------------------------------------------------- *)

let SSQ_TWO_VAL = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ~(ring_of_num k 2 = ring_0 k) /\
            &(num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                         (ring_of_num k 2))) =
            dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_TWO_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `2:num` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[nf_pint]);;

let SSQ_POLYVAL = prove
 (`!k:A ring u x.
        u IN ring_carrier k /\ x IN ring_carrier k
        ==> nf_polyval k 2
              (\i. if i = 0 then ring_neg k u
                   else if i = 2 then ring_1 k else ring_0 k) x =
            ring_sub k (ring_pow k x 2) u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_polyval] THEN
  CONV_TAC(ONCE_DEPTH_CONV NFEH_NUMSEG_SUC_CONV) THEN
  REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_NEG; RING_0; RING_1] THEN
  RING_TAC);;

let SSQ_POLYDER = prove
 (`!k:A ring u x.
        u IN ring_carrier k /\ x IN ring_carrier k
        ==> nf_polyder k 2
              (\i. if i = 0 then ring_neg k u
                   else if i = 2 then ring_1 k else ring_0 k) x =
            ring_mul k (ring_of_num k 2) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_polyder] THEN
  CONV_TAC(ONCE_DEPTH_CONV NFEH_NUMSEG_SUC_CONV) THEN
  REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_NEG; RING_0; RING_1;
               RING_OF_NUM] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Elements = 1 mod P^(2 v_P(2) + 1) are squares at P.                       *)
(* ------------------------------------------------------------------------- *)

let NF_PSQUARE_ONE = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ u IN ring_carrier k /\
        nf_pmult k P
          (2 * num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                          (ring_of_num k 2)) + 1)
          (ring_sub k u (ring_1 k))
        ==> nf_psquare k P u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] SSQ_TWO_VAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `e = num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                   (ring_of_num k 2:A))` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pint k P (u:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_sub k u (ring_1 k):A`]
      NF_PMULT_ONE_ADD) THEN
    ASM_SIMP_TAC[SHS_ONE_ADD_ID] THEN ANTS_TAC THENL
     [MATCH_MP_TAC NF_PMULT_MONO THEN
      EXISTS_TAC `2 * e + 1` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~nf_pmult k P (e + 1) (ring_of_num k 2:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[nf_pmult; RING_OF_NUM; GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= 2
        ==> nf_pint k P (if i = 0 then ring_neg k u
                         else if i = 2 then ring_1 k else ring_0 k:A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `2`;
    `\i. if i = 0 then ring_neg k u
         else if i = 2 then ring_1 k else ring_0 k:A`;
    `ring_1 k:A`; `e:num`] NF_HENSEL) THEN
  ASM_SIMP_TAC[SSQ_POLYVAL; SSQ_POLYDER; RING_1; SHS_BASE_ID;
               NF_PMULT_NEG; RING_MUL_RID; RING_OF_NUM] THEN
  DISCH_TAC THEN REWRITE_TAC[nf_psquare] THEN X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) o
    SPEC `N:num`) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SSQ_POLYVAL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
  ASM_SIMP_TAC[RING_NEG_SUB; RING_POW] THEN
  DISCH_TAC THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Squares at P are decided at precision 2 v_P(2) + 1.                       *)
(* ------------------------------------------------------------------------- *)

let SSQ_PMULT_DIV_SQ = prove
 (`!k:A ring P w z M N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        w IN ring_carrier k /\ z IN ring_carrier k /\ ~(z = ring_0 k) /\
        nf_pmult k P N w /\
        &M + dedekind_valuation (ring_of_integers k,k) I P
          (ring_pow k z 2) <= &N
        ==> nf_pmult k P M (ring_mul k w (ring_pow k (ring_inv k z) 2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `w:A = ring_0 k` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_INV; NF_PMULT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&N <= dedekind_valuation (ring_of_integers k,k) I P (w:A)`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pmult]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_inv k z:A) IN ring_carrier k /\
                ~(ring_inv k z = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC
   `&M + dedekind_valuation (ring_of_integers k,k) I P (ring_pow k (z:A) 2)
    <= &N` THEN
  ASM_SIMP_TAC[nf_pmult; RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW;
               NUMBER_FIELD_VALUATION_INV] THEN
  ASM_INT_ARITH_TAC);;

let NF_PSQUARE_PRECISION = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ u IN ring_carrier k /\ ~(u = ring_0 k)
        ==> (nf_psquare k P u <=>
             ?z. z IN ring_carrier k /\ ~(z = ring_0 k) /\
                 nf_pmult k P
                   (2 * num_of_int
                          (dedekind_valuation (ring_of_integers k,k) I P
                           (ring_of_num k 2)) + 1)
                   (ring_sub k (ring_div k u (ring_pow k z 2)) (ring_1 k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ABBREV_TAC
   `e = num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                   (ring_of_num k 2:A))` THEN
  EQ_TAC THENL
   [REWRITE_TAC[nf_psquare] THEN
    DISCH_THEN(MP_TAC o SPEC
     `num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P (u:A))) +
      2 * e + 1`) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `z:A`;
       `num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P (u:A))) +
        2 * e + 1`]
      SHS_APPROX_VAL) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    ANTS_TAC THENL [INT_ARITH_TAC; STRIP_TAC] THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_INV_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `z:A`; `ring_inv k z:A`]
      SHS_INV_SQ_ID) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SSQ_PMULT_DIV_SQ THEN
    EXISTS_TAC
     `num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P (u:A))) +
      2 * e + 1` THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; GSYM INT_OF_NUM_ADD;
                 INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nf_psquare k P (ring_div k u (ring_pow k z 2):A)`
    MP_TAC THENL
     [MATCH_MP_TAC NF_PSQUARE_ONE THEN ASM_SIMP_TAC[RING_DIV; RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ring_div k u (ring_pow k z 2):A`; `z:A`]
      NF_PSQUARE_SQUARES) THEN
    ASM_SIMP_TAC[RING_DIV; RING_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_INV_POW] THEN
    MATCH_MP_TAC SHS_SQ_INV_ID THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]]);;

(* ------------------------------------------------------------------------- *)
(* Conics and 2-coverings at every prime.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Hensel's lemma for a quadratic a X^2 + b.                                 *)
(* ------------------------------------------------------------------------- *)

let SCP_RING_SUM_02 = prove
 (`!r (f:num->A).
        f 0 IN ring_carrier r /\ f 1 IN ring_carrier r /\
        f 2 IN ring_carrier r
        ==> ring_sum r (0..2) f = ring_add r (ring_add r (f 0) (f 1)) (f 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TWO; ONE; RING_SUM_CLAUSES_NUMSEG] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LE_0]);;

let SCP_POLY_QUAD = prove
 (`!k:A ring c a b x.
        a IN ring_carrier k /\ b IN ring_carrier k /\ x IN ring_carrier k /\
        c 0 = b /\ c 1 = ring_0 k /\ c 2 = a
        ==> nf_polyval k 2 c x =
            ring_add k (ring_mul k a (ring_pow k x 2)) b /\
            nf_polyder k 2 c x =
            ring_mul k (ring_of_num k 2) (ring_mul k a x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_polyval; nf_polyder] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `\i. ring_mul k (c i) (ring_pow k (x:A) i)`]
      SCP_RING_SUM_02);
    MP_TAC(ISPECL [`k:A ring`;
      `\i. ring_mul k (ring_of_num k i)
             (ring_mul k (c i) (ring_pow k (x:A) (i - 1)))`]
      RING_SUM_1_2)] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  (ANTS_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
                   DISCH_THEN SUBST1_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let SCP_HENSEL_QUAD = prove
 (`!k:A ring P a b x0 m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ ~(a = ring_0 k) /\ nf_pint k P b /\
        nf_pint k P x0 /\ ~(x0 = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k 2) +
        dedekind_valuation (ring_of_integers k,k) I P a +
        dedekind_valuation (ring_of_integers k,k) I P x0 <= &m /\
        nf_pmult k P (2 * m + 1)
          (ring_add k (ring_mul k a (ring_pow k x0 2)) b)
        ==> !N. ?x. nf_pint k P x /\
                    (nf_pmult k P 1 x <=> nf_pmult k P 1 x0) /\
                    nf_pmult k P N
                      (ring_add k (ring_mul k a (ring_pow k x 2)) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
                (x0:A) IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `2:num`;
    `\i. if i = 0 then b else if i = 1 then ring_0 k else a:A`;
    `x0:A`; `m:num`] NF_HENSEL) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `\i. if i = 0 then b else if i = 1 then ring_0 k else a:A`;
    `a:A`; `b:A`] SCP_POLY_QUAD) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(LABEL_TAC "poly") THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[NFV_PINT_CLOSED];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_TWO_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul k a x0 IN ring_carrier k /\
                  ~(ring_mul k a x0:A = ring_0 k)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_MUL; RING_OF_NUM;
                 INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 NUMBER_FIELD_VALUATION_MUL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "h") THEN X_GEN_TAC `N:num` THEN
  REMOVE_THEN "h" (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC o SPEC `N:num`) THEN
  EXISTS_TAC `x:A` THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  REMOVE_THEN "poly" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NTB_PMULT_CONG THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `(m:num) + 1` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* The same for a function q of one coordinate equal to a t^2 + b.           *)

let SCP_HENSEL_FORM = prove
 (`!k:A ring P q a b x0 m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!t. t IN ring_carrier k
             ==> q t = ring_add k (ring_mul k a (ring_pow k t 2)) b) /\
        nf_pint k P a /\ ~(a = ring_0 k) /\ nf_pint k P b /\
        nf_pint k P x0 /\ ~(x0 = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k 2) +
        dedekind_valuation (ring_of_integers k,k) I P a +
        dedekind_valuation (ring_of_integers k,k) I P x0 <= &m /\
        nf_pmult k P (2 * m + 1) (q x0)
        ==> !N. ?x. nf_pint k P x /\
                    (nf_pmult k P 1 x <=> nf_pmult k P 1 x0) /\
                    nf_pmult k P N (q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pint]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `x0:A`; `m:num`]
    SCP_HENSEL_QUAD) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "h") THEN X_GEN_TAC `N:num` THEN
  REMOVE_THEN "h" (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC o SPEC `N:num`) THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[nf_pint]; ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Valuations of P-integral elements as nums, and elements not in P^(n+1).   *)
(* ------------------------------------------------------------------------- *)

let SCP_VAL_NUM = prove
 (`!k:A ring P x.
        nf_pint k P x /\ ~(x = ring_0 k)
        ==> &0 <= dedekind_valuation (ring_of_integers k,k) I P x /\
            &(num_of_int(dedekind_valuation (ring_of_integers k,k) I P x)) =
            dedekind_valuation (ring_of_integers k,k) I P x`,
  REWRITE_TAC[nf_pint] THEN MESON_TAC[INT_OF_NUM_OF_INT]);;

let SCP_NOT_PMULT_VAL = prove
 (`!k:A ring P n x.
        x IN ring_carrier k /\ ~nf_pmult k P (n + 1) x
        ==> ~(x = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P x <= &n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `x:A = ring_0 k` THEN
  ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `(n:num) + 1`; `x:A`]
    NF_PMULT_VALUATION) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Conics and 2-coverings: finite precision suffices.                        *)
(* ------------------------------------------------------------------------- *)

let NF_CONIC_LOCSOLV_PRECISION = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ ~(a = ring_0 k) /\
        nf_pint k P b /\ ~(b = ring_0 k) /\
        nf_pint k P c /\ ~(c = ring_0 k)
        ==> (nf_conic_locsolv k P (a,b,c) <=>
             ?x y z. nf_pint k P x /\ nf_pint k P y /\ nf_pint k P z /\
                     ~(nf_pmult k P 1 x /\ nf_pmult k P 1 y /\
                       nf_pmult k P 1 z) /\
                     nf_pmult k P
                       (2 * num_of_int
                              (dedekind_valuation (ring_of_integers k,k) I P
                               (ring_of_num k 2)) +
                        2 * num_of_int(dedekind_valuation
                                       (ring_of_integers k,k) I P a) +
                        2 * num_of_int(dedekind_valuation
                                       (ring_of_integers k,k) I P b) +
                        2 * num_of_int(dedekind_valuation
                                       (ring_of_integers k,k) I P c) + 1)
                       (ring_sub k
                         (ring_add k (ring_mul k a (ring_pow k x 2))
                                     (ring_mul k b (ring_pow k y 2)))
                         (ring_mul k c (ring_pow k z 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[nf_conic_locsolv] THEN SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE
   `2 * (e:num) + 2 * ea + 2 * eb + 2 * ec + 1 =
    2 * (e + ea + eb + ec) + 1`] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_TWO_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `nf_pint k P (ring_of_num k 2:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NFV_PINT_CLOSED]; ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; t] SCP_VAL_NUM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`ring_of_num k 2:A`; `a:A`; `b:A`; `c:A`] THEN
  ABBREV_TAC
   `M = num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                   (ring_of_num k 2:A)) +
        num_of_int(dedekind_valuation (ring_of_integers k,k) I P (a:A)) +
        num_of_int(dedekind_valuation (ring_of_integers k,k) I P (b:A)) +
        num_of_int(dedekind_valuation (ring_of_integers k,k) I P (c:A))` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
                (c:A) IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k 2:A) +
    dedekind_valuation (ring_of_integers k,k) I P (a:A) + &0 <= &M /\
    dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k 2:A) +
    dedekind_valuation (ring_of_integers k,k) I P (b:A) + &0 <= &M /\
    dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k 2:A) +
    dedekind_valuation (ring_of_integers k,k) I P (ring_neg k c:A) + &0 <= &M`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_NEG] THEN
    SUBGOAL_THEN
     `&M:int = dedekind_valuation (ring_of_integers k,k) I P
      (ring_of_num k 2:A) +
               dedekind_valuation (ring_of_integers k,k) I P (a:A) +
               dedekind_valuation (ring_of_integers k,k) I P (b:A) +
               dedekind_valuation (ring_of_integers k,k) I P (c:A)`
    SUBST1_TAC THENL
     [EXPAND_TAC "M" THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      ASM_REWRITE_TAC[];
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[nf_conic_locsolv; DE_MORGAN_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k /\
                (z:A) IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_PINT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `\t:A. ring_sub k (ring_add k (ring_mul k a (ring_pow k t 2))
                                   (ring_mul k b (ring_pow k y 2)))
                        (ring_mul k c (ring_pow k z 2))`;
      `a:A`;
      `ring_sub k (ring_mul k b (ring_pow k y 2))
                  (ring_mul k c (ring_pow k z 2)):A`;
      `x:A`; `M:num`] SCP_HENSEL_FORM);
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`] NF_PINT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `\t:A. ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                   (ring_mul k b (ring_pow k t 2)))
                        (ring_mul k c (ring_pow k z 2))`;
      `b:A`;
      `ring_sub k (ring_mul k a (ring_pow k x 2))
                  (ring_mul k c (ring_pow k z 2)):A`;
      `y:A`; `M:num`] SCP_HENSEL_FORM);
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `z:A`] NF_PINT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `\t:A. ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                   (ring_mul k b (ring_pow k y 2)))
                        (ring_mul k c (ring_pow k t 2))`;
      `ring_neg k c:A`;
      `ring_add k (ring_mul k a (ring_pow k x 2))
                  (ring_mul k b (ring_pow k y 2)):A`;
      `z:A`; `M:num`] SCP_HENSEL_FORM)] THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [ASM_SIMP_TAC[RING_NEG_EQ_0] THEN REPEAT CONJ_TAC THEN
     TRY NFR_PINT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
     RING_TAC;
     ALL_TAC]) THEN
  DISCH_THEN(fun th -> X_GEN_TAC `N:num` THEN MP_TAC(SPEC `N:num` th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THENL
   [MAP_EVERY EXISTS_TAC [`w:A`; `y:A`; `z:A`];
    MAP_EVERY EXISTS_TAC [`x:A`; `w:A`; `z:A`];
    MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `w:A`]] THEN
  ASM_REWRITE_TAC[]);;

let NF_FULL2_LOCSOLV_APPROX = prove
 (`!k:A ring P e1 e2 e3 d1 d2 z1 z2 z3 w s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        nf_pint k P (ring_sub k e2 e1) /\ nf_pint k P (ring_sub k e3 e1) /\
        nf_pint k P d1 /\ ~(d1 = ring_0 k) /\
        nf_pint k P d2 /\ ~(d2 = ring_0 k) /\
        nf_pint k P z1 /\ nf_pint k P z2 /\ nf_pint k P z3 /\ nf_pint k P w /\
        ~(nf_pmult k P 1 z1 /\ nf_pmult k P 1 z2 /\ nf_pmult k P 1 z3 /\
          nf_pmult k P 1 w) /\
        ~nf_pmult k P (s + 1) z2 /\ ~nf_pmult k P (s + 1) z3 /\
        nf_pmult k P
          (2 * (num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                           (ring_of_num k 2)) +
                num_of_int(dedekind_valuation (ring_of_integers k,k) I P d1) +
                num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                           d2) + s) + 1)
          (ring_sub k
            (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                        (ring_mul k d2 (ring_pow k z2 2)))
            (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2))) /\
        nf_pmult k P
          (2 * (num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                           (ring_of_num k 2)) +
                num_of_int(dedekind_valuation (ring_of_integers k,k) I P d1) +
                num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                           d2) + s) + 1)
          (ring_sub k
            (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                        (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
            (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)))
        ==> nf_full2_locsolv k P (e1,e2,e3) (d1,d2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_TWO_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `nf_pint k P (ring_of_num k 2:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NFV_PINT_CLOSED]; ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; t] SCP_VAL_NUM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`ring_of_num k 2:A`; `d1:A`; `d2:A`] THEN
  ABBREV_TAC
   `M = num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                   (ring_of_num k 2:A)) +
        num_of_int(dedekind_valuation (ring_of_integers k,k) I P (d1:A)) +
        num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                   (d2:A)) + s` THEN
  SUBGOAL_THEN
   `(d1:A) IN ring_carrier k /\ (d2:A) IN ring_carrier k /\
    (z1:A) IN ring_carrier k /\ (z2:A) IN ring_carrier k /\
    (z3:A) IN ring_carrier k /\ (w:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k d1 d2 IN ring_carrier k /\
                ~(ring_mul k d1 d2:A = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(z2:A = ring_0 k) /\
    dedekind_valuation (ring_of_integers k,k) I P z2 <= &s /\
    ~(z3:A = ring_0 k) /\
    dedekind_valuation (ring_of_integers k,k) I P z3 <= &s`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `s:num`; t]
        SCP_NOT_PMULT_VAL)) [`z2:A`; `z3:A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k 2:A) +
    dedekind_valuation (ring_of_integers k,k) I P (ring_neg k d2:A) +
    dedekind_valuation (ring_of_integers k,k) I P (z2:A) <= &M /\
    dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k 2:A) +
    dedekind_valuation (ring_of_integers k,k) I P
      (ring_neg k (ring_mul k d1 d2):A) +
    dedekind_valuation (ring_of_integers k,k) I P (z3:A) <= &M`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_NEG; NUMBER_FIELD_VALUATION_MUL] THEN
    SUBGOAL_THEN
     `&M:int = dedekind_valuation (ring_of_integers k,k) I P
      (ring_of_num k 2:A) +
               dedekind_valuation (ring_of_integers k,k) I P (d1:A) +
               dedekind_valuation (ring_of_integers k,k) I P (d2:A) + &s`
    SUBST1_TAC THENL
     [EXPAND_TAC "M" THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      ASM_REWRITE_TAC[];
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
    `\t:A. ring_sub k
             (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                         (ring_mul k d2 (ring_pow k t 2)))
             (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2))`;
    `ring_neg k d2:A`;
    `ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2)):A`;
    `z2:A`; `M:num`] SCP_HENSEL_FORM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
    `\t:A. ring_sub k
             (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                         (ring_mul k (ring_mul k d1 d2) (ring_pow k t 2)))
             (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2))`;
    `ring_neg k (ring_mul k d1 d2):A`;
    `ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)):A`;
    `z3:A`; `M:num`] SCP_HENSEL_FORM) THEN
  REWRITE_TAC[] THEN
  REPEAT(ANTS_TAC THENL
    [ASM_SIMP_TAC[RING_NEG_EQ_0] THEN REPEAT CONJ_TAC THEN
     TRY NFR_PINT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
     RING_TAC;
     DISCH_TAC]) THEN
  REWRITE_TAC[nf_full2_locsolv] THEN X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC o SPEC `N:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y3:A` STRIP_ASSUME_TAC o SPEC `N:num`) THEN
  MAP_EVERY EXISTS_TAC [`z1:A`; `y2:A`; `y3:A`; `w:A`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The real places: sign conditions of the 2-descent.                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Real embeddings: real parts of sums, products and differences.            *)
(* ------------------------------------------------------------------------- *)

let SRL_RE_MUL_REAL = prove
 (`!w z. real w /\ real z ==> Re(w * z) = Re w * Re z`,
  SIMP_TAC[real; complex_mul; RE] THEN REAL_ARITH_TAC);;

let SRL_RE_1 = prove
 (`!k:A ring g. g IN real_embeddings k ==> Re(g(ring_1 k)) = &1`,
  REWRITE_TAC[IN_REAL_EMBEDDINGS] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NFHT_EMBEDDING) THEN
  SIMP_TAC[RE_CX]);;

let SRL_RE_SUB = prove
 (`!k:A ring g x y.
        g IN real_embeddings k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> Re(g(ring_sub k x y)) = Re(g x) - Re(g y)`,
  REWRITE_TAC[IN_REAL_EMBEDDINGS; complex_embeddings; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; GSYM complex_sub; RE_SUB]);;

let SRL_RE_MUL = prove
 (`!k:A ring g x y.
        g IN real_embeddings k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> Re(g(ring_mul k x y)) = Re(g x) * Re(g y)`,
  REWRITE_TAC[IN_REAL_EMBEDDINGS] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NFHT_EMBEDDING) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC SRL_RE_MUL_REAL THEN ASM_SIMP_TAC[]);;

let SRL_RE_EQ_0 = prove
 (`!k:A ring g x.
        field k /\ g IN real_embeddings k /\ x IN ring_carrier k
        ==> (Re(g x) = &0 <=> x = ring_0 k)`,
  REWRITE_TAC[IN_REAL_EMBEDDINGS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x:A`] NFHT_EMBEDDING_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[REAL] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM th]) THEN
  REWRITE_TAC[CX_INJ]);;

let SRL_RE_INJ = prove
 (`!k:A ring g x y.
        field k /\ g IN real_embeddings k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> (Re(g x) = Re(g y) <=> x = y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `ring_sub k x y:A`]
    SRL_RE_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0; SRL_RE_SUB] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Signs of the descent coordinates over the reals.                          *)
(* ------------------------------------------------------------------------- *)

let SRL_NEG_LT = prove
 (`!x y. x * y < &0 <=> &0 < x /\ y < &0 \/ x < &0 /\ &0 < y`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`--x:real`; `y:real`] REAL_MUL_POS_LT) THEN
  REWRITE_TAC[REAL_MUL_LNEG] THEN REAL_ARITH_TAC);;

(* A point (x,y) with x <> a1, a2: y^2 > 0, so the largest factor x - a_i    *)
(* is positive.                                                              *)

let SRL_REAL_GENERIC = prove
 (`!a1 a2 a3 x y:real.
        ~(x = a1) /\ ~(x = a2) /\
        y * y = (x - a1) * (x - a2) * (x - a3)
        ==> (a1 < a2 /\ a1 < a3 ==> &0 < x - a1) /\
            (a2 < a1 /\ a2 < a3 ==> &0 < x - a2) /\
            (a3 < a1 /\ a3 < a2 ==> &0 < (x - a1) * (x - a2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
   `y * y = z ==> &0 <= y * y ==> &0 <= z`)) THEN
  REWRITE_TAC[REAL_LE_SQUARE; REAL_MUL_POS_LE; REAL_MUL_POS_LT; SRL_NEG_LT;
              REAL_ENTIRE] THEN
  ASM_REAL_ARITH_TAC);;

(* The points (e1,0) and (e2,0).                                             *)

let SRL_REAL_E1 = prove
 (`!a1 a2 a3:real.
        ~(a1 = a2) /\ ~(a1 = a3) /\ ~(a2 = a3)
        ==> (a1 < a2 /\ a1 < a3 ==> &0 < (a1 - a2) * (a1 - a3)) /\
            (a2 < a1 /\ a2 < a3 ==> &0 < a1 - a2) /\
            (a3 < a1 /\ a3 < a2
             ==> &0 < ((a1 - a2) * (a1 - a3)) * (a1 - a2))`,
  REWRITE_TAC[REAL_MUL_POS_LT; SRL_NEG_LT] THEN REAL_ARITH_TAC);;

let SRL_REAL_E2 = prove
 (`!a1 a2 a3:real.
        ~(a1 = a2) /\ ~(a1 = a3) /\ ~(a2 = a3)
        ==> (a1 < a2 /\ a1 < a3 ==> &0 < a2 - a1) /\
            (a2 < a1 /\ a2 < a3 ==> &0 < (a2 - a1) * (a2 - a3)) /\
            (a3 < a1 /\ a3 < a2
             ==> &0 < (a2 - a1) * (a2 - a1) * (a2 - a3))`,
  REWRITE_TAC[REAL_MUL_POS_LT; SRL_NEG_LT] THEN REAL_ARITH_TAC);;

let SRL_REAL_SQUARES = prove
 (`(!d a:real. ~(a = &0) ==> (&0 < d * a * a <=> &0 < d)) /\
   (!d1 d2 a b:real.
        ~(a = &0) /\ ~(b = &0)
        ==> (&0 < (d1 * a * a) * (d2 * b * b) <=> &0 < d1 * d2))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC(CONJUNCT2 REAL_LT_MUL_EQ) THEN
    ASM_REWRITE_TAC[REAL_LT_SQUARE];
    ONCE_REWRITE_TAC[REAL_ARITH
     `(d1 * a * a) * (d2 * b * b) = (d1 * d2) * (a * a) * (b * b):real`] THEN
    MATCH_MP_TAC(CONJUNCT2 REAL_LT_MUL_EQ) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_LT_SQUARE]]);;

(* ------------------------------------------------------------------------- *)
(* The sign conditions at the real places.                                   *)
(* ------------------------------------------------------------------------- *)

let NF_EC_FULL2_DESCENT_REAL = prove
 (`!k:A ring g e1 e2 e3 p.
        number_field k /\ g IN real_embeddings k /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 k (e1,e2,e3)) p
        ==> nf_full2_realcond k g (e1,e2,e3)
              (ec_full2_descent k (e1,e2,e3) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun (s,t) ->
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; s; t] SRL_RE_INJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`e1:A`,`e2:A`; `e1:A`,`e3:A`; `e2:A`,`e3:A`] THEN
  UNDISCH_TAC `ec_curve(ec_full2 k (e1,e2,e3)) (p:(A#A)option)` THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_full2_descent] THEN
  ASM_SIMP_TAC[EC_FULL2_CURVE] THEN CONJ_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[nf_full2_realcond; SRL_RE_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:A = e1` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[nf_full2_realcond; SRL_RE_SUB; SRL_RE_MUL; RING_SUB] THEN
    MATCH_MP_TAC SRL_REAL_E1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `x:A = e2` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[nf_full2_realcond; SRL_RE_SUB; SRL_RE_MUL; RING_SUB] THEN
    MATCH_MP_TAC SRL_REAL_E2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x:A`; t] SRL_RE_INJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`e1:A`; `e2:A`] THEN
  UNDISCH_TAC
   `ring_pow k y 2 =
    ring_mul k (ring_sub k x e1)
      (ring_mul k (ring_sub k x e2) (ring_sub k (x:A) e3))` THEN
  DISCH_THEN(MP_TAC o AP_TERM `\z:A. Re(g z)`) THEN
  ASM_SIMP_TAC[RING_POW_2; SRL_RE_SUB; SRL_RE_MUL; RING_SUB; RING_MUL] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[nf_full2_realcond; SRL_RE_SUB] THEN
  MATCH_MP_TAC SRL_REAL_GENERIC THEN EXISTS_TAC `Re(g(y:A))` THEN
  ASM_REWRITE_TAC[]);;

let NF_FULL2_REALCOND_SQUARES = prove
 (`!k:A ring g e1 e2 e3 d1 d2 a b.
        number_field k /\ g IN real_embeddings k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> (nf_full2_realcond k g (e1,e2,e3)
               (ring_mul k d1 (ring_pow k a 2),
                ring_mul k d2 (ring_pow k b 2)) <=>
             nf_full2_realcond k g (e1,e2,e3) (d1,d2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; t] SRL_RE_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`a:A`; `b:A`] THEN
  ASM_SIMP_TAC[nf_full2_realcond; RING_POW_2; RING_MUL; SRL_RE_MUL;
               SRL_REAL_SQUARES]);;

(* ------------------------------------------------------------------------- *)
(* The Selmer group with the real conditions.                                *)
(* ------------------------------------------------------------------------- *)

let NF_EC_FULL2_SELMER_REAL_IMAGE = prove
 (`!k:A ring e1 e2 e3 p.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 k (e1,e2,e3)) p
        ==> (nf_sqclass k (FST(ec_full2_descent k (e1,e2,e3) p)),
             nf_sqclass k (SND(ec_full2_descent k (e1,e2,e3) p))) IN
            nf_full2_selmer_real k (e1,e2,e3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier k /\ (e2:A) IN ring_carrier k /\
    (e3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`]
    EC_FULL2_DESCENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[nf_full2_selmer_real; IN_ELIM_PAIR_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NF_EC_FULL2_SELMER_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->complex`; `d1:A`; `d2:A`] THEN
  ASM_SIMP_TAC[SLS_SQCLASS_ELEMENT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `e1:A`; `e2:A`; `e3:A`;
                 `FST(ec_full2_descent k (e1,e2,e3) p):A`;
                 `SND(ec_full2_descent k (e1,e2,e3) p):A`;
                 `y1:A`; `y2:A`] NF_FULL2_REALCOND_SQUARES) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NF_EC_FULL2_DESCENT_REAL THEN ASM_REWRITE_TAC[]);;

let NF_EC_FULL2_SELMER_REAL_RANK_BOUND = prove
 (`!k:A ring e1 e2 e3.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> FINITE(nf_full2_selmer_real k (e1,e2,e3)) /\
            2 EXP (group_rank(ec_group(ec_full2 k (e1,e2,e3))) + 2) <=
            CARD(nf_full2_selmer_real k (e1,e2,e3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(nf_full2_selmer_real k (e1,e2,e3:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `nf_full2_selmer k (e1,e2,e3:A)` THEN
    ASM_SIMP_TAC[NF_FULL2_SELMER_FINITE] THEN
    REWRITE_TAC[SUBSET; nf_full2_selmer_real; FORALL_PAIR_THM;
                IN_ELIM_PAIR_THM] THEN
    SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) = 2)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [number_field]) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier k /\ (e2:A) IN ring_carrier k /\
    (e3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPEC `ec_group(ec_full2 k (e1,e2,e3)):((A#A)option)group`
    GROUP_SQUARE_CLASSES_CARD) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_GROUP) THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] FND_FULL2_FG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`] EC_FULL2_TWO_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[EXP_ADD; ARITH_RULE `2 EXP 2 = 4`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
    [`right_coset (ec_group(ec_full2 k (e1,e2,e3)))
       {group_pow (ec_group(ec_full2 k (e1,e2,e3))) y 2 | y |
        y IN group_carrier(ec_group(ec_full2 (k:A ring) (e1,e2,e3)))}`;
     `\p:(A#A)option.
        nf_sqclass k (FST(ec_full2_descent k (e1,e2,e3) p)),
        nf_sqclass k (SND(ec_full2_descent k (e1,e2,e3) p))`;
     `group_carrier(ec_group(ec_full2 (k:A ring) (e1,e2,e3)))`;
     `nf_full2_selmer_real k (e1,e2,e3:A)`]
   FND_CARD_IMAGE_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`]
      FND_FULL2_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC NF_EC_FULL2_SELMER_REAL_IMAGE THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `q:(A#A)option`] THEN
    REWRITE_TAC[nf_sqclass] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `q:(A#A)option`]
      FND_FULL2_CARRIER) THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`]
      FND_FULL2_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `p:(A#A)option`;
                   `q:(A#A)option`] FND_COSET_DESCENT) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A test: the 2-Selmer group of y^2 = x^3 - x over Q.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The prime ideals pZ of O_Q = Z and the valuations v_pZ.                   *)
(* ------------------------------------------------------------------------- *)

let SEX_RAT_VAL_NUM = prove
 (`!p n. prime p /\ ~(n = 0)
         ==> dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (ideal_generated (ring_of_integers rational_field) {&p}) (&n) =
             &(index p n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SEX_RAT_PRIME_IDEAL) THEN
  MP_TAC(SPECL [`n:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `m:num`] SEX_RAT_IDEAL_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p}` THEN
  SUBGOAL_THEN `dedekind_valuation
                (ring_of_integers rational_field,rational_field) I P (&p) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `P:real->bool`; `&p:real`]
      NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
      RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                   `P:real->bool`] IDEAL_VALUATION_PRIME) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                 RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&m = ring_0 rational_field)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_valuation
                (ring_of_integers rational_field,rational_field) I P (&m) = &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `P:real->bool`; `&m:real`]
      NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    MP_TAC(ISPECL [`rational_field`; `&m:real`]
      NUMBER_FIELD_VALUATION_INTEGRAL) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
      RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED; IN_RATIONAL_FIELD;
      RATIONAL_NUM] THEN
    DISCH_THEN(MP_TAC o SPEC `P:real->bool`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&n = ring_mul rational_field
                       (ring_pow rational_field (&p) (index p n)) (&m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&p = ring_0 rational_field)` ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_pow rational_field (&p) (index p n) =
                  ring_0 rational_field)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0; FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                 RATIONAL_NUM];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NUMBER_FIELD_VALUATION_MUL o
    lhand o snd) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; IN_RATIONAL_FIELD;
    RATIONAL_NUM;
               RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NUMBER_FIELD_VALUATION_POW o
    lhand o lhand o snd) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; IN_RATIONAL_FIELD;
    RATIONAL_NUM;
               RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let SEX_RAT_VAL_RAT = prove
 (`!p x m q. prime p /\ ~(m = 0) /\ ~(q = 0) /\ abs x = &m / &q
             ==> dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (ideal_generated (ring_of_integers rational_field) {&p}) x =
                 &(index p m) - &(index p q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[RATIONAL_FIELD_CLAUSES] th)) o
    MATCH_MP SEX_RAT_PRIME_IDEAL) THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p}` THEN
  SUBGOAL_THEN
    `dedekind_valuation (ring_of_integers rational_field,rational_field) I P
     (&m / &q) =
                &(index p m) - &(index p q)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `P:real->bool`; `&m:real`; `&q:real`]
      NUMBER_FIELD_VALUATION_DIV) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; IN_RATIONAL_FIELD;
      RATIONAL_NUM;
                 RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                 REAL_OF_NUM_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "P" THEN
    ASM_SIMP_TAC[SEX_RAT_VAL_NUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (REAL_ARITH
   `abs x = c ==> x = c \/ x = --c`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rational_field`; `P:real->bool`; `&m / &q`]
    NUMBER_FIELD_VALUATION_NEG) THEN
  ASM_SIMP_TAC[IN_RATIONAL_FIELD; RATIONAL_NUM; RATIONAL_CLOSED;
               RATIONAL_FIELD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The bad set and K(S,2): the classes of 1, -1, 2, -2.                      *)
(* ------------------------------------------------------------------------- *)

let SEX_BAD = prove
 (`!P. P IN nf_full2_bad rational_field (--(&1),&0,&1) <=>
       prime_ideal (ring_of_integers rational_field) P /\
       ~(P = {ring_0 rational_field}) /\ real_of_int(--(&4)) IN P`,
  REWRITE_TAC[nf_full2_bad; IN_ELIM_THM; RATIONAL_FIELD_OPS] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; int_neg_th; int_of_num_th] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let SEX_P2_BAD = prove
 (`ideal_generated (ring_of_integers rational_field) {&2} IN
   nf_full2_bad rational_field (--(&1),&0,&1)`,
  REWRITE_TAC[SEX_BAD] THEN SIMP_TAC[SEX_RAT_PRIME_IDEAL; PRIME_2] THEN
  REWRITE_TAC[SEX_RAT_IDEAL_INT; INT_DIVIDES_RNEG; int_divides] THEN
  EXISTS_TAC `&2:int` THEN CONV_TAC INT_REDUCE_CONV);;

let SEX_EVEN_INDEX = prove
 (`!N. ~(N = 0) /\ (!p. prime p /\ ~(p = 2) ==> EVEN(index p N))
       ==> ?a K. ~(K = 0) /\ N = 2 EXP a * K EXP 2`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `N:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN STRIP_TAC THEN ASM_CASES_TAC `N = 1` THENL
   [MAP_EVERY EXISTS_TAC [`0`; `1`] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `N:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `p = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `2 divides N` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num` SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; ARITH_EQ]) THEN
    REMOVE_THEN "IH" (MP_TAC o SPEC `M:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
      ASM_SIMP_TAC[GEN_ALL INDEX_MUL; ARITH_EQ; INDEX_PRIME; PRIME_2] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `K:num`] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`a + 1`; `K:num`] THEN
      ASM_REWRITE_TAC[EXP_ADD] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= index p N` MP_TAC THENL
   [MP_TAC(SPECL [`N:num`; `p:num`; `1`] LE_INDEX) THEN
    ASM_REWRITE_TAC[EXP_1] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
    ASM_REWRITE_TAC[EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `1 <= 2 * j <=> ~(j = 0)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LE_INDEX] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `M:num`) THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`1`; `p EXP 2`; `M:num`] LT_MULT_RCANCEL) THEN
    REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`2`; `p:num`; `2`] EXP_MONO_LE) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
    ASM_SIMP_TAC[GEN_ALL INDEX_MUL; INDEX_EXP; EXP_EQ_0] THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `K:num`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `p * K:num`] THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN ARITH_TAC]);;

let SEX_KS2_ELEMENT = prove
 (`!x. rational x /\ ~(x = &0) /\
       (!p. prime p /\ ~(p = 2)
            ==> &2 divides dedekind_valuation
                  (ring_of_integers rational_field,rational_field) I
                  (ideal_generated (ring_of_integers rational_field) {&p}) x)
       ==> ?d y. (d = &1 \/ d = --(&1) \/ d = &2 \/ d = --(&2)) /\
                 rational y /\ ~(y = &0) /\ x = d * y pow 2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RATIONAL_ALT]) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `q:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `abs x = &0 / &q` THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_ABS_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC `m * q:num` SEX_EVEN_INDEX) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `x:real`; `m:num`; `q:num`] SEX_RAT_VAL_RAT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GEN_ALL INDEX_MUL; GSYM DIVIDES_2; num_divides] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN
    EXISTS_TAC `z + &(index p q):int` THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `K:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?e L. (e = 1 \/ e = 2) /\ ~(L = 0) /\ m * q = e * L EXP 2`
  (X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `L:num`
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THENL
   [MAP_EVERY EXISTS_TAC [`2 EXP (a MOD 2)`; `2 EXP (a DIV 2) * K`] THEN
    ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`a:num`; `2`] MOD_LT_EQ) THEN CONV_TAC NUM_REDUCE_CONV THEN
      SPEC_TAC(`a MOD 2`,`r:num`) THEN GEN_TAC THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
       `r < 2 ==> r = 0 \/ r = 1`)) THEN
      CONV_TAC NUM_REDUCE_CONV;
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
       [MATCH_MP DIVISION (ARITH_RULE `~(2 = 0)`)] THEN
      REWRITE_TAC[EXP_ADD; MULT_EXP; EXP_MULT] THEN REWRITE_TAC[MULT_AC]];
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (free_in `a:num` o concl)))] THEN
  SUBGOAL_THEN `&m / &q = &e * (&L / &q) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD
     `!m q e L. ~(q = &0) /\ m * q = e * L pow 2
                ==> m / q = e * (L / q) pow 2`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ; REAL_OF_NUM_MUL; REAL_OF_NUM_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (REAL_ARITH
   `abs x = c ==> x = c \/ x = --c`)) THENL
   [EXISTS_TAC `&e:real`; EXISTS_TAC `--(&e):real`] THEN
  EXISTS_TAC `&L / &q` THEN
  ASM_REWRITE_TAC[REAL_MUL_LNEG; REAL_DIV_EQ_0; REAL_OF_NUM_EQ] THEN
  SIMP_TAC[RATIONAL_CLOSED] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let SEX_SQCLASS_SQUARE = prove
 (`!d y. rational d /\ ~(d = &0) /\ rational y /\ ~(y = &0)
         ==> nf_sqclass rational_field (d * y pow 2) =
             nf_sqclass rational_field d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_sqclass] THEN
  MP_TAC(ISPECL [`rational_field`; `d * y pow 2`; `d:real`]
    FND_KS2_COSET_EQ) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
               RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; REAL_ENTIRE;
               REAL_POW_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `d * y:real` THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED] THEN REAL_ARITH_TAC);;

let SEX_KS2_CASES = prove
 (`!c. c IN nf_ks2 rational_field (nf_full2_bad rational_field (--(&1),&0,&1))
       ==> c = nf_sqclass rational_field (&1) \/
           c = nf_sqclass rational_field (--(&1)) \/
           c = nf_sqclass rational_field (&2) \/
           c = nf_sqclass rational_field (--(&2))`,
  GEN_TAC THEN REWRITE_TAC[nf_ks2; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[GSYM nf_sqclass] THEN
  MP_TAC(SPEC `x:real` SEX_KS2_ELEMENT) THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_RATIONAL_FIELD]) THEN
    ASM_REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 RATIONAL_FIELD_CLAUSES))] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SEX_RAT_PRIME_IDEAL; SEX_BAD; SEX_RAT_IDEAL_INT] THEN
    REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ARITH_RULE `4 = 2 EXP 2`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] PRIME_DIVEXP)) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:real`; `y:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SEX_SQCLASS_SQUARE o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN
      SUBST1_TAC) THEN SIMP_TAC[RATIONAL_CLOSED] THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[]);;

let SEX_KS2_CASES_INT = prove
 (`!c. c IN nf_ks2 rational_field (nf_full2_bad rational_field (--(&1),&0,&1))
       ==> ?a. (a = &1 \/ a = --(&1) \/ a = &2 \/ a = --(&2)) /\
               c = nf_sqclass rational_field (real_of_int a)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SEX_KS2_CASES) THEN
  STRIP_TAC THENL
   [EXISTS_TAC `&1:int`; EXISTS_TAC `--(&1):int`; EXISTS_TAC `&2:int`;
    EXISTS_TAC `--(&2):int`] THEN
  ASM_REWRITE_TAC[int_of_num_th; int_neg_th] THEN CONV_TAC INT_REDUCE_CONV);;

let SEX_SQCLASS_SELF = prove
 (`!d. rational d ==> d IN nf_sqclass rational_field d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SLS_SQCLASS_ELEMENT; IN_RATIONAL_FIELD] THEN
  EXISTS_TAC `&1` THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; IN_ELIM_THM] THEN
  REWRITE_TAC[RATIONAL_NUM] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The real place.                                                           *)
(* ------------------------------------------------------------------------- *)

let SEX_REAL_EMBEDDING = prove
 (`?g. g IN real_embeddings rational_field /\ !x. rational x ==> g x = Cx x`,
  MP_TAC(ISPECL [`rational_field`; `Cx`] COMPLEX_EMBEDDINGS_RESTRICTION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET_UNIV; CX_NEG; CX_ADD; CX_MUL];
    MATCH_MP_TAC MONO_EXISTS THEN
    SIMP_TAC[IN_REAL_EMBEDDINGS; IN_RATIONAL_FIELD; REAL_CX]]);;

let SEX_REALCOND = prove
 (`!g d1 d2. (!x. rational x ==> g x = Cx x) /\ rational d1
             ==> (nf_full2_realcond rational_field g (--(&1),&0,&1) (d1,d2) <=>
                  &0 < d1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_full2_realcond] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; RE_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Squares modulo 8 and the four 2-coverings.                                *)
(* ------------------------------------------------------------------------- *)

let SEX_SQUARE_REM8 = prove
 (`!x:int. (x pow 2) rem &8 = &0 /\ &2 divides x \/
           (x pow 2) rem &8 = &4 /\ &2 divides x \/
           (x pow 2) rem &8 = &1 /\ ~(&2 divides x)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  SUBGOAL_THEN `(x:int) rem &2 = (x rem &8) rem &2` SUBST1_TAC THENL
   [MP_TAC(SPECL [`x:int`; `&2:int`; `&4:int`]
      (CONJUNCT1 INT_REM_REM_MUL)) THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_RED_CONV) THEN SIMP_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  MP_TAC(SPECL [`x:int`; `&8:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_ARITH `~(&8:int = &0)`; INT_ABS_NUM] THEN
  SPEC_TAC(`x rem &8`,`r:int`) THEN GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (INT_ARITH
   `&0 <= r:int /\ r < &8
    ==> r = &0 \/ r = &1 \/ r = &2 \/ r = &3 \/ r = &4 \/
        r = &5 \/ r = &6 \/ r = &7`)) THEN
  CONV_TAC INT_REDUCE_CONV);;

let SEX_REM8_POLY = prove
 (`!a b c x y z:int.
        (a * x - b * y - c * z) rem &8 =
        (a * (x rem &8) - b * (y rem &8) - c * (z rem &8)) rem &8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!a b c x y z x' y' z' n:int.
        (x' == x) (mod n) /\ (y' == y) (mod n) /\ (z' == z) (mod n)
        ==> (a * x - b * y - c * z == a * x' - b * y' - c * z') (mod n)`) THEN
  REWRITE_TAC[INT_REM_MOD_SELF]);;

let SEX_COVER_MOD8 = prove
 (`!d1 d2 t1 t2 t3 t4:int.
        (d1 = &1 \/ d1 = &2) /\ (d2 = &2 \/ d2 = --(&2)) /\
        &8 divides (d1 * t1 pow 2 - d2 * t2 pow 2 - &1 * t4 pow 2) /\
        &8 divides (d1 * t1 pow 2 - (d1 * d2) * t3 pow 2 - &2 * t4 pow 2)
        ==> &2 divides t1 /\ &2 divides t2 /\ &2 divides t3 /\
            &2 divides t4`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  MAP_EVERY (fun t -> STRIP_ASSUME_TAC(SPEC t SEX_SQUARE_REM8))
   [`t1:int`; `t2:int`; `t3:int`; `t4:int`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  ONCE_REWRITE_TAC[SEX_REM8_POLY] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Levels at pZ over Q and the 2-adic non-solvability.                       *)
(* ------------------------------------------------------------------------- *)

let SEX_PMULT_NUM = prove
 (`!p N n.
        prime p
        ==> (nf_pmult rational_field
               (ideal_generated (ring_of_integers rational_field) {&p}) N
               (&n) <=>
             p EXP N divides n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nf_pmult; IN_RATIONAL_FIELD; RATIONAL_NUM;
              RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[DIVIDES_0] THEN
  ASM_SIMP_TAC[SEX_RAT_VAL_NUM; INT_OF_NUM_LE; LE_INDEX] THEN
  ASM_MESON_TAC[PRIME_1]);;

let SEX_PMULT_NEG = prove
 (`!P N x. nf_pmult rational_field P N (--x) <=>
           nf_pmult rational_field P N x`,
  REPEAT GEN_TAC THEN EQ_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; REAL_NEG_NEG]);;

let SEX_PMULT_INT = prove
 (`!p N a.
        prime p
        ==> (nf_pmult rational_field
               (ideal_generated (ring_of_integers rational_field) {&p}) N
               (real_of_int a) <=>
             (&p:int) pow N divides a)`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
   (SPEC `a:int` INT_IMAGE) THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; SEX_PMULT_NEG; INT_DIVIDES_RNEG] THEN
  ASM_SIMP_TAC[SEX_PMULT_NUM; INT_OF_NUM_POW; GSYM num_divides]);;

let SEX_PINT_DENOM = prove
 (`!p x. prime p /\
         nf_pint rational_field
           (ideal_generated (ring_of_integers rational_field) {&p}) x
         ==> ?n. ~(p divides n) /\ integer(&n * x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SEX_RAT_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`rational_field`;
                 `ideal_generated (ring_of_integers rational_field) {&p}`;
                 `x:real`] NF_PINT_REPRESENTATION) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                  RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                    RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) o
    GEN_REWRITE_RULE I [INTEGER_CASES] o check ((=) `integer b` o concl)) THEN
  EXISTS_TAC `n:num` THENL
   [UNDISCH_TAC `~(&n IN ideal_generated (ring_of_integers rational_field)
                   {&p})` THEN
    ASM_REWRITE_TAC[SEX_RAT_IDEAL_NUM];
    UNDISCH_TAC `~(--(&n) IN ideal_generated (ring_of_integers rational_field)
                   {&p})` THEN
    SUBGOAL_THEN `--(&n) = real_of_int(--(&n))` SUBST1_TAC THENL
     [REWRITE_TAC[int_neg_th; int_of_num_th]; ALL_TAC] THEN
    REWRITE_TAC[SEX_RAT_IDEAL_INT; INT_DIVIDES_RNEG; GSYM num_divides] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `--(&n) * x = a` THEN
    REWRITE_TAC[REAL_MUL_LNEG; REAL_ARITH `--y = a <=> y = --a`] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[INTEGER_NEG]]);;

let SEX_PMULT_UNIT_MUL = prove
 (`!p N n x.
        prime p /\ ~(p divides n) /\ rational x
        ==> (nf_pmult rational_field
               (ideal_generated (ring_of_integers rational_field) {&p}) N
               (&n * x) <=>
             nf_pmult rational_field
               (ideal_generated (ring_of_integers rational_field) {&p}) N x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SEX_RAT_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`rational_field`;
                 `ideal_generated (ring_of_integers rational_field) {&p}`;
                 `N:num`; `&n:real`; `x:real`] NF_PMULT_UNIT_MUL) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; GSYM NF_PMULT_0;
                  IN_RATIONAL_FIELD] THEN
  ASM_SIMP_TAC[SEX_PMULT_NUM; EXP; EXP_1; DIVIDES_1] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES]);;

let SEX_PMULT2_SCALE = prove
 (`!D x t. ~(2 divides D) /\ rational x /\ real_of_int t = &D pow 2 * x /\
           nf_pmult rational_field
             (ideal_generated (ring_of_integers rational_field) {&2}) 3 x
           ==> &8 divides t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(2 divides D EXP 2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVEXP; PRIME_2]; ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `3`; `t:int`] SEX_PMULT_INT) THEN
  ASM_REWRITE_TAC[PRIME_2; GSYM REAL_OF_NUM_POW] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_RED_CONV) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_POW; SEX_PMULT_UNIT_MUL; PRIME_2]);;

let SEX_PMULT2_EVEN = prove
 (`!D z t. ~(2 divides D) /\ rational z /\ real_of_int t = &D * z /\
           &2 divides t
           ==> nf_pmult rational_field
                 (ideal_generated (ring_of_integers rational_field) {&2}) 1 z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `1`; `t:int`] SEX_PMULT_INT) THEN
  ASM_REWRITE_TAC[PRIME_2; INT_POW_1] THEN
  ASM_SIMP_TAC[SEX_PMULT_UNIT_MUL; PRIME_2]);;

let SEX_INTEGER_DIVIDES = prove
 (`!d n x. n divides d /\ integer(&n * x) ==> integer(&d * x)`,
  REWRITE_TAC[divides] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * x:real = b * (a * x)`] THEN
  ASM_SIMP_TAC[INTEGER_CLOSED]);;

let SEX_NOT_LOCSOLV = prove
 (`!a1 a2:int.
        (a1 = &1 \/ a1 = &2) /\ (a2 = &2 \/ a2 = --(&2))
        ==> ~nf_full2_locsolv rational_field
               (ideal_generated (ring_of_integers rational_field) {&2})
               (--(&1),&0,&1) (real_of_int a1,real_of_int a2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[nf_full2_locsolv; NOT_FORALL_THM] THEN EXISTS_TAC `3` THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`z1:real`; `z2:real`; `z3:real`; `w:real`] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rational z1 /\ rational z2 /\ rational z3 /\ rational w`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[nf_pint; IN_RATIONAL_FIELD]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?D. ~(2 divides D) /\ integer(&D * z1) /\ integer(&D * z2) /\
        integer(&D * z3) /\ integer(&D * w)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> MP_TAC(SPECL [`2`; t] SEX_PINT_DENOM))
     [`z1:real`; `z2:real`; `z3:real`; `w:real`] THEN
    ASM_REWRITE_TAC[PRIME_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `n4:num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `n3:num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `n1 * n2 * n3 * n4:num` THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_2] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC SEX_INTEGER_DIVIDES THENL
     [EXISTS_TAC `n1:num`; EXISTS_TAC `n2:num`; EXISTS_TAC `n3:num`;
      EXISTS_TAC `n4:num`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t1 t2 t3 t4. real_of_int t1 = &D * z1 /\ real_of_int t2 = &D * z2 /\
                  real_of_int t3 = &D * z3 /\ real_of_int t4 = &D * w`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`int_of_real(&D * z1)`; `int_of_real(&D * z2)`;
      `int_of_real(&D * z3)`; `int_of_real(&D * w)`] THEN
    ASM_SIMP_TAC[REAL_OF_INT_OF_REAL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:int`; `a2:int`; `t1:int`; `t2:int`; `t3:int`; `t4:int`]
    SEX_COVER_MOD8) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `rational(real_of_int a1) /\ rational(real_of_int a2)`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[RATIONAL_INTEGER; INTEGER_REAL_OF_INT]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC SEX_PMULT2_SCALE THEN EXISTS_TAC `D:num` THENL
     [EXISTS_TAC `real_of_int a1 * z1 pow 2 - real_of_int a2 * z2 pow 2 -
                  (&0 - -- &1) * w pow 2`;
      EXISTS_TAC `real_of_int a1 * z1 pow 2 -
                  (real_of_int a1 * real_of_int a2) * z3 pow 2 -
                  (&1 - -- &1) * w pow 2`] THEN
    (ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
      [RATIONAL_TAC;
       REWRITE_TAC[int_sub_th; int_mul_th; int_pow_th; int_of_num_th] THEN
       ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING]);
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_conj(dest_neg(concl th)))) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC SEX_PMULT2_EVEN THEN EXISTS_TAC `D:num` THENL
   [EXISTS_TAC `t1:int`; EXISTS_TAC `t2:int`; EXISTS_TAC `t3:int`;
    EXISTS_TAC `t4:int`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Selmer group and the rank.                                            *)
(* ------------------------------------------------------------------------- *)

let SEX_SELMER_SUBSET = prove
 (`nf_full2_selmer_real rational_field (--(&1),&0,&1) SUBSET
   {(nf_sqclass rational_field (&1),nf_sqclass rational_field (&1)),
    (nf_sqclass rational_field (&1),nf_sqclass rational_field (--(&1))),
    (nf_sqclass rational_field (&2),nf_sqclass rational_field (&1)),
    (nf_sqclass rational_field (&2),nf_sqclass rational_field (--(&1)))}`,
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; nf_full2_selmer_real; nf_full2_selmer;
              IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`c1:real->bool`; `c2:real->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `c2:real->bool` SEX_KS2_CASES_INT) THEN
  MP_TAC(SPEC `c1:real->bool` SEX_KS2_CASES_INT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:int`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:int`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `a1 = &1 \/ a1 = &2:int` ASSUME_TAC THENL
   [X_CHOOSE_THEN `g:real->complex` STRIP_ASSUME_TAC SEX_REAL_EMBEDDING THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`g:real->complex`; `real_of_int a1`; `real_of_int a2`]) THEN
    ASM_SIMP_TAC[SEX_SQCLASS_SELF; RATIONAL_INTEGER; INTEGER_REAL_OF_INT;
                 SEX_REALCOND] THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_lt] THEN
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o check
      (free_in `a1:int` o concl)) THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `a2 = &1 \/ a2 = --(&1):int` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`ideal_generated (ring_of_integers rational_field) {&2}`;
      `real_of_int a1`; `real_of_int a2`]) THEN
    ASM_SIMP_TAC[SEX_SQCLASS_SELF; RATIONAL_INTEGER; INTEGER_REAL_OF_INT;
                 SEX_P2_BAD] THEN
    MP_TAC(SPECL [`a1:int`; `a2:int`] SEX_NOT_LOCSOLV) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o check
      (fun th -> is_disj(concl th) && free_in `a2:int` (concl th))) THEN
    CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check
    (fun th -> length(disjuncts(concl th)) = 2))) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ; int_of_num_th; int_neg_th]);;

let SEX_RANK_BOUND = prove
 (`FINITE(nf_full2_selmer_real rational_field (--(&1),&0,&1)) /\
   2 EXP (group_rank(ec_group(ec_full2 rational_field (--(&1),&0,&1))) + 2)
   <= CARD(nf_full2_selmer_real rational_field (--(&1),&0,&1))`,
  MP_TAC(ISPECL [`rational_field`; `--(&1)`; `&0`; `&1`]
    NF_EC_FULL2_SELMER_REAL_RANK_BOUND) THEN
  REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
              RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
  SIMP_TAC[INTEGER_CLOSED] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let EC_X3_MINUS_X_SELMER_REAL = prove
 (`CARD(nf_full2_selmer_real rational_field (--(&1),&0,&1)) = 4`,
  MP_TAC SEX_RANK_BOUND THEN STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `(a:num) <= 4 /\ 4 <= a ==> a = 4`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC
     `CARD {(nf_sqclass rational_field (&1),nf_sqclass rational_field (&1)),
            (nf_sqclass rational_field (&1),
             nf_sqclass rational_field (--(&1))),
            (nf_sqclass rational_field (&2),nf_sqclass rational_field (&1)),
            (nf_sqclass rational_field (&2),
             nf_sqclass rational_field (--(&1)))}` THEN
    REWRITE_TAC[CARD_LE_4] THEN MATCH_MP_TAC CARD_SUBSET THEN
    REWRITE_TAC[SEX_SELMER_SUBSET; FINITE_INSERT; FINITE_EMPTY];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
     `(a:num) <= b ==> 4 <= a ==> 4 <= b`)) THEN
    REWRITE_TAC[EXP_ADD] THEN
    MP_TAC(SPECL [`2`; `group_rank(ec_group(ec_full2 rational_field
                     (--(&1),&0,&1)))`] EXP_EQ_0) THEN
    REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC]);;

let EC_X3_MINUS_X_RANK_SELMER = prove
 (`group_rank(ec_group(ec_full2 rational_field (--(&1),&0,&1))) = 0`,
  MP_TAC SEX_RANK_BOUND THEN REWRITE_TAC[EC_X3_MINUS_X_SELMER_REAL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `4 = 2 EXP 2`] THEN
  REWRITE_TAC[LE_EXP; ARITH_EQ] THEN ARITH_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nflocal_iface;;
type_invention_error := ellport_nflocal_tie;;
