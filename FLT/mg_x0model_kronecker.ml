(* ========================================================================= *)
(* The Kronecker dichotomies at a place of X_0(N q): the centres of a place  *)
(* W of the function field of level N * q over an algebraically closed       *)
(* field k0 of characteristic 0, read along the two degeneracy maps to the   *)
(* level N (hecke_alpha_bar, the inclusion; hecke_beta_bar, q -> q^q), are   *)
(* related modulo a valuation subring v of k0 with a residue map red of      *)
(* characteristic q by the q-th power map.                                   *)
(*                                                                           *)
(* KRONECKER_COORDINATEWISE_DICHOTOMY: if j and j(q^N) have the values aj,   *)
(* aN in v at the restriction of W along alpha and bj, bN at the restriction *)
(* along beta, then red aj = (red bj)^q or (red aj)^q = red bj, and the same *)
(* for aN, bN; and j (resp. j(q^N)) has a value in v along alpha iff it has  *)
(* one along beta.                                                           *)
(*                                                                           *)
(* Proofs. Phi_q(j, j(q^q)) = 0 for the modular polynomial Phi_q, monic with *)
(* integer coefficients and symmetric; evaluation at W (a place of degree    *)
(* one) carries the relation to the values, and the reduction of Phi_q       *)
(* modulo q is (X - Y^q) (X^q - Y) (Kronecker's congruence, in the form of   *)
(* the coefficient array).                                                   *)
(*                                                                           *)
(* The first section holds general lemmas on the double sums                 *)
(*   sum_a (sum_b c a b x^b) y^a                                             *)
(* of an integer array c in a ring (ring homomorphisms, evaluation at a      *)
(* place, the Kronecker array) and on values at restricted places.           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "100/green.ml";;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jbarorddich.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placespecord.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_kronecker.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvelocalplaces.ml";;
type_invention_error := true;;

let mg_x0model_kronecker_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Double sums of an integer array in a ring.                                *)
(* ------------------------------------------------------------------------- *)

(* The double sum of the array with one entry 1 at (i,j).                    *)
let RING_ZPOLY2_SUM_DELTA = prove
 (`!(r:A ring) m s t i j.
        s IN ring_carrier r /\ t IN ring_carrier r /\ i <= m /\ j <= m
        ==> ring_sum r (0..m)
             (\a. ring_mul r
                   (ring_sum r (0..m)
                     (\b. ring_mul r
                           (ring_of_int r
                             (if a = i /\ b = j then &1 else &0))
                           (ring_pow r s b)))
                   (ring_pow r t a)) =
            ring_mul r (ring_pow r s j) (ring_pow r t i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:num.
        ring_sum r (0..m)
         (\b. ring_mul r
               (ring_of_int r (if a = i /\ b = j then &1 else &0))
               (ring_pow r (s:A) b)) =
        if a = i then ring_pow r s j else ring_0 r`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `a:num` THEN ASM_CASES_TAC `a:num = i` THEN
    ASM_REWRITE_TAC[] THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum r (0..m)
         (\b. if b = j then ring_pow r (s:A) j else ring_0 r)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_0;
                     RING_MUL_LID; RING_MUL_LZERO; RING_POW];
        ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_POW]];
      MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `b:num` THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (0..m)
     (\a. if a = i then ring_mul r (ring_pow r (s:A) j) (ring_pow r t i)
          else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_POW; RING_MUL]]);;

(* The double sum is additive in the array.                                  *)
let RING_ZPOLY2_SUM_ADD = prove
 (`!(r:A ring) m s t (c1:num->num->int) c2.
        s IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_sum r (0..m)
             (\a. ring_mul r
                   (ring_sum r (0..m)
                     (\b. ring_mul r (ring_of_int r (c1 a b + c2 a b))
                                     (ring_pow r s b)))
                   (ring_pow r t a)) =
            ring_add r
             (ring_sum r (0..m)
               (\a. ring_mul r
                     (ring_sum r (0..m)
                       (\b. ring_mul r (ring_of_int r (c1 a b))
                                       (ring_pow r s b)))
                     (ring_pow r t a)))
             (ring_sum r (0..m)
               (\a. ring_mul r
                     (ring_sum r (0..m)
                       (\b. ring_mul r (ring_of_int r (c2 a b))
                                       (ring_pow r s b)))
                     (ring_pow r t a)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_OF_INT_ADD; RING_ADD_RDISTRIB; RING_OF_INT; RING_POW;
               RING_SUM_ADD; FINITE_NUMSEG; RING_MUL; RING_SUM]);;

let RING_ZPOLY2_SUM_SUB = prove
 (`!(r:A ring) m s t (c1:num->num->int) c2.
        s IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_sum r (0..m)
             (\a. ring_mul r
                   (ring_sum r (0..m)
                     (\b. ring_mul r (ring_of_int r (c1 a b - c2 a b))
                                     (ring_pow r s b)))
                   (ring_pow r t a)) =
            ring_sub r
             (ring_sum r (0..m)
               (\a. ring_mul r
                     (ring_sum r (0..m)
                       (\b. ring_mul r (ring_of_int r (c1 a b))
                                       (ring_pow r s b)))
                     (ring_pow r t a)))
             (ring_sum r (0..m)
               (\a. ring_mul r
                     (ring_sum r (0..m)
                       (\b. ring_mul r (ring_of_int r (c2 a b))
                                       (ring_pow r s b)))
                     (ring_pow r t a)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_OF_INT_SUB; RING_SUB_RDISTRIB; RING_OF_INT; RING_POW;
               RING_SUM_SUB; FINITE_NUMSEG; RING_MUL; RING_SUM]);;

(* The array of (X - Y^q) (X^q - Y): the form in which Kronecker's           *)
(* congruence gives the modular polynomial of prime level q modulo q.        *)
let RING_ZPOLY2_KRONECKER_ARRAY = prove
 (`!(r:A ring) q m s t.
        2 <= q /\ q + 1 <= m /\ s IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_sum r (0..m)
             (\a. ring_mul r
                   (ring_sum r (0..m)
                     (\b. ring_mul r
                           (ring_of_int r
                             (((if a = q + 1 /\ b = 0 then &1 else &0) +
                               (if a = 0 /\ b = q + 1 then &1 else &0)) -
                              ((if a = 1 /\ b = 1 then &1 else &0) +
                               (if a = q /\ b = q then &1 else &0))))
                           (ring_pow r s b)))
                   (ring_pow r t a)) =
            ring_mul r (ring_sub r s (ring_pow r t q))
                       (ring_sub r (ring_pow r s q) t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:num`; `s:A`; `t:A`;
    `\(a:num) (b:num). (if a = q + 1 /\ b = 0 then &1 else &0) +
           (if a = 0 /\ b = q + 1 then &1 else &0):int`;
    `\(a:num) (b:num). (if a = 1 /\ b = 1 then &1 else &0) +
           (if a = q /\ b = q then &1 else &0):int`]
   RING_ZPOLY2_SUM_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:num`; `s:A`; `t:A`;
    `\(a:num) (b:num). if a = q + 1 /\ b = 0 then &1:int else &0`;
    `\(a:num) (b:num). if a = 0 /\ b = q + 1 then &1:int else &0`]
   RING_ZPOLY2_SUM_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:num`; `s:A`; `t:A`;
    `\(a:num) (b:num). if a = 1 /\ b = 1 then &1:int else &0`;
    `\(a:num) (b:num). if a = q /\ b = q then &1:int else &0`]
   RING_ZPOLY2_SUM_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `1 <= m /\ q <= m` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ZPOLY2_SUM_DELTA; LE_0] THEN
  ASM_SIMP_TAC[GSYM ADD1; ring_pow; RING_POW_1] THEN
  SUBGOAL_THEN
   `ring_pow r (s:A) q IN ring_carrier r /\
    ring_pow r (t:A) q IN ring_carrier r`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow r (t:A) q`,`w:A`) THEN
  SPEC_TAC(`ring_pow r (s:A) q`,`u:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN RING_TAC);;

(* A ring homomorphism carries the double sum to the double sum.             *)
let RING_HOMOMORPHISM_ZPOLY2 = prove
 (`!(r:A ring) (r':B ring) f (c:num->num->int) m x y.
        ring_homomorphism(r,r') f /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> f(ring_sum r (0..m)
               (\a. ring_mul r
                     (ring_sum r (0..m)
                       (\b. ring_mul r (ring_of_int r (c a b))
                                       (ring_pow r x b)))
                     (ring_pow r y a))) =
            ring_sum r' (0..m)
             (\a. ring_mul r'
                   (ring_sum r' (0..m)
                     (\b. ring_mul r' (ring_of_int r' (c a b))
                                      (ring_pow r' (f x) b)))
                   (ring_pow r' (f y) a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`]
    (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`]
    RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_SUM; RING_POW; RING_OF_INT;
               o_DEF]);;

(* At a place w of degree one: if x has a value in a valuation subring av of *)
(* the constants and y is a root of the double sum at x, monic in y, then y  *)
(* has a value in av and the values satisfy the same relation.               *)
let CURVE_PLACE_ZPOLY2_VALUE = prove
 (`!k l (h:A->B) w av (c:num->num->int) m n x y.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ valuation_subring k av /\
        n <= m /\ (!a b. n < a ==> c a b = &0) /\
        (!b. c n b = if b = 0 then &1 else &0) /\
        x IN w /\ curve_eval (k,l) h w x IN av /\ y IN ring_carrier l /\
        ring_sum l (0..m)
         (\a. ring_mul l
               (ring_sum l (0..m)
                 (\b. ring_mul l (ring_of_int l (c a b)) (ring_pow l x b)))
               (ring_pow l y a)) = ring_0 l
        ==> y IN w /\ curve_eval (k,l) h w y IN av /\
            ring_sum k (0..m)
             (\a. ring_mul k
                   (ring_sum k (0..m)
                     (\b. ring_mul k (ring_of_int k (c a b))
                            (ring_pow k (curve_eval (k,l) h w x) b)))
                   (ring_pow k (curve_eval (k,l) h w y) a)) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(y:B) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_ZPOLY2_ROOT_MEM THEN
    MAP_EVERY EXISTS_TAC
     [`l:B ring`; `c:num->num->int`; `m:num`; `n:num`; `x:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `c:num->num->int`; `m:num`; `x:B`; `y:B`]
      CURVE_EVAL_ZPOLY2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_0 l = (h:A->B) (ring_0 k)` SUBST1_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_0];
      MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_REWRITE_TAC[RING_0]];
    DISCH_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_ZPOLY2_ROOT_MEM THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `c:num->num->int`; `m:num`; `n:num`;
      `curve_eval (k,l) (h:A->B) w x`] THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]]);;

(* Kronecker's congruence on values: s, t in a subring v of k0 that satisfy  *)
(* the modular equation of prime level q reduce, under a homomorphism red    *)
(* to a field of characteristic q, to a pair with red s = (red t)^q or       *)
(* (red s)^q = red t.                                                        *)
let KRONECKER_VALUE_DICHOTOMY = prove
 (`!(k:A ring) (k0:B ring) v (red:B->A) q (c:num->num->int) m s t.
        prime q /\ field k /\ ring_char k = q /\ v subring_of k0 /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi q) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi q < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field q (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        s IN v /\ t IN v /\
        ring_sum k0 (0..m)
         (\a. ring_mul k0
               (ring_sum k0 (0..m)
                 (\b. ring_mul k0 (ring_of_int k0 (c a b)) (ring_pow k0 s b)))
               (ring_pow k0 t a)) = ring_0 k0
        ==> red s = ring_pow k (red t) q \/ ring_pow k (red s) q = red t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= q /\ dedekind_psi q = q + 1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2; DEDEKIND_PSI_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `q + 1 <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi q) b = if b = 0 then &1 else &0` THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN
    UNDISCH_TAC `!a b. m < a \/ m < b ==> (c:num->num->int) a b = &0` THEN
    DISCH_THEN(MP_TAC o SPECL [`dedekind_psi q`; `0`]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k0 (v:B->bool)) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(red:B->A) s IN ring_carrier k /\ red t IN ring_carrier k /\
    red (ring_0 k0) = ring_0 k /\ integral_domain k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`;
                     `red:B->A`] RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k0:B ring`; `\x:B. x`;
                 `c:num->num->int`; `m:num`; `s:B`; `t:B`]
    RING_HOMOMORPHISM_ZPOLY2) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`; `red:B->A`;
                 `c:num->num->int`; `m:num`; `s:B`; `t:B`]
    RING_HOMOMORPHISM_ZPOLY2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`q:num`; `c:num->num->int`; `m:num`; `k:A ring`]
    MODULAR_POLYNOMIAL_DATA_MAP_INT_CAST_EQ_OF_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `m:num`; `(red:B->A) s`;
                 `(red:B->A) t`] RING_ZPOLY2_KRONECKER_ARRAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB_EQ_0; RING_SUB;
               RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Values at a place and at its restriction along a map.                     *)
(* ------------------------------------------------------------------------- *)

(* For a homomorphism f of fields over k and a place W of degree one of the  *)
(* target whose preimage is a place: x - a has positive order at the         *)
(* preimage iff f x has the value a at W.                                    *)
let CURVE_ORD_POS_RESTRICT_VALUE = prove
 (`!k l l' (h:A->B) (h':A->C) (gmap:B->C) W x a.
        field_extension (k,l') h' /\ curve_place (k,l') h' W /\
        curve_place_degree (k,l') h' W = 1 /\
        field l /\ ring_homomorphism (l,l') gmap /\
        (!c. c IN ring_carrier k ==> gmap(h c) = h' c) /\
        curve_place (k,l) h {y | y IN ring_carrier l /\ gmap y IN W} /\
        x IN ring_carrier l /\ a IN ring_carrier k /\ ~(x = h a)
        ==> (&0 < curve_ord l {y | y IN ring_carrier l /\ gmap y IN W}
                   (ring_sub l x (h a)) <=>
             gmap x IN W /\ curve_eval (k,l') h' W (gmap x) = a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> rand(concl th) = `W:C->bool`)) THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_place (k,l) (h:A->B)
        {y | y IN ring_carrier l /\ (gmap:B->C) y IN W}` THEN
    REWRITE_TAC[curve_place] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `h':A->C`;
    `gmap:B->C`; `W:C->bool`; `ring_sub l x ((h:A->B) a)`]
   CURVE_ORD_POS_RESTRICT_ALONG) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(gmap:B->C) (ring_sub l x (h a)) = ring_sub l' (gmap x) (h' (a:A))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `gmap:B->C`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:B`; `(h:A->B) a`]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_EVAL_EQ_CONST THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(x = (h:A->B) a)` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `gmap:B->C`]
    FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[]);;

(* The reduction of the values at a place of degree one: evaluation followed *)
(* by a homomorphism red of a subring v of the constants is a ring           *)
(* homomorphism on the elements with a value in v.                           *)
let CURVE_EVAL_REDUCTION_HOMOMORPHISM = prove
 (`!k l (h:A->B) w v (kr:C ring) red.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        ring_homomorphism (subring_generated k v,kr) red
        ==> ring_homomorphism
             (subring_generated l
               {y | y IN w /\ curve_eval (k,l) h w y IN v},kr)
             (red o curve_eval (k,l) h w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `subring_generated k (v:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `subring_generated (subring_generated l (w:B->bool))
      {y | y IN w /\ curve_eval (k,l) (h:A->B) w y IN v} =
    subring_generated l {y | y IN w /\ curve_eval (k,l) h w y IN v}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated l (w:B->bool)`; `k:A ring`;
    `{y | y IN w /\ curve_eval (k,l) (h:A->B) w y IN v}`; `v:A->bool`;
    `curve_eval (k,l) (h:A->B) w`] RING_HOMOMORPHISM_BETWEEN_SUBRINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_EVAL_RING_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    SET_TAC[]]);;

(* In a subfield of k((q)) the double sum is the bivariate integer           *)
(* polynomial laurent_zpoly2 of the Laurent field.                           *)
let LAURENT_ZPOLY2_SUBFIELD_SUM = prove
 (`!(k:A ring) G (c:num->num->int) m x y.
        field k /\
        x IN ring_carrier(subfield_generated (laurent_field k) G) /\
        y IN ring_carrier(subfield_generated (laurent_field k) G)
        ==> ring_sum (subfield_generated (laurent_field k) G) (0..m)
             (\a. ring_mul (subfield_generated (laurent_field k) G)
                   (ring_sum (subfield_generated (laurent_field k) G) (0..m)
                     (\b. ring_mul (subfield_generated (laurent_field k) G)
                           (ring_of_int
                              (subfield_generated (laurent_field k) G)
                              (c a b))
                           (ring_pow (subfield_generated (laurent_field k) G)
                                     x b)))
                   (ring_pow (subfield_generated (laurent_field k) G) y a)) =
            laurent_zpoly2 k c m x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (laurent_field (k:A ring)) G`;
    `laurent_field (k:A ring)`;
    `\z:((1->num)->A)#((1->num)->A)->bool. z`;
    `c:num->num->int`; `m:num`;
    `x:((1->num)->A)#((1->num)->A)->bool`;
    `y:((1->num)->A)#((1->num)->A)->bool`] RING_HOMOMORPHISM_ZPOLY2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LAURENT_ZPOLY2] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
                 `laurent_const (k:A ring)`]
    RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_SIMP_TAC[LAURENT_CONST] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* The same in the function field of level M over k0, with the relation.    *)
let X0NQ_ZPOLY2_SUM = prove
 (`!(k0:B ring) (hq:real->B) M (c:num->num->int) m x y.
        field k0 /\
        x IN ring_carrier(modular_function_field_bar k0 hq M) /\
        y IN ring_carrier(modular_function_field_bar k0 hq M) /\
        laurent_zpoly2 k0 c m x y = ring_0 (laurent_field k0)
        ==> ring_sum (modular_function_field_bar k0 hq M) (0..m)
             (\a. ring_mul (modular_function_field_bar k0 hq M)
                   (ring_sum (modular_function_field_bar k0 hq M) (0..m)
                     (\b. ring_mul (modular_function_field_bar k0 hq M)
                           (ring_of_int (modular_function_field_bar k0 hq M)
                                        (c a b))
                           (ring_pow (modular_function_field_bar k0 hq M)
                                     x b)))
                   (ring_pow (modular_function_field_bar k0 hq M) y a)) =
            ring_0 (modular_function_field_bar k0 hq M)`,
  REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_ZPOLY2_SUBFIELD_SUM] THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The function field of level N * q: restricted places and values.          *)
(* ------------------------------------------------------------------------- *)

(* The restrictions of a place of the level N * q along the two degeneracy   *)
(* maps are places of the level N.                                           *)
let X0NQ_RESTRICT_PLACES =
  let INTEGRAL_ALGEBRAIC = prove
   (`!(h:A->B) k l.
          field k /\ field l /\ integral_extension (k,l) h
          ==> algebraic_extension (k,l) h`,
    REPEAT GEN_TAC THEN REWRITE_TAC[integral_extension] THEN STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (k:A ring,l:B ring) h` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ASM_REWRITE_TAC[algebraic_extension] THEN
      ASM_MESON_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC]]) in
  prove
 (`!(k0:B ring) (hq:real->B) N q W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(q = 0) /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> curve_place (k0,modular_function_field_bar k0 hq N)
                        (laurent_const k0)
             {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_alpha_bar k0 N q x IN W} /\
            curve_place (k0,modular_function_field_bar k0 hq N)
                        (laurent_const k0)
             {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_beta_bar k0 N q x IN W}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_alpha_bar_integral; hecke_beta_bar_integral;
              GSYM modular_function_field_bar] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (k0,modular_function_field_bar k0 hq N)
                    (laurent_const (k0:B ring)) /\
    field_extension (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const (k0:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field (modular_function_field_bar (k0:B ring) hq N) /\
    field (modular_function_field_bar (k0:B ring) hq (N * q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`; `hecke_alpha_bar (k0:B ring) N q`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     CURVE_PLACE_RESTRICT);
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`; `hecke_beta_bar (k0:B ring) N q`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     CURVE_PLACE_RESTRICT)] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_ALGEBRAIC] THEN
  UNDISCH_TAC
   `curve_place (k0,modular_function_field_bar k0 hq (N * q))
                (laurent_const (k0:B ring)) W` THEN
  REWRITE_TAC[curve_place; o_THM; hecke_alpha_bar; hecke_beta_bar] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]);;

(* Values at W of an element x of the level N and of its image under beta,   *)
(* for x with a symmetric integer relation, monic of degree n, between x and *)
(* beta x (the modular equation of level q).                                 *)
let X0NQ_KRONECKER_PLACE_VALUES = prove
 (`!(k0:B ring) (hq:real->B) N q v W (c:num->num->int) m n x.
        algebraically_closed_field k0 /\
        ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ ~(q = 0) /\ valuation_subring k0 v /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        n <= m /\ (!a b. n < a ==> c a b = &0) /\
        (!b. c n b = if b = 0 then &1 else &0) /\
        x IN ring_carrier(modular_function_field_bar k0 hq N) /\
        (!a. a IN ring_carrier k0 ==> ~(x = laurent_const k0 a)) /\
        laurent_zpoly2 k0 c m x (laurent_qexpand k0 q x) =
        ring_0 (laurent_field k0) /\
        laurent_zpoly2 k0 c m (laurent_qexpand k0 q x) x =
        ring_0 (laurent_field k0)
        ==> (!a. a IN ring_carrier k0
                 ==> (&0 < curve_ord (modular_function_field_bar k0 hq N)
                             {y | y IN ring_carrier
                                        (modular_function_field_bar k0 hq N) /\
                                  hecke_alpha_bar k0 N q y IN W}
                             (ring_sub (modular_function_field_bar k0 hq N)
                                       x (laurent_const k0 a)) <=>
                      x IN W /\
                      curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                                 (laurent_const k0) W x = a) /\
                     (&0 < curve_ord (modular_function_field_bar k0 hq N)
                             {y | y IN ring_carrier
                                        (modular_function_field_bar k0 hq N) /\
                                  hecke_beta_bar k0 N q y IN W}
                             (ring_sub (modular_function_field_bar k0 hq N)
                                       x (laurent_const k0 a)) <=>
                      laurent_qexpand k0 q x IN W /\
                      curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                                 (laurent_const k0) W
                                 (laurent_qexpand k0 q x) = a)) /\
            (x IN W /\
             curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W x IN v
             ==> laurent_qexpand k0 q x IN W /\
                 curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W (laurent_qexpand k0 q x)
                 IN v /\
                 ring_sum k0 (0..m)
                  (\a. ring_mul k0
                        (ring_sum k0 (0..m)
                          (\b. ring_mul k0 (ring_of_int k0 (c a b))
                                 (ring_pow k0
                                   (curve_eval
                                     (k0,modular_function_field_bar k0 hq
                                           (N * q))
                                     (laurent_const k0) W x) b)))
                        (ring_pow k0
                          (curve_eval
                            (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W (laurent_qexpand k0 q x))
                          a)) = ring_0 k0) /\
            (laurent_qexpand k0 q x IN W /\
             curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W (laurent_qexpand k0 q x) IN v
             ==> x IN W /\
                 curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W x IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k0:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    X0NQ_RESTRICT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (modular_function_field_bar k0 hq N,
      modular_function_field_bar k0 hq (N * q))
     (hecke_alpha_bar (k0:B ring) N q) /\
    ring_homomorphism
     (modular_function_field_bar k0 hq N,
      modular_function_field_bar k0 hq (N * q))
     (hecke_beta_bar (k0:B ring) N q)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`hecke_alpha_bar_integral (k0:B ring) hq N q`;
      `hecke_beta_bar_integral (k0:B ring) hq N q`] THEN
    REWRITE_TAC[hecke_alpha_bar_integral; hecke_beta_bar_integral;
                GSYM modular_function_field_bar; integral_extension] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `FN = modular_function_field_bar (k0:B ring) hq N` THEN
  ABBREV_TAC `FQ = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  SUBGOAL_THEN
   `field_extension (k0,FN) (laurent_const (k0:B ring)) /\
    field_extension (k0,FQ) (laurent_const (k0:B ring))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["FN"; "FQ"] THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (FN:(((1->num)->B)#((1->num)->B)->bool)ring) /\
    field (FQ:(((1->num)->B)#((1->num)->B)->bool)ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place_degree (k0,FQ) (laurent_const (k0:B ring)) W = 1`
  ASSUME_TAC THENL
   [EXPAND_TAC "FQ" THEN
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
    ASM_REWRITE_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k0:B ring`; `FN:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
        `hecke_alpha_bar (k0:B ring) N q`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `x:((1->num)->B)#((1->num)->B)->bool`; `a:B`]
       CURVE_ORD_POS_RESTRICT_VALUE) THEN
      ASM_SIMP_TAC[hecke_alpha_bar];
      MP_TAC(ISPECL
       [`k0:B ring`; `FN:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
        `hecke_beta_bar (k0:B ring) N q`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `x:((1->num)->B)#((1->num)->B)->bool`; `a:B`]
       CURVE_ORD_POS_RESTRICT_VALUE) THEN
      ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier FQ /\
    laurent_qexpand k0 q x IN ring_carrier FQ`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`FN:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `hecke_alpha_bar (k0:B ring) N q`;
        `x:((1->num)->B)#((1->num)->B)->bool`]
       RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[hecke_alpha_bar];
      MP_TAC(ISPECL
       [`FN:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `hecke_beta_bar (k0:B ring) N q`;
        `x:((1->num)->B)#((1->num)->B)->bool`]
       RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[hecke_beta_bar]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `c:num->num->int`; `m:num`;
    `x:((1->num)->B)#((1->num)->B)->bool`;
    `laurent_qexpand (k0:B ring) q x`] X0NQ_ZPOLY2_SUM) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `c:num->num->int`; `m:num`;
    `laurent_qexpand (k0:B ring) q x`;
    `x:((1->num)->B)#((1->num)->B)->bool`] X0NQ_ZPOLY2_SUM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN CONJ_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`; `v:B->bool`;
      `c:num->num->int`; `m:num`; `n:num`;
      `x:((1->num)->B)#((1->num)->B)->bool`;
      `laurent_qexpand (k0:B ring) q x`] CURVE_PLACE_ZPOLY2_VALUE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k0:B ring`; `FQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`; `v:B->bool`;
      `c:num->num->int`; `m:num`; `n:num`;
      `laurent_qexpand (k0:B ring) q x`;
      `x:((1->num)->B)#((1->num)->B)->bool`] CURVE_PLACE_ZPOLY2_VALUE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* j and j(q^N) in the function field of level N over k0: they are           *)
(* modular_jq k0 and its q-expansion by N, and neither is a constant.        *)
let X0NQ_JQ_FACTS = prove
 (`!(k0:B ring) (hq:real->B) N.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0)
        ==> modular_jbar k0 hq = modular_jq k0 /\
            modular_jnbar k0 hq N = laurent_qexpand k0 N (modular_jq k0) /\
            modular_jq k0 IN
            ring_carrier(modular_function_field_bar k0 hq N) /\
            laurent_qexpand k0 N (modular_jq k0) IN
            ring_carrier(modular_function_field_bar k0 hq N) /\
            (!a. a IN ring_carrier k0
                 ==> ~(modular_jq k0 = laurent_const k0 a)) /\
            (!a. a IN ring_carrier k0
                 ==> ~(laurent_qexpand k0 N (modular_jq k0) =
                       laurent_const k0 a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  SUBGOAL_THEN `modular_jbar (k0:B ring) hq = modular_jq k0` ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_JBAR] THEN ASM_SIMP_TAC[MODULAR_JQ_COEFFEMB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jnbar (k0:B ring) hq N = laurent_qexpand k0 N (modular_jq k0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_JNBAR] THEN
    ASM_SIMP_TAC[LAURENT_COEFFEMB_QEXPAND; MODULAR_JQ; MODULAR_JQ_COEFFEMB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k0:B ring) IN
    ring_carrier(modular_function_field_bar k0 hq N) /\
    laurent_qexpand k0 N (modular_jq k0) IN
    ring_carrier(modular_function_field_bar k0 hq N)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
      MODULAR_JBAR_IN_BASE_CHANGE) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
      MODULAR_JNBAR_IN_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k0
        ==> ~(modular_jq (k0:B ring) = laurent_const k0 a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
      TRANSCENDENTAL_COEFFMAP_MODULAR_JQ_X0_FULL) THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFEMB; transcendental_over;
                 GSYM modular_function_field_bar] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:B` THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:B` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`laurent_field (k0:B ring)`; `laurent_field (k0:B ring)`;
                 `laurent_qexpand (k0:B ring) N`]
    FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; LAURENT_FIELD;
               TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[MODULAR_JQ; LAURENT_CONST; LAURENT_QEXPAND_CONST]);;

(* The common set-up of the two dichotomies: symmetric modular polynomial    *)
(* data c, m of level q and, for x = j and x = j(q^N), the three clauses of  *)
(* X0NQ_KRONECKER_PLACE_VALUES.                                              *)
let X0NQ_KRONECKER_SETUP = prove
 (`!(k0:B ring) (hq:real->B) N q v W.
        algebraically_closed_field k0 /\
        ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ valuation_subring k0 v /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> ?(c:num->num->int) m.
              (!a b. m < a \/ m < b ==> c a b = &0) /\
              (!b. c (dedekind_psi q) b = if b = 0 then &1 else &0) /\
              (!a b. dedekind_psi q < a ==> c a b = &0) /\
              laurent_zpoly2 rational_field c m (modular_jq rational_field)
               (laurent_qexpand rational_field q
                 (modular_jq rational_field)) =
              ring_0 (laurent_field rational_field) /\
              !x. x = modular_jq k0 \/
                  x = laurent_qexpand k0 N (modular_jq k0)
                  ==> x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                      (!a. a IN ring_carrier k0
                           ==> ~(x = laurent_const k0 a)) /\
                      laurent_zpoly2 k0 c m x (laurent_qexpand k0 q x) =
                      ring_0 (laurent_field k0) /\
                      laurent_zpoly2 k0 c m (laurent_qexpand k0 q x) x =
                      ring_0 (laurent_field k0) /\
                      dedekind_psi q <= m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k0:B ring) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPEC `q:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->num->int` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `dedekind_psi q <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi q) b = if b = 0 then &1 else &0` THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN
    UNDISCH_TAC `!a b. m < a \/ m < b ==> (c:num->num->int) a b = &0` THEN
    DISCH_THEN(MP_TAC o SPECL [`dedekind_psi q`; `0`]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`] X0NQ_JQ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq (k0:B ring))) =
    laurent_qexpand k0 (N * q) (modular_jq k0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; MODULAR_JQ] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `c:num->num->int`; `m:num`; `q:num`; `1`]
    MODULAR_JQ_PHI_QEXPAND) THEN
  MP_TAC(ISPECL [`k0:B ring`; `c:num->num->int`; `m:num`; `q:num`; `1`]
    MODULAR_JQ_PHI_QEXPAND_SYM) THEN
  MP_TAC(ISPECL [`k0:B ring`; `c:num->num->int`; `m:num`; `q:num`; `N:num`]
    MODULAR_JQ_PHI_QEXPAND) THEN
  MP_TAC(ISPECL [`k0:B ring`; `c:num->num->int`; `m:num`; `q:num`; `N:num`]
    MODULAR_JQ_PHI_QEXPAND_SYM) THEN
  ASM_SIMP_TAC[ARITH_EQ; MULT_CLAUSES; LAURENT_QEXPAND_1; MODULAR_JQ] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The centres of W: under the four order conditions of the dichotomies, j,  *)
(* j(q^N) and their images under beta have the values aj, aN, bj, bN at W,   *)
(* and each coordinate satisfies Kronecker's alternative.                    *)
let X0NQ_KRONECKER_CENTRES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) W aj aN bj bN.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ valuation_subring k0 v /\
        field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        aj IN v /\ aN IN v /\ bj IN v /\ bN IN v /\
        &0 < curve_ord (modular_function_field_bar k0 hq N)
              {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                   hecke_alpha_bar k0 N q x IN W}
              (ring_sub (modular_function_field_bar k0 hq N)
                 (modular_jq k0) (laurent_const k0 aj)) /\
        &0 < curve_ord (modular_function_field_bar k0 hq N)
              {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                   hecke_alpha_bar k0 N q x IN W}
              (ring_sub (modular_function_field_bar k0 hq N)
                 (laurent_qexpand k0 N (modular_jq k0))
                 (laurent_const k0 aN)) /\
        &0 < curve_ord (modular_function_field_bar k0 hq N)
              {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                   hecke_beta_bar k0 N q x IN W}
              (ring_sub (modular_function_field_bar k0 hq N)
                 (modular_jq k0) (laurent_const k0 bj)) /\
        &0 < curve_ord (modular_function_field_bar k0 hq N)
              {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                   hecke_beta_bar k0 N q x IN W}
              (ring_sub (modular_function_field_bar k0 hq N)
                 (laurent_qexpand k0 N (modular_jq k0))
                 (laurent_const k0 bN))
        ==> (modular_jq k0 IN W /\
             curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W (modular_jq k0) = aj) /\
            (laurent_qexpand k0 q (modular_jq k0) IN W /\
             curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W
                        (laurent_qexpand k0 q (modular_jq k0)) = bj) /\
            (laurent_qexpand k0 N (modular_jq k0) IN W /\
             curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W
                        (laurent_qexpand k0 N (modular_jq k0)) = aN) /\
            (laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))
             IN W /\
             curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W
                        (laurent_qexpand k0 q
                          (laurent_qexpand k0 N (modular_jq k0))) = bN) /\
            (red aj = ring_pow k (red bj) q \/
             ring_pow k (red aj) q = red bj) /\
            (red aN = ring_pow k (red bN) q \/
             ring_pow k (red aN) q = red bN)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    REWRITE_TAC[field_extension; ring_monomorphism] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:B->bool) subring_of k0 /\ (!a. a IN v ==> a IN ring_carrier k0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(aj:B) IN ring_carrier k0 /\ aN IN ring_carrier k0 /\
    bj IN ring_carrier k0 /\ bN IN ring_carrier k0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    X0NQ_KRONECKER_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `modular_jq (k0:B ring)` th) THEN
    MP_TAC(SPEC `laurent_qexpand k0 N (modular_jq (k0:B ring))` th)) THEN
  REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`; `c:num->num->int`;
    `m:num`; `dedekind_psi q`; `modular_jq (k0:B ring)`]
   X0NQ_KRONECKER_PLACE_VALUES) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "AJ")
   (CONJUNCTS_THEN2 (LABEL_TAC "BJ1") (LABEL_TAC "BJ2"))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`; `c:num->num->int`;
    `m:num`; `dedekind_psi q`;
    `laurent_qexpand k0 N (modular_jq (k0:B ring))`]
   X0NQ_KRONECKER_PLACE_VALUES) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "AN")
   (CONJUNCTS_THEN2 (LABEL_TAC "BN1") (LABEL_TAC "BN2"))) THEN
  USE_THEN "AJ" (fun th -> MP_TAC(CONJUNCT1(MP (SPEC `aj:B` th)
    (ASSUME `(aj:B) IN ring_carrier k0`)))) THEN
  USE_THEN "AJ" (fun th -> MP_TAC(CONJUNCT2(MP (SPEC `bj:B` th)
    (ASSUME `(bj:B) IN ring_carrier k0`)))) THEN
  USE_THEN "AN" (fun th -> MP_TAC(CONJUNCT1(MP (SPEC `aN:B` th)
    (ASSUME `(aN:B) IN ring_carrier k0`)))) THEN
  USE_THEN "AN" (fun th -> MP_TAC(CONJUNCT2(MP (SPEC `bN:B` th)
    (ASSUME `(bN:B) IN ring_carrier k0`)))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "BJ1" MP_TAC THEN REMOVE_THEN "BN1" MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC KRONECKER_VALUE_DICHOTOMY THEN
  MAP_EVERY EXISTS_TAC
   [`k0:B ring`; `v:B->bool`; `c:num->num->int`; `m:num`] THEN
  ASM_REWRITE_TAC[]);;

(* j (resp. j(q^N)) has a value in v along alpha iff it has one along beta.  *)
let X0NQ_KRONECKER_POLES = prove
 (`!(k0:B ring) (hq:real->B) N q v W x.
        algebraically_closed_field k0 /\
        ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ valuation_subring k0 v /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        (x = modular_jq k0 \/ x = laurent_qexpand k0 N (modular_jq k0))
        ==> ((!a. a IN v
                  ==> curve_ord (modular_function_field_bar k0 hq N)
                        {y | y IN ring_carrier
                                   (modular_function_field_bar k0 hq N) /\
                             hecke_alpha_bar k0 N q y IN W}
                        (ring_sub (modular_function_field_bar k0 hq N)
                                  x (laurent_const k0 a)) <= &0) <=>
             (!b. b IN v
                  ==> curve_ord (modular_function_field_bar k0 hq N)
                        {y | y IN ring_carrier
                                   (modular_function_field_bar k0 hq N) /\
                             hecke_beta_bar k0 N q y IN W}
                        (ring_sub (modular_function_field_bar k0 hq N)
                                  x (laurent_const k0 b)) <= &0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!a:B. a IN v ==> a IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    X0NQ_KRONECKER_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`; `c:num->num->int`;
    `m:num`; `dedekind_psi q`; `x:((1->num)->B)#((1->num)->B)->bool`]
   X0NQ_KRONECKER_PLACE_VALUES) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A")
   (CONJUNCTS_THEN2 (LABEL_TAC "B1") (LABEL_TAC "B2"))) THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN
  USE_THEN "A" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "B1" (MP_TAC o MATCH_MP
   (TAUT `(a ==> b /\ c /\ d) ==> (a ==> b /\ c)`)) THEN
  USE_THEN "B2" MP_TAC THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coordinatewise dichotomy.                                             *)
(* ------------------------------------------------------------------------- *)

let KRONECKER_COORDINATEWISE_DICHOTOMY = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) W.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ valuation_subring k0 v /\
        field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> (!aj aN bj bN.
               aj IN v /\ aN IN v /\ bj IN v /\ bN IN v /\
               &0 < curve_ord (modular_function_field_bar k0 hq N)
                     {x | x IN ring_carrier
                                (modular_function_field_bar k0 hq N) /\
                          hecke_alpha_bar k0 N q x IN W}
                     (ring_sub (modular_function_field_bar k0 hq N)
                        (modular_jbar k0 hq) (laurent_const k0 aj)) /\
               &0 < curve_ord (modular_function_field_bar k0 hq N)
                     {x | x IN ring_carrier
                                (modular_function_field_bar k0 hq N) /\
                          hecke_alpha_bar k0 N q x IN W}
                     (ring_sub (modular_function_field_bar k0 hq N)
                        (modular_jnbar k0 hq N) (laurent_const k0 aN)) /\
               &0 < curve_ord (modular_function_field_bar k0 hq N)
                     {x | x IN ring_carrier
                                (modular_function_field_bar k0 hq N) /\
                          hecke_beta_bar k0 N q x IN W}
                     (ring_sub (modular_function_field_bar k0 hq N)
                        (modular_jbar k0 hq) (laurent_const k0 bj)) /\
               &0 < curve_ord (modular_function_field_bar k0 hq N)
                     {x | x IN ring_carrier
                                (modular_function_field_bar k0 hq N) /\
                          hecke_beta_bar k0 N q x IN W}
                     (ring_sub (modular_function_field_bar k0 hq N)
                        (modular_jnbar k0 hq N) (laurent_const k0 bN))
               ==> (red aj = ring_pow k (red bj) q \/
                    ring_pow k (red aj) q = red bj) /\
                   (red aN = ring_pow k (red bN) q \/
                    ring_pow k (red aN) q = red bN)) /\
            ((!a. a IN v
                  ==> curve_ord (modular_function_field_bar k0 hq N)
                        {x | x IN ring_carrier
                                   (modular_function_field_bar k0 hq N) /\
                             hecke_alpha_bar k0 N q x IN W}
                        (ring_sub (modular_function_field_bar k0 hq N)
                           (modular_jbar k0 hq) (laurent_const k0 a))
                      <= &0) <=>
             (!b. b IN v
                  ==> curve_ord (modular_function_field_bar k0 hq N)
                        {x | x IN ring_carrier
                                   (modular_function_field_bar k0 hq N) /\
                             hecke_beta_bar k0 N q x IN W}
                        (ring_sub (modular_function_field_bar k0 hq N)
                           (modular_jbar k0 hq) (laurent_const k0 b))
                      <= &0)) /\
            ((!a. a IN v
                  ==> curve_ord (modular_function_field_bar k0 hq N)
                        {x | x IN ring_carrier
                                   (modular_function_field_bar k0 hq N) /\
                             hecke_alpha_bar k0 N q x IN W}
                        (ring_sub (modular_function_field_bar k0 hq N)
                           (modular_jnbar k0 hq N) (laurent_const k0 a))
                      <= &0) <=>
             (!b. b IN v
                  ==> curve_ord (modular_function_field_bar k0 hq N)
                        {x | x IN ring_carrier
                                   (modular_function_field_bar k0 hq N) /\
                             hecke_beta_bar k0 N q x IN W}
                        (ring_sub (modular_function_field_bar k0 hq N)
                           (modular_jnbar k0 hq N) (laurent_const k0 b))
                      <= &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    REWRITE_TAC[field_extension; ring_monomorphism] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`] X0NQ_JQ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    (K ALL_TAC))) THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `red:B->A`; `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `aj:B`; `aN:B`; `bj:B`; `bN:B`] X0NQ_KRONECKER_CENTRES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    CONJ_TAC THEN MATCH_MP_TAC X0NQ_KRONECKER_POLES THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_x0model_kronecker_saved_interface;;
