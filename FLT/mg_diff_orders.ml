(* ========================================================================= *)
(* Orders and growth of ratios of modular forms from integrality of their    *)
(* q-expansions: if X = E(g) / E(h) for forms g, h of one weight on G        *)
(* (E the q-expansion series, G containing the translation) and              *)
(* X^6 J^(4m) (J - 1728)^(3m) is integral over C[J], then h Delta^m has at   *)
(* most the order of g (E4^2 E6)^m at every point of the upper half plane.   *)
(*                                                                           *)
(* The monic relation of the series over C[J] is a relation between series   *)
(* that are q-expansions of functions; multiplied by a power of E(h) it      *)
(* gives a relation between the functions on the upper half plane, in which  *)
(* the quotient t = P / Q of P = g^6 j^(4m) (j - 1728)^(3m) by Q = h^6 is a  *)
(* root of a monic polynomial with holomorphic coefficients: t is bounded    *)
(* near every point, which bounds the order of the denominator.              *)
(*                                                                           *)
(* At the cusps: if X^(2M) J^(mM+1) (J - 1728)^(mM) is integral over C[1/J]  *)
(* then g (E4^2 E6)^m is small against h Delta^m near every cusp (after      *)
(* multiplication by a power of J the coefficients of the relation are       *)
(* polynomials in j of bounded degree). The two comparisons give the cusp    *)
(* form of weight 2m with q-expansion X theta(J)^m, where theta = q d/dq.    *)
(*                                                                           *)
(*   ANALYTIC_ORDER_LE_OF_ISINTEGRAL_ADJOIN_JQ_POW                           *)
(*   EVENTUALLY_NORM_SLASH_LE_OF_ISINTEGRAL_ADJOIN_JQ_INV_POW                *)
(*   EXISTS_CUSP_FORM_QEXP_EQ_MUL_THETAL_POW_OF_ISINTEGRAL_QEXP_FIELD        *)
(* ========================================================================= *)

let mg_diff_orders_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_diff_tensor.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_orderquot.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/omegarowt2.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
type_invention_error := false;;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
needs "FLT/mf_qexp_small_lemmas.ml";;
type_invention_error := true;;

let mg_diff_orders_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgd_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* A root of a monic polynomial is bounded by 1 + the sum of the norms of    *)
(* the coefficients.                                                         *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_MONIC_ROOT_NORM_BOUND = prove
 (`!n (c:num->complex) t.
     t pow n + vsum {i | i < n} (\i. c i * t pow i) = Cx(&0)
     ==> norm t <= &1 + sum {i | i < n} (\i. norm(c i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `s = sum {i | i < n} (\i. norm((c:num->complex) i))` THEN
  SUBGOAL_THEN `&0 <= s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC SUM_POS_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; NORM_POS_LE];
    ALL_TAC] THEN
  ASM_CASES_TAC `norm(t:complex) <= &1` THENL
   [UNDISCH_TAC `norm(t:complex) <= &1` THEN UNDISCH_TAC `&0 <= s` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC
     `t pow n + vsum {i | i < n} (\i. c i * t pow i) = Cx(&0)` THEN
    ASM_REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; complex_pow;
                    COMPLEX_VEC_0; COMPLEX_ADD_RID; CX_INJ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(t:complex) pow n <= s * norm t pow (n - 1)` MP_TAC THENL
   [SUBGOAL_THEN
     `(t:complex) pow n = --(vsum {i | i < n} (\i. c i * t pow i))`
    (fun th -> REWRITE_TAC[GSYM COMPLEX_NORM_POW; th]) THENL
     [MATCH_MP_TAC(COMPLEX_RING `x + y = Cx(&0) ==> x = --y`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[NORM_NEG] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_NORM o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a:real <= c`) THEN
    EXPAND_TAC "s" THEN
    REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_NORM_MUL;
                COMPLEX_NORM_POW] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `~(norm(t:complex) <= &1)` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `i:num < n` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `n = SUC(n - 1)`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
   [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_pow] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `x <= s ==> x <= &1 + s`) THEN
  MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN
  EXISTS_TAC `norm(t:complex) pow (n - 1)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LT THEN
  UNDISCH_TAC `~(norm(t:complex) <= &1)` THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Every series of the ring generated by J and the constants is the          *)
(* q-expansion of a holomorphic function on the upper half plane.            *)
(* ------------------------------------------------------------------------- *)

let QPARAM_SUMMABLE_SUBRING_GENERATED_JQ = prove
 (`!c. c IN ring_carrier
             (subring_generated (laurent_field complex_ring)
               (modular_jq complex_ring INSERT
                IMAGE (laurent_const complex_ring)
                      (ring_carrier complex_ring)))
       ==> c IN ring_carrier(laurent_field complex_ring) /\
           ?ph. ph holomorphic_on upper_halfplane /\
                !z. z IN upper_halfplane
                    ==> ((\m:int. laurent_coeff complex_ring m c *
                                  nome (&1) (Cx(real_of_int m) * z))
                         family_sums (ph z)) (:int)`,
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL
   [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC]]]] THENL
   [X_GEN_TAC `x:mgd_lc` THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
     (X_CHOOSE_THEN `a:complex` SUBST_ALL_TAC)) THENL
     [EXISTS_TAC `klein_j` THEN
      REWRITE_TAC[HOLOMORPHIC_ON_KLEIN_J; HASSUM_JQ_COMPLEX_QPARAM];
      EXISTS_TAC `\z:complex. (a:complex)` THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; HASSUM_QPARAM_LCONST_LAURENT]];
    REWRITE_TAC[RING_0] THEN EXISTS_TAC `\z:complex. Cx(&0)` THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; HASSUM_QPARAM_CONST_LAURENT];
    REWRITE_TAC[RING_1] THEN EXISTS_TAC `\z:complex. Cx(&1)` THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; HASSUM_QPARAM_CONST_LAURENT];
    X_GEN_TAC `x:mgd_lc` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RING_NEG] THEN
    EXISTS_TAC `\z. Cx(&0) - (f:complex->complex) z` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
      ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_neg (laurent_field complex_ring) x =
      ring_sub (laurent_field complex_ring)
               (ring_0 (laurent_field complex_ring)) x`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_SUB_LZERO]; ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC HASSUM_QPARAM_SUB_LAURENT THEN
    ASM_REWRITE_TAC[RING_0; HASSUM_QPARAM_CONST_LAURENT];
    MAP_EVERY X_GEN_TAC [`x:mgd_lc`; `y:mgd_lc`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `f2:complex->complex` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    EXISTS_TAC `\z. (f:complex->complex) z + f2 z` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC HASSUM_QPARAM_ADD_LAURENT THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:mgd_lc`; `y:mgd_lc`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `f2:complex->complex` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    EXISTS_TAC `\z. (f:complex->complex) z * f2 z` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_REWRITE_TAC[REAL_LT_01]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion series of a form on a set of matrices containing the      *)
(* translation sums to the form.                                             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_QEXP_SERIES_USUMS = prove
 (`!w G (f:complex->complex).
     sl2_t IN G /\ modular_form w G f
     ==> laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)) IN
         ring_carrier(laurent_field complex_ring) /\
         !z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m
                             (laurent_embed complex_ring
                                (\m:1->num. qcoefficient (&1) f (m one))) *
                           nome (&1) (Cx(real_of_int m) * z))
                  family_sums (f z)) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC QCOEFF_LAURENT_USUMS THEN ASM_REWRITE_TAC[REAL_LT_01] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_PERIODIC_T THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `G:mat2->bool`; `\A:mat2. Cx(&1)`] THEN
    ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT];
    MATCH_MP_TAC MODULAR_FORM_MULT_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `G:mat2->bool`; `\A:mat2. Cx(&1)`] THEN
    ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT]]);;

(* ------------------------------------------------------------------------- *)
(* A relation ds W^n + sum_{i<n} c_i W^i = 0 for the series W = X^r ts,      *)
(* where X E(h) = E(g) and ts, ds, c_i are q-expansions of functions tf, df, *)
(* ph_i, multiplied by E(h)^(r n): the ring identity.                        *)
(* ------------------------------------------------------------------------- *)

let RING_RELATION_CLEAR_DENOMINATOR = prove
 (`!(l:A ring) x eg eh ts r n ds (c:num->A).
     x IN ring_carrier l /\ eg IN ring_carrier l /\ eh IN ring_carrier l /\
     ts IN ring_carrier l /\ ds IN ring_carrier l /\
     (!i. i < n ==> c i IN ring_carrier l) /\
     ring_mul l x eh = eg /\
     ring_add l
       (ring_mul l ds (ring_pow l (ring_mul l (ring_pow l x r) ts) n))
       (ring_sum l {i | i < n}
          (\i. ring_mul l (c i)
                 (ring_pow l (ring_mul l (ring_pow l x r) ts) i))) =
     ring_0 l
     ==> ring_add l
           (ring_mul l ds (ring_pow l (ring_mul l (ring_pow l eg r) ts) n))
           (ring_sum l {i | i < n}
              (\i. ring_mul l (c i)
                     (ring_mul l
                        (ring_pow l (ring_mul l (ring_pow l eg r) ts) i)
                        (ring_pow l (ring_pow l eh r) (n - i))))) =
         ring_0 l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (eg:A) r) ts =
    ring_mul l (ring_mul l (ring_pow l x r) ts) (ring_pow l eh r)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      fst(dest_var(rand(concl th))) = "eg")) THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    MATCH_MP_TAC(RING_RULE
     `!(l:A ring) a b c.
        ring_mul l (ring_mul l a c) b = ring_mul l (ring_mul l a b) c`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC `ww = ring_mul l (ring_pow l (x:A) r) ts` THEN
  ABBREV_TAC `qq = ring_pow l (eh:A) r` THEN
  SUBGOAL_THEN `(ww:A) IN ring_carrier l /\ qq IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ww"; "qq"] THEN ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\y:A. ring_mul l y (ring_pow l qq n)` o
    check (fun th -> is_eq(concl th) && rand(concl th) = `ring_0 (l:A ring)`))
  THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_mul l ((c:num->A) i) (ring_pow l ww i) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_MUL; RING_POW; RING_SUM;
               RING_MUL_POW] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!(l:A ring) a b c.
        ring_mul l a (ring_mul l b c) = ring_mul l (ring_mul l a b) c`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `n = i + (n - i)`
  (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [th])
  THENL [UNDISCH_TAC `i:num < n` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN
  MATCH_MP_TAC(RING_RULE
   `!(l:A ring) a b c d.
      ring_mul l a (ring_mul l (ring_mul l b c) d) =
      ring_mul l (ring_mul l a b) (ring_mul l c d)`) THEN
  ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The relation between the functions: with P = g^r tf and Q = h^r,          *)
(* df P^n + sum_{i<n} ph_i P^i Q^(n-i) = 0 on the upper half plane.          *)
(* ------------------------------------------------------------------------- *)

let QEXP_RELATION_FUNCTION_RELATION = prove
 (`!G w (g:complex->complex) (h:complex->complex) X ts tf r n ds df
    (c:num->mgd_lc) (ph:num->complex->complex).
     sl2_t IN G /\ modular_form w G g /\ modular_form w G h /\
     X IN ring_carrier(laurent_field complex_ring) /\
     ring_mul (laurent_field complex_ring) X
       (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) h (m one))) =
     laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g (m one)) /\
     ts IN ring_carrier(laurent_field complex_ring) /\
     (!z. z IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m ts *
                        nome (&1) (Cx(real_of_int m) * z)) family_sums (tf z))
               (:int)) /\
     ds IN ring_carrier(laurent_field complex_ring) /\
     (!z. z IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m ds *
                        nome (&1) (Cx(real_of_int m) * z)) family_sums (df z))
               (:int)) /\
     (!i. i < n
          ==> c i IN ring_carrier(laurent_field complex_ring) /\
              !z. z IN upper_halfplane
                  ==> ((\m:int. laurent_coeff complex_ring m (c i) *
                                nome (&1) (Cx(real_of_int m) * z))
                       family_sums (ph i z)) (:int)) /\
     ring_add (laurent_field complex_ring)
       (ring_mul (laurent_field complex_ring) ds
          (ring_pow (laurent_field complex_ring)
             (ring_mul (laurent_field complex_ring)
                (ring_pow (laurent_field complex_ring) X r) ts) n))
       (ring_sum (laurent_field complex_ring) {i | i < n}
          (\i. ring_mul (laurent_field complex_ring) (c i)
                 (ring_pow (laurent_field complex_ring)
                    (ring_mul (laurent_field complex_ring)
                       (ring_pow (laurent_field complex_ring) X r) ts) i))) =
     ring_0 (laurent_field complex_ring)
     ==> !z. z IN upper_halfplane
             ==> df z * (g z pow r * tf z) pow n +
                 vsum {i | i < n}
                   (\i. ph i z *
                        ((g z pow r * tf z) pow i *
                         (h z pow r) pow (n - i))) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `g:complex->complex`]
    MODULAR_FORM_QEXP_SERIES_USUMS) THEN
  MP_TAC(SPECL [`w:num`; `G:mat2->bool`; `h:complex->complex`]
    MODULAR_FORM_QEXP_SERIES_USUMS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `eg = laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (g:complex->complex) (m one))` THEN
  ABBREV_TAC
   `eh = laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (h:complex->complex) (m one))` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring) eg r) ts IN
    ring_carrier(laurent_field complex_ring) /\
    ring_pow (laurent_field complex_ring) eh r IN
    ring_carrier(laurent_field complex_ring) /\
    (!z. z IN upper_halfplane
         ==> ((\m:int. laurent_coeff complex_ring m
                         (ring_mul (laurent_field complex_ring)
                            (ring_pow (laurent_field complex_ring) eg r)
                            ts) *
                       nome (&1) (Cx(real_of_int m) * z))
              family_sums ((g:complex->complex) z pow r * tf z)) (:int)) /\
    (!z. z IN upper_halfplane
         ==> ((\m:int. laurent_coeff complex_ring m
                         (ring_pow (laurent_field complex_ring) eh r) *
                       nome (&1) (Cx(real_of_int m) * z))
              family_sums ((h:complex->complex) z pow r)) (:int))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
      ASM_SIMP_TAC[REAL_LT_01; RING_POW] THEN
      MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
      ASM_REWRITE_TAC[REAL_LT_01];
      MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
      ASM_REWRITE_TAC[REAL_LT_01]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`; `X:mgd_lc`; `eg:mgd_lc`; `eh:mgd_lc`;
    `ts:mgd_lc`; `r:num`; `n:num`; `ds:mgd_lc`; `c:num->mgd_lc`]
   RING_RELATION_CLEAR_DENOMINATOR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `pp = ring_mul (laurent_field complex_ring)
           (ring_pow (laurent_field complex_ring) eg r) ts` THEN
  ABBREV_TAC `qq = ring_pow (laurent_field complex_ring) eh r` THEN
  DISCH_THEN(LABEL_TAC "k2") THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`(:int)`;
    `\m:int. laurent_coeff complex_ring m
               (ring_0 (laurent_field complex_ring)) *
             nome (&1) (Cx(real_of_int m) * z)`] FAMILY_SUMS_UNIQUE) THEN
  REWRITE_TAC[HASSUM_QPARAM_CONST_LAURENT] THEN
  USE_THEN "k2" (fun th -> GEN_REWRITE_TAC
   (RATOR_CONV o LAND_CONV o ABS_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
  UNDISCH_TAC `z IN upper_halfplane` THEN
  SPEC_TAC(`z:complex`,`z:complex`) THEN
  MATCH_MP_TAC HASSUM_QPARAM_ADD_LAURENT THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_SIMP_TAC[REAL_LT_01; RING_POW] THEN
    MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN ASM_REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  MATCH_MP_TAC HASSUM_QPARAM_SUM_LAURENT THEN
  REWRITE_TAC[REAL_LT_01; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
  ASM_SIMP_TAC[REAL_LT_01; RING_MUL; RING_POW] THEN
  MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
  ASM_SIMP_TAC[REAL_LT_01; RING_POW] THEN CONJ_TAC THEN
  MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN ASM_REWRITE_TAC[REAL_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* If norm(a)^r <= C norm(b)^r near z for functions analytic at z, then b    *)
(* has at most the order of a at z.                                          *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_BALL_LIM_AT_CENTRE = prove
 (`!(f:complex->complex) z r.
     &0 < r /\ f holomorphic_on ball(z,r) ==> (f --> f z) (at z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_BALL] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL]);;

let ANALYTIC_ORDER_LE_OF_NORM_POW_LE = prove
 (`!(a:complex->complex) (b:complex->complex) z r C d.
     a analytic_on {z} /\ b analytic_on {z} /\ 1 <= r /\ &0 < d /\
     (!u. u IN ball(z,d) ==> norm(a u) pow r <= C * norm(b u) pow r)
     ==> eventually (\u. a u = Cx(&0)) (at z) \/
         analytic_order b z <= analytic_order a z`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `eventually (\u. (a:complex->complex) u = Cx(&0)) (at z)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(r = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `1 <= r` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(eventually (\u. (b:complex->complex) u = Cx(&0)) (at z))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(eventually (\u. (a:complex->complex) u = Cx(&0)) (at z))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\u:complex. u IN ball(z:complex,d)`; `z:complex`;
                   `d:real`] EVENTUALLY_AT_OF_BALL) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `eventually (\u. (b:complex->complex) u = Cx(&0)) (at z)` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `u:complex` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `norm((a:complex->complex) u) pow r = &0` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= &0 ==> x = &0`) THEN
      SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `u:complex`) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_0; REAL_POW_ZERO; REAL_MUL_RZERO];
      ASM_REWRITE_TAC[REAL_POW_EQ_0; COMPLEX_NORM_ZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:complex->complex`; `z:complex`] ANALYTIC_ORDER_FACTOR) THEN
  MP_TAC(ISPECL [`b:complex->complex`; `z:complex`] ANALYTIC_ORDER_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:complex->complex`
   (X_CHOOSE_THEN `rb:real` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:complex->complex`
   (X_CHOOSE_THEN `ra:real` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[GSYM NOT_LT; LT_EXISTS] THEN
  ABBREV_TAC `al = analytic_order (a:complex->complex) z` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `((\u. (a1:complex->complex) u pow r) --> Cx(&0)) (at z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIM_NULL_COMPARISON_COMPLEX THEN
    EXISTS_TAC
     `\u:complex. Cx C * ((u - z) pow (SUC e) * (b1:complex->complex) u) pow r`
    THEN CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_AT] THEN
      EXISTS_TAC `min (d:real) (min ra rb)` THEN
      ASM_REWRITE_TAC[REAL_LT_MIN] THEN
      X_GEN_TAC `u:complex` THEN REWRITE_TAC[dist] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(u:complex) IN ball(z,d) /\ u IN ball(z,ra) /\ u IN ball(z,rb)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[IN_BALL; dist] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `u:complex` o check (fun th ->
        free_in `C:real` (concl th))) THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
                  REAL_POW_ADD; REAL_POW_MUL] THEN
      ABBREV_TAC `xx = (norm(u - z:complex) pow al) pow r` THEN
      ABBREV_TAC `yy = (norm(u - z:complex) pow (SUC e)) pow r` THEN
      ABBREV_TAC `aa = norm((a1:complex->complex) u) pow r` THEN
      ABBREV_TAC `bb = norm((b1:complex->complex) u) pow r` THEN
      SUBGOAL_THEN `&0 < xx /\ &0 <= yy * bb` STRIP_ASSUME_TAC THENL
       [MAP_EVERY EXPAND_TAC ["xx"; "yy"; "bb"] THEN
        ASM_SIMP_TAC[REAL_POW_LT; REAL_LE_MUL; REAL_POW_LE; NORM_POS_LE];
        ALL_TAC] THEN
      DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(C:real) * (yy * bb)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `xx:real` THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          free_in `aa:real` (concl th) && not(is_eq(concl th)))) THEN
        REWRITE_TAC[REAL_MUL_AC];
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE]];
      MP_TAC(ISPECL
       [`\u:complex. Cx C *
                     ((u - z) pow (SUC e) * (b1:complex->complex) u) pow r`;
        `z:complex`; `rb:real`] HOLOMORPHIC_ON_BALL_LIM_AT_CENTRE) THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_POW_ZERO; NOT_SUC;
                      COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:complex. (a1:complex->complex) u pow r`; `z:complex`; `ra:real`]
   HOLOMORPHIC_ON_BALL_LIM_AT_CENTRE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`at (z:complex)`; `\u:complex. (a1:complex->complex) u pow r`;
    `(a1:complex->complex) z pow r`; `Cx(&0)`] LIM_UNIQUE) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT; COMPLEX_POW_EQ_0] THEN
  ASM_SMT_TAC[CENTRE_IN_BALL]);;

(* ------------------------------------------------------------------------- *)
(* A finite sum of norms of holomorphic functions is bounded near a point,   *)
(* and the sixth power of g (E4^2 E6)^m in terms of j and Delta.             *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_SUM_NORM_LOCALLY_BOUNDED = prove
 (`!s (ph:num->complex->complex) z n.
     open s /\ z IN s /\ (!i. i < n ==> ph i holomorphic_on s)
     ==> ?d bd. &0 < d /\ ball(z,d) SUBSET s /\
                !u. u IN ball(z,d)
                    ==> sum {i | i < n} (\i. norm(ph i u)) <= bd`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
    EXISTS_TAC `&0` THEN
    ASM_REWRITE_TAC[LT; EMPTY_GSPEC; SUM_CLAUSES; REAL_LE_REFL];
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[LT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
   (X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(ph:num->complex->complex) n continuous at z` MP_TAC THENL
   [SUBGOAL_THEN `(ph:num->complex->complex) n holomorphic_on s` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LT]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN DISCH_THEN(MP_TAC o SPEC `&1`) THEN
  REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`min (d1:real) d2`;
    `norm((ph:num->complex->complex) n z) + &1 + b1`] THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ball(z:complex,d1)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `u:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `{i | i < SUC n} = n INSERT {i | i < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= a + &1 /\ y <= b ==> x + y <= a + &1 + b`) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `u:complex`) THEN
    ANTS_TAC THENL
     [ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[];
      CONV_TAC NORM_ARITH];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_BALL]]);;

let EISNORM_POW6_JINV_DELTA_LEMMA = prove
 (`!(g:complex) e4 e6 j d c m.
     e4 pow 3 = j * d /\ e6 pow 2 = (j - c) * d
     ==> (g * (e4 pow 2 * e6) pow m) pow 6 =
         (g pow 6 * (j pow (4 * m) * (j - c) pow (3 * m))) * d pow (7 * m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(e4 pow 2 * e6) pow 6 = j pow 4 * (j - c) pow 3 * d pow 7`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`e4 pow 3 = j * d`; `e6 pow 2 = (j - c) * d`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [COMPLEX_POW_MUL] THEN
  SUBGOAL_THEN
   `((e4 pow 2 * e6) pow m) pow 6 = ((e4 pow 2 * e6) pow 6) pow m`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The homogeneous form of the root bound, the monic relation of an          *)
(* element integral over a generated subring, and two small lemmas.          *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_HOMOGENEOUS_ROOT_NORM_BOUND = prove
 (`!n (c:num->complex) p q.
     p pow n + vsum {i | i < n} (\i. c i * (p pow i * q pow (n - i))) =
     Cx(&0)
     ==> norm p <= (&1 + sum {i | i < n} (\i. norm(c i))) * norm q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC
     `p pow n + vsum {i | i < n} (\i. c i * (p pow i * q pow (n - i))) =
      Cx(&0)` THEN
    ASM_REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; complex_pow;
                    COMPLEX_VEC_0; COMPLEX_ADD_RID; CX_INJ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `q = Cx(&0)` THENL
   [SUBGOAL_THEN `p = Cx(&0)`
     (fun th -> ASM_REWRITE_TAC[th; COMPLEX_NORM_0; REAL_MUL_RZERO;
                                REAL_LE_REFL]) THEN
    UNDISCH_TAC
     `p pow n + vsum {i | i < n} (\i. c i * (p pow i * q pow (n - i))) =
      Cx(&0)` THEN
    SUBGOAL_THEN
     `vsum {i | i < n} (\i. c i * (p pow i * q pow (n - i))) = Cx(&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_POW_ZERO] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < n ==> ~(n - i = 0)`] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO];
      ASM_REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_POW_EQ_0] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `c:num->complex`; `(p:complex) / q`]
    COMPLEX_MONIC_ROOT_NORM_BOUND) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(COMPLEX_FIELD
     `!x y. ~(y = Cx(&0)) /\ x * y = Cx(&0) ==> x = Cx(&0)`) THEN
    EXISTS_TAC `(q:complex) pow n` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_EQ_0] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `Cx(&0)` &&
      free_in `vsum:(num->bool)->(num->complex)->complex` (concl th))) THEN
    SIMP_TAC[COMPLEX_ADD_RDISTRIB; GSYM VSUM_COMPLEX_RMUL;
             FINITE_NUMSEG_LT] THEN
    BINOP_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_POW_DIV; COMPLEX_DIV_RMUL; COMPLEX_POW_EQ_0];
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(q:complex) pow n = q pow i * q pow (n - i)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN
        UNDISCH_TAC `i:num < n` THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_POW_DIV] THEN
      SUBGOAL_THEN `~((q:complex) pow i = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; CONV_TAC COMPLEX_FIELD]];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV] THEN
  SUBGOAL_THEN `&0 < norm(q:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ]);;

let INTEGRAL_ELEMENT_SUBRING_GENERATED_RELATION = prove
 (`!(r:A ring) s x.
     integral_element (subring_generated r s,r) I x
     ==> ?n c. 0 < n /\
               (!i. i < n ==> c i IN ring_carrier(subring_generated r s)) /\
               ring_add r (ring_pow r x n)
                 (ring_sum r {i | i < n}
                    (\i. ring_mul r (c i) (ring_pow r x i))) = ring_0 r`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r:A ring`; `I:A->A`;
                 `x:A`] INTEGRAL_ELEMENT_EXPLICIT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[I_THM] THEN SIMP_TAC[]);;

let HOLOMORPHIC_NORM_LOCALLY_BOUNDED = prove
 (`!s (f:complex->complex) z.
     open s /\ z IN s /\ f holomorphic_on s
     ==> ?d bd. &0 < d /\ ball(z,d) SUBSET s /\
                !u. u IN ball(z,d) ==> norm(f u) <= bd`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:complex->bool`; `\i:num. (f:complex->complex)`;
                 `z:complex`; `1`] HOLOMORPHIC_SUM_NORM_LOCALLY_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{i | i < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
    REWRITE_TAC[SUM_SING]]);;

let REAL_NORM_BOUND_PRODUCT_LEMMA = prove
 (`!(p:real) q x y s b1 b2.
     &0 <= q /\ &0 <= x /\ &0 <= y /\ &0 <= s /\ s <= b1 /\ x <= b2 /\
     p <= (&1 + s) * q
     ==> p * (x * y) <= ((&1 + b1) * b2) * (q * y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `((&1 + s) * q) * (x * y)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((&1 + b1) * b2) * (q * y) = ((&1 + b1) * q) * (b2 * y)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 <= s` THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(s:real) <= b1` THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_MUL];
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The comparison of orders: X = E(g) / E(h) with X^6 J^(4m) (J - 1728)^(3m) *)
(* integral over C[J].                                                       *)
(* ------------------------------------------------------------------------- *)

let ANALYTIC_ORDER_LE_OF_ISINTEGRAL_ADJOIN_JQ_POW = prove
 (`!G w m (g:complex->complex) (h:complex->complex) X z.
     sl2_t IN G /\ modular_form w G g /\ modular_form w G h /\
     X IN ring_carrier(laurent_field complex_ring) /\
     ring_mul (laurent_field complex_ring) X
       (laurent_embed complex_ring (\k:1->num. qcoefficient (&1) h (k one))) =
     laurent_embed complex_ring (\k:1->num. qcoefficient (&1) g (k one)) /\
     integral_element
      (subring_generated (laurent_field complex_ring)
         (modular_jq complex_ring INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
       laurent_field complex_ring) I
      (ring_mul (laurent_field complex_ring)
        (ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring) X 6)
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) (4 * m)))
        (ring_pow (laurent_field complex_ring)
          (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
             (laurent_const complex_ring (Cx(&1728)))) (3 * m))) /\
     z IN upper_halfplane
     ==> eventually
          (\u. g u * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u) pow m =
           Cx(&0))
          (at z) \/
         analytic_order (\u. h u * modular_discriminant u pow m) z <=
         analytic_order
          (\u. g u * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u) pow m) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_jq complex_ring IN ring_carrier(laurent_field complex_ring) /\
    (!a. laurent_const complex_ring a IN
         ring_carrier(laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[MODULAR_JQ; FIELD_COMPLEX_RING] THEN
    MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
    SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
     (ring_mul (laurent_field complex_ring)
       (ring_pow (laurent_field complex_ring) X 6)
       (ring_pow (laurent_field complex_ring)
          (modular_jq complex_ring) (4 * m)))
     (ring_pow (laurent_field complex_ring)
       (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
          (laurent_const complex_ring (Cx(&1728)))) (3 * m)) =
    ring_mul (laurent_field complex_ring)
     (ring_pow (laurent_field complex_ring) X 6)
     (ring_mul (laurent_field complex_ring)
       (ring_pow (laurent_field complex_ring)
          (modular_jq complex_ring) (4 * m))
       (ring_pow (laurent_field complex_ring)
         (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
            (laurent_const complex_ring (Cx(&1728)))) (3 * m)))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring)
         (modular_jq complex_ring) (4 * m))
      (ring_pow (laurent_field complex_ring)
        (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
           (laurent_const complex_ring (Cx(&1728)))) (3 * m)) IN
    ring_carrier(laurent_field complex_ring) /\
    (!u. u IN upper_halfplane
         ==> ((\k:int. laurent_coeff complex_ring k
                (ring_mul (laurent_field complex_ring)
                  (ring_pow (laurent_field complex_ring)
                     (modular_jq complex_ring) (4 * m))
                  (ring_pow (laurent_field complex_ring)
                    (ring_sub (laurent_field complex_ring)
                       (modular_jq complex_ring)
                       (laurent_const complex_ring (Cx(&1728))))
                    (3 * m))) *
                nome (&1) (Cx(real_of_int k) * u))
              family_sums
                  (klein_j u pow (4 * m) *
                   (klein_j u - Cx(&1728)) pow (3 * m)))
              (:int))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB] THEN
    MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_SIMP_TAC[REAL_LT_01; RING_POW; RING_SUB] THEN CONJ_TAC THEN
    MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
    ASM_SIMP_TAC[REAL_LT_01; RING_SUB; HASSUM_JQ_COMPLEX_QPARAM] THEN
    MATCH_MP_TAC HASSUM_QPARAM_SUB_LAURENT THEN
    ASM_REWRITE_TAC[HASSUM_JQ_COMPLEX_QPARAM; HASSUM_QPARAM_LCONST_LAURENT];
    ALL_TAC] THEN
  ABBREV_TAC
   `ts = ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) (4 * m))
          (ring_pow (laurent_field complex_ring)
            (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
               (laurent_const complex_ring (Cx(&1728)))) (3 * m))` THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    INTEGRAL_ELEMENT_SUBRING_GENERATED_RELATION) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `cc:num->mgd_lc` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?ph:num->complex->complex.
      !i. i < n
          ==> (cc:num->mgd_lc) i IN
              ring_carrier(laurent_field complex_ring) /\
              ph i holomorphic_on upper_halfplane /\
              !u. u IN upper_halfplane
                  ==> ((\k:int. laurent_coeff complex_ring k (cc i) *
                                nome (&1) (Cx(real_of_int k) * u))
                       family_sums (ph i u)) (:int)`
  (X_CHOOSE_TAC `ph:num->complex->complex`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i:num < n` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(cc:num->mgd_lc) i`
      QPARAM_SUMMABLE_SUBRING_GENERATED_JQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field complex_ring) X 6 IN
    ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:mat2->bool`; `w:num`; `g:complex->complex`; `h:complex->complex`;
    `X:mgd_lc`; `ts:mgd_lc`;
    `\u. klein_j u pow (4 * m) * (klein_j u - Cx(&1728)) pow (3 * m)`;
    `6`; `n:num`; `ring_1 (laurent_field complex_ring)`;
    `\u:complex. Cx(&1)`; `cc:num->mgd_lc`; `ph:num->complex->complex`]
   QEXP_RELATION_FUNCTION_RELATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; HASSUM_QPARAM_CONST_LAURENT; RING_MUL_LID;
                 RING_POW; RING_MUL];
    REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN(LABEL_TAC "rel")] THEN
  SUBGOAL_THEN
   `g holomorphic_on upper_halfplane /\ h holomorphic_on upper_halfplane /\
    eisenstein_e 4 holomorphic_on upper_halfplane /\
        eisenstein_e 6 holomorphic_on upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[ARITH] (SPEC `4` EISNORM_MODULAR_FORM)) THEN
    MP_TAC(REWRITE_RULE[ARITH] (SPEC `6` EISNORM_MODULAR_FORM)) THEN
    ASM_SMT_TAC[MODULAR_FORM_HOLOMORPHIC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`upper_halfplane`; `ph:num->complex->complex`; `z:complex`; `n:num`]
    HOLOMORPHIC_SUM_NORM_LOCALLY_BOUNDED) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (X_CHOOSE_THEN `b1:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
         [`upper_halfplane`; `\u:complex. modular_discriminant u pow
          m`; `z:complex`]
    HOLOMORPHIC_NORM_LOCALLY_BOUNDED) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_POW;
               HOLOMORPHIC_ON_MODULAR_DISCRIMINANT]
  THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` (X_CHOOSE_THEN `b2:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`\u. (g:complex->complex) u *
         (eisenstein_e 4 u pow 2 * eisenstein_e 6 u) pow m`;
    `\u. (h:complex->complex) u * modular_discriminant u pow m`;
    `z:complex`; `6`; `(&1 + b1) * b2:real`; `min (d1:real) d2`]
   ANALYTIC_ORDER_LE_OF_NORM_POW_LE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; ARITH_RULE `1 <= 6`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN
    SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN
    SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    REWRITE_TAC[HOLOMORPHIC_ON_MODULAR_DISCRIMINANT; ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `u:complex` THEN REWRITE_TAC[BALL_MIN_INTER; IN_INTER] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(u:complex) IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `ball(z:complex,d1) SUBSET upper_halfplane` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:num`; `\i. (ph:num->complex->complex) i u`;
    `(g:complex->complex) u pow 6 *
     (klein_j u pow (4 * m) * (klein_j u - Cx(&1728)) pow (3 * m))`;
    `(h:complex->complex) u pow 6`]
   COMPLEX_HOMOGENEOUS_ROOT_NORM_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "rel" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_NORM_POW] THEN
  MP_TAC(SPEC `u:complex` EISNORM_4_6_POW_JINV_DELTA) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP EISNORM_POW6_JINV_DELTA_LEMMA th]) THEN
  SUBGOAL_THEN
   `modular_discriminant u pow (7 * m) =
       modular_discriminant u pow m * (modular_discriminant u pow m) pow 6`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_POW; GSYM COMPLEX_POW_ADD] THEN
    AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `pp = (g:complex->complex) u pow 6 *
         (klein_j u pow (4 * m) * (klein_j u - Cx(&1728)) pow (3 * m))` THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_NORM_BOUND_PRODUCT_LEMMA THEN
  EXISTS_TAC
   `sum {i | i < n} (\i. norm((ph:num->complex->complex) i u))` THEN
  ASM_SIMP_TAC[NORM_POS_LE] THEN MATCH_MP_TAC SUM_POS_LE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The ring generated by 1/J and the constants: after multiplication by a    *)
(* power J^d every element is the q-expansion of a function on the upper     *)
(* half plane bounded by a multiple of |j|^d where |j| >= 1.                 *)
(* ------------------------------------------------------------------------- *)

let QPARAM_JQ_POW_MUL_BOUNDED_SERIES = prove
 (`!c (f:complex->complex) b.
     c IN ring_carrier(laurent_field complex_ring) /\
     (!z. z IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m c *
                        nome (&1) (Cx(real_of_int m) * z)) family_sums (f z))
               (:int)) /\
     (!z. z IN upper_halfplane ==> norm(f z) <= b)
     ==> ?K. !d. K <= d
                 ==> ?ph B.
                      (!z. z IN upper_halfplane
                           ==> ((\m:int. laurent_coeff complex_ring m
                                   (ring_mul (laurent_field complex_ring)
                                     (ring_pow (laurent_field complex_ring)
                                        (modular_jq complex_ring) d) c) *
                                   nome (&1) (Cx(real_of_int m) * z))
                                family_sums (ph z)) (:int)) /\
                      (!z. z IN upper_halfplane /\ &1 <= norm(klein_j z)
                           ==> norm(ph z) <= B * norm(klein_j z) pow d)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `0` THEN X_GEN_TAC `d:num` THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\z. klein_j z pow d * (f:complex->complex) z`; `b:real`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_SIMP_TAC[REAL_LT_01; RING_POW; MODULAR_JQ; FIELD_COMPLEX_RING] THEN
    MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
    SIMP_TAC[REAL_LT_01; MODULAR_JQ; FIELD_COMPLEX_RING;
             HASSUM_JQ_COMPLEX_QPARAM];
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE]]);;

let QPARAM_BOUNDED_SUBRING_GENERATED_JQ_INV = prove
 (`!c. c IN ring_carrier
             (subring_generated (laurent_field complex_ring)
               (ring_inv (laurent_field complex_ring)
                         (modular_jq complex_ring) INSERT
                IMAGE (laurent_const complex_ring)
                      (ring_carrier complex_ring)))
       ==> c IN ring_carrier(laurent_field complex_ring) /\
           ?K. !d. K <= d
                   ==> ?ph B.
                        (!z. z IN upper_halfplane
                             ==> ((\m:int. laurent_coeff complex_ring m
                                     (ring_mul (laurent_field complex_ring)
                                       (ring_pow (laurent_field complex_ring)
                                          (modular_jq complex_ring) d) c) *
                                     nome (&1) (Cx(real_of_int m) * z))
                                  family_sums (ph z)) (:int)) /\
                        (!z. z IN upper_halfplane /\ &1 <= norm(klein_j z)
                             ==> norm(ph z) <= B * norm(klein_j z) pow d)`,
  SUBGOAL_THEN
   `field(laurent_field complex_ring) /\
    modular_jq complex_ring IN ring_carrier(laurent_field complex_ring) /\
    ~(modular_jq complex_ring = ring_0(laurent_field complex_ring)) /\
    (!a. laurent_const complex_ring a IN
         ring_carrier(laurent_field complex_ring)) /\
    (!d. ring_pow (laurent_field complex_ring) (modular_jq complex_ring) d IN
         ring_carrier(laurent_field complex_ring)) /\
    (!d z. z IN upper_halfplane
           ==> ((\m:int. laurent_coeff complex_ring m
                   (ring_pow (laurent_field complex_ring)
                      (modular_jq complex_ring) d) *
                   nome (&1) (Cx(real_of_int m) * z))
                family_sums (klein_j z pow d)) (:int))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[LAURENT_FIELD; MODULAR_JQ; MODULAR_JQ_NONZERO;
             FIELD_COMPLEX_RING; RING_POW] THEN
    CONJ_TAC THENL
     [MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
      SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      GEN_TAC THEN MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
      SIMP_TAC[REAL_LT_01; MODULAR_JQ; FIELD_COMPLEX_RING;
               HASSUM_JQ_COMPLEX_QPARAM]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL
   [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC]]]] THENL
   [X_GEN_TAC `x:mgd_lc` THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
     (X_CHOOSE_THEN `a:complex` SUBST_ALL_TAC)) THENL
     [EXISTS_TAC `1` THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`\z. klein_j z pow (d - 1)`; `&1:real`] THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul (laurent_field complex_ring)
         (ring_pow (laurent_field complex_ring) (modular_jq complex_ring) d)
         (ring_inv (laurent_field complex_ring) (modular_jq complex_ring)) =
        ring_pow (laurent_field complex_ring) (modular_jq complex_ring)
                 (d - 1)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `d = SUC(d - 1)` (fun th ->
          GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
        THENL [UNDISCH_TAC `1 <= d` THEN ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC
         `ring_mul (laurent_field complex_ring)
           (ring_mul (laurent_field complex_ring) (modular_jq complex_ring)
             (ring_inv (laurent_field complex_ring)
                       (modular_jq complex_ring)))
           (ring_pow (laurent_field complex_ring) (modular_jq complex_ring)
                     (d - 1))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC(RING_RULE
           `!(l:A ring) a b c.
              ring_mul l (ring_mul l a b) c = ring_mul l (ring_mul l a c) b`)
          THEN ASM_SIMP_TAC[RING_INV];
          ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_LID]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_NORM_POW; REAL_MUL_LID] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC QPARAM_JQ_POW_MUL_BOUNDED_SERIES THEN
      MAP_EVERY EXISTS_TAC [`\z:complex. (a:complex)`; `norm(a:complex)`] THEN
      ASM_REWRITE_TAC[HASSUM_QPARAM_LCONST_LAURENT; REAL_LE_REFL]];
    REWRITE_TAC[RING_0] THEN
    MATCH_MP_TAC QPARAM_JQ_POW_MUL_BOUNDED_SERIES THEN
    MAP_EVERY EXISTS_TAC [`\z:complex. Cx(&0)`; `&0:real`] THEN
    REWRITE_TAC[RING_0; HASSUM_QPARAM_CONST_LAURENT; COMPLEX_NORM_0;
                REAL_LE_REFL];
    REWRITE_TAC[RING_1] THEN
    MATCH_MP_TAC QPARAM_JQ_POW_MUL_BOUNDED_SERIES THEN
    MAP_EVERY EXISTS_TAC [`\z:complex. Cx(&1)`; `&1:real`] THEN
    REWRITE_TAC[RING_1; HASSUM_QPARAM_CONST_LAURENT; COMPLEX_NORM_CX;
                REAL_ABS_NUM; REAL_LE_REFL];
    X_GEN_TAC `x:mgd_lc` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `K1:num` (LABEL_TAC "k1"))) THEN
    ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `K1:num` THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REMOVE_THEN "k1" (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ph1:complex->complex`
     (X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`\z. Cx(&0) - (ph1:complex->complex) z`; `b1:real`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_mul (laurent_field complex_ring)
         (ring_pow (laurent_field complex_ring) (modular_jq complex_ring) d)
         (ring_neg (laurent_field complex_ring) x) =
        ring_sub (laurent_field complex_ring)
         (ring_0 (laurent_field complex_ring))
         (ring_mul (laurent_field complex_ring)
           (ring_pow (laurent_field complex_ring)
              (modular_jq complex_ring) d) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_RNEG; RING_SUB_LZERO; RING_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC HASSUM_QPARAM_SUB_LAURENT THEN
      ASM_SIMP_TAC[RING_0; RING_MUL; HASSUM_QPARAM_CONST_LAURENT];
      ASM_REWRITE_TAC[COMPLEX_SUB_LZERO; NORM_NEG]];
    MAP_EVERY X_GEN_TAC [`x:mgd_lc`; `y:mgd_lc`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `K1:num` (LABEL_TAC "k1")))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `K2:num` (LABEL_TAC "k2")))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `K1 + K2:num` THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `K1 <= d /\ K2 <= d` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `K1 + K2 <= d` THEN ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "k1" (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ph1:complex->complex`
     (X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "k2" (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ph2:complex->complex`
     (X_CHOOSE_THEN `b2:real` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`\z. (ph1:complex->complex) z + ph2 z`; `b1 + b2:real`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD_LDISTRIB] THEN
      MATCH_MP_TAC HASSUM_QPARAM_ADD_LAURENT THEN ASM_SIMP_TAC[RING_MUL];
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
      MATCH_MP_TAC(NORM_ARITH
       `norm(a:complex) <= x /\ norm(b:complex) <= y
        ==> norm(a + b) <= x + y`) THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:mgd_lc`; `y:mgd_lc`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `K1:num` (LABEL_TAC "k1")))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `K2:num` (LABEL_TAC "k2")))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `K1 + K2:num` THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `K2 <= d - K1` ASSUME_TAC THENL
     [UNDISCH_TAC `K1 + K2 <= d` THEN ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "k1" (MP_TAC o SPEC `K1:num`) THEN REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `ph1:complex->complex`
     (X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "k2" (MP_TAC o SPEC `d - K1:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ph2:complex->complex`
     (X_CHOOSE_THEN `b2:real` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`\z. (ph1:complex->complex) z * ph2 z`; `b1 * b2:real`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_mul (laurent_field complex_ring)
         (ring_pow (laurent_field complex_ring) (modular_jq complex_ring) d)
         (ring_mul (laurent_field complex_ring) x y) =
        ring_mul (laurent_field complex_ring)
         (ring_mul (laurent_field complex_ring)
           (ring_pow (laurent_field complex_ring)
              (modular_jq complex_ring) K1) x)
         (ring_mul (laurent_field complex_ring)
           (ring_pow (laurent_field complex_ring)
              (modular_jq complex_ring) (d - K1)) y)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `ring_pow (laurent_field complex_ring) (modular_jq complex_ring) d =
          ring_mul (laurent_field complex_ring)
           (ring_pow (laurent_field complex_ring)
              (modular_jq complex_ring) K1)
           (ring_pow (laurent_field complex_ring)
              (modular_jq complex_ring) (d - K1))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN
          UNDISCH_TAC `K1 + K2 <= d` THEN ARITH_TAC;
          MATCH_MP_TAC(RING_RULE
           `!(l:A ring) a b x y.
              ring_mul l (ring_mul l a b) (ring_mul l x y) =
              ring_mul l (ring_mul l a x) (ring_mul l b y)`) THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
      ASM_SIMP_TAC[REAL_LT_01; RING_MUL];
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      SUBGOAL_THEN
       `norm(klein_j z) pow d =
        norm(klein_j z) pow K1 * norm(klein_j z) pow (d - K1)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN
        UNDISCH_TAC `K1 + K2 <= d` THEN ARITH_TAC;
        ALL_TAC] THEN
      ONCE_REWRITE_TAC[REAL_ARITH
       `((b1:real) * b2) * (t1 * t2) = (b1 * t1) * (b2 * t2)`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE]]]);;

let QPARAM_BOUNDED_COMMON_EXPONENT = prove
 (`!n (c:num->mgd_lc).
     (!i. i < n
          ==> c i IN ring_carrier
                 (subring_generated (laurent_field complex_ring)
                   (ring_inv (laurent_field complex_ring)
                             (modular_jq complex_ring) INSERT
                    IMAGE (laurent_const complex_ring)
                          (ring_carrier complex_ring))))
     ==> ?K ph B.
           !i. i < n
               ==> c i IN ring_carrier(laurent_field complex_ring) /\
                   (!z. z IN upper_halfplane
                        ==> ((\m:int. laurent_coeff complex_ring m
                                (ring_mul (laurent_field complex_ring)
                                  (ring_pow (laurent_field complex_ring)
                                     (modular_jq complex_ring) K) (c i)) *
                                nome (&1) (Cx(real_of_int m) * z))
                             family_sums (ph i z)) (:int)) /\
                   (!z. z IN upper_halfplane /\ &1 <= norm(klein_j z)
                        ==> norm(ph i z) <= B i * norm(klein_j z) pow K)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?Kf. !i. i < n
             ==> (c:num->mgd_lc) i IN
                 ring_carrier(laurent_field complex_ring) /\
                 !d. Kf i <= d
                     ==> ?ph B.
                          (!z. z IN upper_halfplane
                               ==> ((\m:int. laurent_coeff complex_ring m
                                       (ring_mul (laurent_field complex_ring)
                                         (ring_pow
                                            (laurent_field complex_ring)
                                            (modular_jq complex_ring) d)
                                         (c i)) *
                                       nome (&1) (Cx(real_of_int m) * z))
                                    family_sums (ph z)) (:int)) /\
                          (!z. z IN upper_halfplane /\ &1 <= norm(klein_j z)
                               ==> norm(ph z) <= B * norm(klein_j z) pow d)`
  (X_CHOOSE_THEN `Kf:num->num` (LABEL_TAC "kf")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i:num < n` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(c:num->mgd_lc) i`
      QPARAM_BOUNDED_SUBRING_GENERATED_JQ_INV) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Kf:num->num`; `{i:num | i < n}`]
    UPPER_BOUND_FINITE_SET) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num` (LABEL_TAC "kb")) THEN
  EXISTS_TAC `K:num` THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN
  X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i:num < n` THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "kf" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `K:num`)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A monic relation multiplied by a denominator.                             *)
(* ------------------------------------------------------------------------- *)

let RING_RELATION_MUL_DENOMINATOR = prove
 (`!(l:A ring) ds w n (c:num->A).
     ds IN ring_carrier l /\ w IN ring_carrier l /\
     (!i. i < n ==> c i IN ring_carrier l) /\
     ring_add l (ring_pow l w n)
       (ring_sum l {i | i < n}
          (\i. ring_mul l (c i) (ring_pow l w i))) = ring_0 l
     ==> ring_add l (ring_mul l ds (ring_pow l w n))
           (ring_sum l {i | i < n}
              (\i. ring_mul l (ring_mul l ds (c i)) (ring_pow l w i))) =
         ring_0 l`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\y:A. ring_mul l ds y` o
    check (fun th -> is_eq(concl th) && rand(concl th) = `ring_0 (l:A ring)`))
  THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_mul l ((c:num->A) i) (ring_pow l w i) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LDISTRIB; RING_POW; RING_SUM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!(l:A ring) a b c.
      ring_mul l (ring_mul l a b) c = ring_mul l a (ring_mul l b c)`) THEN
  ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Growth of j, and the slash operator on a product with a power of a form   *)
(* of level one.                                                             *)
(* ------------------------------------------------------------------------- *)

let JINV_NORM_LARGE = prove
 (`!R. ?y. !z. y <= Im z ==> R <= norm(klein_j z)`,
  GEN_TAC THEN X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC JINV_GROWTH THEN
  EXISTS_TAC `max c (abs R)` THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `&2 * pi * Im z` REAL_EXP_LE_X) THEN
  SUBGOAL_THEN `Im z <= pi * Im z` MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    MP_TAC PI_APPROX_32 THEN UNDISCH_TAC `abs R <= Im z` THEN
    REAL_ARITH_TAC;
    UNDISCH_TAC `abs R <= Im z` THEN REAL_ARITH_TAC]);;

let SLASH_MUL_INVARIANT_POW = prove
 (`!w k m A (g:complex->complex) f z.
     modular_slash (&k) A f z = f z
     ==> modular_slash (&(w + k * m)) A (\u. g u * f u pow m) z =
         modular_slash (&w) A g z * f z pow m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[SLASH_APPLY; COMPLEX_POW_ADD; COMPLEX_INV_MUL;
              COMPLEX_POW_MUL; COMPLEX_POW_INV; COMPLEX_POW_POW] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let LEVEL_ONE_SLASH_INVARIANT = prove
 (`!k f A z. modular_form k (group_carrier modular_group) f /\
  A IN group_carrier modular_group /\ z IN upper_halfplane
             ==> modular_slash (&k) A f z = f z`,
  REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
  MESON_TAC[]);;

let EISNORM_4_SQ_6_MODULAR_FORM = prove
 (`modular_form 14 (group_carrier modular_group)
  (\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u)`,
  MP_TAC(ISPECL
         [`8`; `6`; `group_carrier modular_group`; `\u. eisenstein_e 4 u pow
          2`; `eisenstein_e 6`]
    MODULAR_FORM_PRODUCT) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`4`; `group_carrier modular_group`; `eisenstein_e 4`; `2`]
           MODULAR_FORM_POW) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EISNORM_MODULAR_FORM THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic of the comparison at the cusps.                            *)
(* ------------------------------------------------------------------------- *)

let REAL_ENDGAME_ARITH = prove
 (`!(P:real) U V W D Q E C nj.
     &0 <= U /\ &0 <= D /\ &0 <= Q /\ &0 < nj /\
     P * (V * nj) * W <= C * Q /\ C * U <= E * nj
     ==> P * (U * ((V * D) * (W * D))) <= E * (Q * (D * D))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
  EXISTS_TAC `nj:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(C * Q) * (U * (D * D)):real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(P * (V * nj) * W) * (U * (D * D)):real` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(E * nj) * (Q * (D * D)):real` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(C * U) * (Q * (D * D)):real` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL]];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING]]);;

let REAL_CANCEL_COMMON_FACTOR = prove
 (`!(f:real) x t c y.
     &0 < f /\ (f * x) * t <= c * (f * y) ==> x * t <= c * y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
  EXISTS_TAC `f:real` THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC);;

let COMPLEX_POW_MUL_POW_2 = prove
 (`!(a:complex) x m M.
     (a * x pow m) pow (2 * M) = a pow (2 * M) * (x pow 2) pow (m * M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MULT_AC]);;

let NORM_SLASH_LE_ENDGAME = prove
 (`!(a:complex) b e4 e6 j dl c m M C e.
     e4 pow 3 = j * dl /\ e6 pow 2 = (j - c) * dl /\
     norm a pow (2 * M) *
     (norm j pow (m * M + 1) * norm(j - c) pow (m * M)) <=
     C * norm b pow (2 * M) /\
     &0 < e /\ &1 <= norm j /\ C < norm j /\
     C * norm e4 pow (m * M) <= e pow (2 * M) * norm j
     ==> norm(a * (e4 pow 2 * e6) pow m) <= e * norm(b * dl pow m)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `M = 0` THENL
   [DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; real_pow; REAL_POW_1;
                    REAL_MUL_LID; REAL_MUL_RID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN
  EXISTS_TAC `2 * M` THEN
  ASM_SIMP_TAC[MULT_EQ_0; ARITH_EQ; REAL_LE_MUL; REAL_LT_IMP_LE;
               NORM_POS_LE] THEN
  REWRITE_TAC[REAL_POW_MUL; GSYM COMPLEX_NORM_POW] THEN
  REWRITE_TAC[COMPLEX_POW_MUL_POW_2] THEN
  SUBGOAL_THEN
   `(e4 pow 2 * e6) pow 2 = e4 * ((j * dl) * ((j - c) * dl)):complex`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`e4 pow 3 = j * dl:complex`; `e6 pow 2 = (j - c) * dl:complex`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_POW_ADD; REAL_POW_1]) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_MUL;
              REAL_POW_2] THEN
  MATCH_MP_TAC REAL_ENDGAME_ARITH THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `norm(j:complex)`] THEN
  ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
  UNDISCH_TAC `&1 <= norm(j:complex)` THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The comparison at the cusps: X = E(g) / E(h) with                         *)
(* X^(2M) J^(mM+1) (J - 1728)^(mM) integral over C[1/J].                     *)
(* ------------------------------------------------------------------------- *)

let EVENTUALLY_NORM_SLASH_LE_OF_ISINTEGRAL_ADJOIN_JQ_INV_POW = prove
 (`!G w m M (g:complex->complex) (h:complex->complex) X A e.
     sl2_t IN G /\ modular_form w G g /\ modular_form w G h /\
     X IN ring_carrier(laurent_field complex_ring) /\
     ring_mul (laurent_field complex_ring) X
       (laurent_embed complex_ring (\k:1->num. qcoefficient (&1) h (k one))) =
     laurent_embed complex_ring (\k:1->num. qcoefficient (&1) g (k one)) /\
     integral_element
      (subring_generated (laurent_field complex_ring)
         (ring_inv (laurent_field complex_ring) (modular_jq complex_ring)
          INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
       laurent_field complex_ring) I
      (ring_mul (laurent_field complex_ring)
        (ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring) X (2 * M))
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) (m * M + 1)))
        (ring_pow (laurent_field complex_ring)
          (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
             (laurent_const complex_ring (Cx(&1728)))) (m * M))) /\
     A IN group_carrier modular_group /\ &0 < e
     ==> ?y. !z. z IN upper_halfplane /\ y <= Im z
                 ==> norm(modular_slash (&(w + 14 * m)) A (\u. g u *
                                       (eisenstein_e 4 u pow 2 *
                                        eisenstein_e 6 u) pow m)
                           z) <=
                     e *
                     norm(modular_slash (&(w + 12 * m)) A
                          (\u. h u * modular_discriminant u pow m) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_jq complex_ring IN ring_carrier(laurent_field complex_ring) /\
    (!a. laurent_const complex_ring a IN
         ring_carrier(laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[MODULAR_JQ; FIELD_COMPLEX_RING] THEN
    MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
    SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
     (ring_mul (laurent_field complex_ring)
       (ring_pow (laurent_field complex_ring) X (2 * M))
       (ring_pow (laurent_field complex_ring)
          (modular_jq complex_ring) (m * M + 1)))
     (ring_pow (laurent_field complex_ring)
       (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
          (laurent_const complex_ring (Cx(&1728)))) (m * M)) =
    ring_mul (laurent_field complex_ring)
     (ring_pow (laurent_field complex_ring) X (2 * M))
     (ring_mul (laurent_field complex_ring)
       (ring_pow (laurent_field complex_ring)
          (modular_jq complex_ring) (m * M + 1))
       (ring_pow (laurent_field complex_ring)
         (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
            (laurent_const complex_ring (Cx(&1728)))) (m * M)))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring)
         (modular_jq complex_ring) (m * M + 1))
      (ring_pow (laurent_field complex_ring)
        (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
           (laurent_const complex_ring (Cx(&1728)))) (m * M)) IN
    ring_carrier(laurent_field complex_ring) /\
    (!u. u IN upper_halfplane
         ==> ((\k:int. laurent_coeff complex_ring k
                (ring_mul (laurent_field complex_ring)
                  (ring_pow (laurent_field complex_ring)
                     (modular_jq complex_ring) (m * M + 1))
                  (ring_pow (laurent_field complex_ring)
                    (ring_sub (laurent_field complex_ring)
                       (modular_jq complex_ring)
                       (laurent_const complex_ring (Cx(&1728))))
                    (m * M))) *
                nome (&1) (Cx(real_of_int k) * u))
              family_sums
                  (klein_j u pow (m * M + 1) *
                   (klein_j u - Cx(&1728)) pow (m * M)))
              (:int))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB] THEN
    MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_SIMP_TAC[REAL_LT_01; RING_POW; RING_SUB] THEN CONJ_TAC THEN
    MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
    ASM_SIMP_TAC[REAL_LT_01; RING_SUB; HASSUM_JQ_COMPLEX_QPARAM] THEN
    MATCH_MP_TAC HASSUM_QPARAM_SUB_LAURENT THEN
    ASM_REWRITE_TAC[HASSUM_JQ_COMPLEX_QPARAM; HASSUM_QPARAM_LCONST_LAURENT];
    ALL_TAC] THEN
  ABBREV_TAC
   `ts = ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) (m * M + 1))
          (ring_pow (laurent_field complex_ring)
            (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
               (laurent_const complex_ring (Cx(&1728)))) (m * M))` THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    INTEGRAL_ELEMENT_SUBRING_GENERATED_RELATION) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `cc:num->mgd_lc` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`n:num`; `cc:num->mgd_lc`]
    QPARAM_BOUNDED_COMMON_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num`
   (X_CHOOSE_THEN `ph:num->complex->complex`
     (X_CHOOSE_THEN `bb:num->real` (LABEL_TAC "cb")))) THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field complex_ring) X (2 * M) IN
    ring_carrier(laurent_field complex_ring) /\
    ring_pow (laurent_field complex_ring) (modular_jq complex_ring) K IN
    ring_carrier(laurent_field complex_ring) /\
    (!u. u IN upper_halfplane
         ==> ((\k:int. laurent_coeff complex_ring k
                 (ring_pow (laurent_field complex_ring)
                    (modular_jq complex_ring) K) *
                 nome (&1) (Cx(real_of_int k) * u)) family_sums
                     (klein_j u pow K))
              (:int))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
    ASM_REWRITE_TAC[REAL_LT_01; HASSUM_JQ_COMPLEX_QPARAM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`;
    `ring_pow (laurent_field complex_ring) (modular_jq complex_ring) K`;
    `ring_mul (laurent_field complex_ring)
       (ring_pow (laurent_field complex_ring) X (2 * M)) ts`;
    `n:num`; `cc:num->mgd_lc`]
   RING_RELATION_MUL_DENOMINATOR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`G:mat2->bool`; `w:num`; `g:complex->complex`; `h:complex->complex`;
    `X:mgd_lc`; `ts:mgd_lc`;
    `\u. klein_j u pow (m * M + 1) * (klein_j u - Cx(&1728)) pow (m * M)`;
    `2 * M`; `n:num`;
    `ring_pow (laurent_field complex_ring) (modular_jq complex_ring) K`;
    `\u. klein_j u pow K`;
    `\i. ring_mul (laurent_field complex_ring)
           (ring_pow (laurent_field complex_ring)
              (modular_jq complex_ring) K) ((cc:num->mgd_lc) i)`;
    `ph:num->complex->complex`]
   QEXP_RELATION_FUNCTION_RELATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rel")] THEN
  MP_TAC(MATCH_MP MODULAR_FORM_MULT_BOUNDED
   (REWRITE_RULE[MODULAR_FORM_ALT]
     (REWRITE_RULE[ARITH] (SPEC `4` EISNORM_MODULAR_FORM)))) THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `B4:real`
   (X_CHOOSE_THEN `y1:real` (LABEL_TAC "y1"))) THEN
  ABBREV_TAC `C = &1 + sum {i | i < n} (\i. abs((bb:num->real) i))` THEN
  SUBGOAL_THEN `&1 <= C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[REAL_LE_ADDR] THEN
    MATCH_MP_TAC SUM_POS_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; REAL_ABS_POS];
    ALL_TAC] THEN
  X_CHOOSE_THEN `y2:real` (LABEL_TAC "y2") (SPEC
   `&1 + (C:real) +
    (C * abs(B4:real) pow (m * M)) / (e:real) pow (2 * M)`
   JINV_NORM_LARGE) THEN
  EXISTS_TAC `max (y1:real) y2` THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&1 <= norm(klein_j z) /\ C < norm(klein_j z) /\
    C * abs(B4:real) pow (m * M) <= norm(klein_j z) * e pow (2 * M)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "y2" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= ((C:real) * abs(B4:real) pow (m * M)) / (e:real) pow (2 * M)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [UNDISCH_TAC `&1 <= C` THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_ABS_POS]];
        MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ; REAL_POW_LT] THEN
    UNDISCH_TAC `&1 <= C` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear A z IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN `klein_j(fractional_linear A z) = klein_j z` ASSUME_TAC THENL
   [MATCH_MP_TAC KLEIN_J_FRACTIONAL_LINEAR THEN ASM_REWRITE_TAC[]; ALL_TAC]
   THEN
  SUBGOAL_THEN `&0 < norm(klein_j z)` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 <= norm(klein_j z)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(klein_j z = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM COMPLEX_NORM_NZ]; ALL_TAC] THEN
  REMOVE_THEN "rel" (MP_TAC o SPEC `fractional_linear A z`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`n:num`;
    `\i. (ph:num->complex->complex) i (fractional_linear A z) /
        klein_j z pow K`;
    `(g:complex->complex) (fractional_linear A z) pow (2 * M) *
     (klein_j z pow (m * M + 1) * (klein_j z - Cx(&1728)) pow (m * M))`;
    `(h:complex->complex) (fractional_linear A z) pow (2 * M)`]
   COMPLEX_HOMOGENEOUS_ROOT_NORM_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[COMPLEX_FIELD `((a:complex) / b) * c = inv b * (a * c)`;
             VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(k = Cx(&0)) /\ k * p + s = Cx(&0) ==> p + inv k * s = Cx(&0)`) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_EQ_0];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `norm((g:complex->complex) (fractional_linear A z) pow (2 * M) *
         (klein_j z pow (m * M + 1) * (klein_j z - Cx(&1728)) pow (m * M))) <=
    C * norm((h:complex->complex) (fractional_linear A z) pow (2 * M))`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] REAL_LE_TRANS)) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    EXPAND_TAC "C" THEN REWRITE_TAC[REAL_LE_LADD] THEN
    MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; REAL_LE_LDIV_EQ;
                 REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(bb:num->real) i * norm(klein_j z) pow K` THEN CONJ_TAC THENL
     [USE_THEN "cb" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `fractional_linear A z` o CONJUNCT2 o CONJUNCT2)
      THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE; REAL_ABS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:complex->complex) (fractional_linear A z) =
       automorphy_factor A z pow w * modular_slash (&w) A g z /\
    (h:complex->complex) (fractional_linear A z) =
        automorphy_factor A z pow w * modular_slash (&w) A h z /\
    &0 < (norm(automorphy_factor A z) pow w) pow (2 * M)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`A:mat2`; `z:complex`] AUTOMORPHY_FACTOR_NONZERO_MODULAR)
    THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(automorphy_factor A z pow w = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_POW_LT; COMPLEX_NORM_NZ] THEN
    REWRITE_TAC[SLASH_APPLY] THEN CONJ_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(x = Cx(&0)) ==> y = x * inv x * y`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ_ALT] REAL_CANCEL_COMMON_FACTOR) o
    REWRITE_RULE[COMPLEX_POW_MUL; COMPLEX_NORM_MUL; COMPLEX_NORM_POW;
                 REAL_POW_MUL]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`w:num`; `14`; `m:num`; `A:mat2`; `g:complex->complex`;
    `\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u`; `z:complex`]
   SLASH_MUL_INVARIANT_POW) THEN
  MP_TAC(ISPECL
   [`w:num`; `12`; `m:num`; `A:mat2`; `h:complex->complex`;
    `modular_discriminant`; `z:complex`]
   SLASH_MUL_INVARIANT_POW) THEN
  MP_TAC(ISPECL
   [`14`; `\u. eisenstein_e 4 u pow 2 *
    eisenstein_e 6 u`; `A:mat2`; `z:complex`]
   LEVEL_ONE_SLASH_INVARIANT) THEN
  MP_TAC(ISPECL [`12`; `modular_discriminant`; `A:mat2`; `z:complex`]
   LEVEL_ONE_SLASH_INVARIANT) THEN
  ASM_REWRITE_TAC[EISNORM_4_SQ_6_MODULAR_FORM; MODULAR_FORM_DELTA] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NORM_SLASH_LE_ENDGAME THEN
  MAP_EVERY EXISTS_TAC [`klein_j z`; `Cx(&1728)`; `M:num`; `C:real`] THEN
  ASM_SIMP_TAC[EISNORM_4_6_POW_JINV_DELTA] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(C:real) * abs(B4:real) pow (m * M)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [UNDISCH_TAC `&1 <= C` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `(x:real) <= b ==> x <= abs b`) THEN
    USE_THEN "y1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* q-expansions of powers, of functions equal on the upper half plane, and   *)
(* of -(E4^2 E6) = theta(J) Delta.                                           *)
(* ------------------------------------------------------------------------- *)

let QEXP1_POW = prove
 (`!(g:complex->complex) n. qexp1 g ==> qexp1 (\u. g u pow n)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[complex_pow] THENL
   [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`0`; `group_carrier modular_group`] THEN
    REWRITE_TAC[MODULAR_GROUP_TRANSLATION; MODULAR_FORM_CONST];
    MP_TAC(ISPECL [`g:complex->complex`;
                   `\u. (g:complex->complex) u pow n`] QEXP1_MUL) THEN
    ASM_SIMP_TAC[]]);;

let LAURENT_EMBED_QCOEFF_POW = prove
 (`!(g:complex->complex) n.
     qexp1 g
     ==> laurent_embed complex_ring
           (\k:1->num. qcoefficient (&1) (\u. g u pow n) (k one)) =
         ring_pow (laurent_field complex_ring)
           (laurent_embed complex_ring
            (\k:1->num. qcoefficient (&1) g (k one))) n`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[complex_pow; ring_pow] THENL
   [REWRITE_TAC[LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
    MP_TAC(MATCH_MP LAURENT_CONST_1 FIELD_COMPLEX_RING) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES];
    MP_TAC(ISPECL [`g:complex->complex`;
                   `\u. (g:complex->complex) u pow n`]
      QEXP1_LAURENT_SERIES_MUL) THEN
    ASM_SIMP_TAC[QEXP1_POW]]);;

let LAURENT_EMBED_QCOEFF_UHP_EQ = prove
 (`!(f:complex->complex) g.
     qexp1 f /\ (!z. z IN upper_halfplane ==> f z = g z)
     ==> laurent_embed complex_ring (\k:1->num. qcoefficient (&1) g (k one)) =
         laurent_embed complex_ring (\k:1->num. qcoefficient (&1) f (k one))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) (g:complex->complex) = qcoefficient (&1) f`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  UNDISCH_TAC `qexp1 (f:complex->complex)` THEN REWRITE_TAC[qexp1] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[]);;

let LAURENT_EMBED_QCOEFF_NONZERO = prove
 (`!(f:complex->complex).
     qexp1 f /\ ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
     ==>
     ~(laurent_embed complex_ring (\k:1->num. qcoefficient (&1) f (k one)) =
           ring_0 (laurent_field complex_ring))`,
  GEN_TAC THEN REWRITE_TAC[LAURENT_EMBED_QCOEFF_EQ_0; qexp1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\n:num. Cx(&0)`; `from 0`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0]);;

let LAURENT_CONST_NEG1_MUL = prove
 (`!x. x IN ring_carrier(laurent_field complex_ring)
       ==> ring_mul (laurent_field complex_ring)
             (laurent_const complex_ring (--Cx(&1))) x =
           ring_neg (laurent_field complex_ring) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING)) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `Cx(&1)` (MATCH_MP RING_HOMOMORPHISM_NEG th)) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_1; RING_MUL_LID]);;

let QEXP_NEG_EISNORM_4_SQ_6_THETA = prove
 (`qexp1 (\u. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) /\
   laurent_embed complex_ring
    (\k:1->num. qcoefficient (&1)
       (\u. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) (k one)) =
   ring_mul (laurent_field complex_ring)
    (laurent_theta complex_ring (modular_jq complex_ring))
    (laurent_embed complex_ring
     (\k:1->num. qcoefficient (&1) modular_discriminant (k one)))`,
  SUBGOAL_THEN
   `qexp1 (eisenstein_e 4) /\ qexp1 (eisenstein_e 6) /\
       qexp1 (\u:complex. --Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THENL
     [MAP_EVERY EXISTS_TAC [`4`; `group_carrier modular_group`] THEN
      REWRITE_TAC[MODULAR_GROUP_TRANSLATION] THEN
      MATCH_MP_TAC EISNORM_MODULAR_FORM THEN CONV_TAC NUM_REDUCE_CONV;
      MAP_EVERY EXISTS_TAC [`6`; `group_carrier modular_group`] THEN
      REWRITE_TAC[MODULAR_GROUP_TRANSLATION] THEN
      MATCH_MP_TAC EISNORM_MODULAR_FORM THEN CONV_TAC NUM_REDUCE_CONV;
      MAP_EVERY EXISTS_TAC [`0`; `group_carrier modular_group`] THEN
      REWRITE_TAC[MODULAR_GROUP_TRANSLATION; MODULAR_FORM_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (\u. eisenstein_e 4 u pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_POW THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\u. eisenstein_e 4 u pow 2`; `eisenstein_e 6`] QEXP1_MUL)
    THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\u:complex. --Cx(&1)`;
                   `\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u`] QEXP1_MUL)
                   THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\u:complex. --Cx(&1)`;
                 `\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u`]
    QEXP1_LAURENT_SERIES_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`\u. eisenstein_e 4 u pow 2`; `eisenstein_e 6`]
    QEXP1_LAURENT_SERIES_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`eisenstein_e 4`; `2`] LAURENT_EMBED_QCOEFF_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LAURENT_EMBED_QCOEFF_ADD_CONST; OMEGA_ROW_T2] THEN
  MATCH_MP_TAC LAURENT_CONST_NEG1_MUL THEN
  SIMP_TAC[RING_MUL; RING_POW; LAURENT_EMBED_QCOEFF_IN]);;

(* ------------------------------------------------------------------------- *)
(* The cusp form of weight 2m with q-expansion X theta(J)^m.                 *)
(* ------------------------------------------------------------------------- *)

let EXISTS_CUSP_FORM_QEXP_EQ_MUL_THETAL_POW_OF_ISINTEGRAL_QEXP_FIELD = prove
 (`!G m M X.
     G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
         sl2_t IN G /\
     X IN ring_carrier
           (laurent_base_change (rational_field,complex_ring) Cx
              (qexp_function_field_c rational_field G)) /\
     integral_element
      (subring_generated (laurent_field complex_ring)
         (modular_jq complex_ring INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
       laurent_field complex_ring) I
      (ring_mul (laurent_field complex_ring)
        (ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring) X 6)
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) (4 * m)))
        (ring_pow (laurent_field complex_ring)
          (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
             (laurent_const complex_ring (Cx(&1728)))) (3 * m))) /\
     integral_element
      (subring_generated (laurent_field complex_ring)
         (ring_inv (laurent_field complex_ring) (modular_jq complex_ring)
          INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
       laurent_field complex_ring) I
      (ring_mul (laurent_field complex_ring)
        (ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring) X (2 * M))
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) (m * M + 1)))
        (ring_pow (laurent_field complex_ring)
          (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
             (laurent_const complex_ring (Cx(&1728)))) (m * M)))
     ==> ?f. cusp_form (2 * m) G f /\
             laurent_embed complex_ring
                 (\k:1->num. qcoefficient (&1) f (k one)) =
             ring_mul (laurent_field complex_ring) X
               (ring_pow (laurent_field complex_ring)
                  (laurent_theta complex_ring (modular_jq complex_ring)) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`G:mat2->bool`; `X:mgd_lc`]
    EXISTS_MODULAR_FORM_MUL_QEXPANSION_EQ_OF_MEM_LBC_QEXP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `f2:complex->complex` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `X IN ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `X IN ring_carrier
           (laurent_base_change (rational_field,complex_ring) Cx
              (qexp_function_field_c rational_field G))` THEN
    SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                  COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                  CX_NEG; CX_ADD; CX_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `G SUBSET group_carrier modular_group` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`modular_group`; `G:mat2->bool`] SUBGROUP_OF_IMP_SUBSET)
    THEN
    ASM_REWRITE_TAC[SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
           ==> modular_slash (&14) A
               (\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u) z =
               eisenstein_e 4 z pow 2 * eisenstein_e 6 z) /\
    (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
     ==> modular_slash (&12) A modular_discriminant z =
         modular_discriminant z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`14`; `\u. eisenstein_e 4 u pow 2 *
        eisenstein_e 6 u`; `A:mat2`; `z:complex`]
       LEVEL_ONE_SLASH_INVARIANT);
      MP_TAC(ISPECL [`12`; `modular_discriminant`; `A:mat2`; `z:complex`]
       LEVEL_ONE_SLASH_INVARIANT)] THEN
    ASM_REWRITE_TAC[EISNORM_4_SQ_6_MODULAR_FORM; MODULAR_FORM_DELTA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!A z. A IN G /\ z IN upper_halfplane ==> modular_slash (&w) A f1 z = f1 z)
       /\
    (!A z. A IN G /\ z IN upper_halfplane ==> modular_slash (&w) A f2 z = f2 z)
        /\
    f1 holomorphic_on upper_halfplane /\ f2 holomorphic_on upper_halfplane /\
    eisenstein_e 4 holomorphic_on upper_halfplane /\
        eisenstein_e 6 holomorphic_on upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[ARITH] (SPEC `4` EISNORM_MODULAR_FORM)) THEN
    MP_TAC(REWRITE_RULE[ARITH] (SPEC `6` EISNORM_MODULAR_FORM)) THEN
    MAP_EVERY UNDISCH_TAC
     [`modular_form w G (f1:complex->complex)`;
      `modular_form w G (f2:complex->complex)`] THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:mat2->bool`; `w + 14 * m`; `w + 12 * m`; `2 * m`;
    `\u. (f1:complex->complex) u *
         (eisenstein_e 4 u pow 2 * eisenstein_e 6 u) pow m`;
    `\u. (f2:complex->complex) u * modular_discriminant u pow m`]
   EXISTS_CUSP_FORM_MUL_EQ_OF_FORALL_ANALYTIC_ORDER_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      REWRITE_TAC[HOLOMORPHIC_ON_MODULAR_DISCRIMINANT; ETA_AX];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
       [UNDISCH_TAC `G SUBSET group_carrier modular_group` THEN
        REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`w:num`; `14`; `m:num`; `A:mat2`; `f1:complex->complex`;
        `\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u`; `z:complex`]
       SLASH_MUL_INVARIANT_POW) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
       [UNDISCH_TAC `G SUBSET group_carrier modular_group` THEN
        REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`w:num`; `12`; `m:num`; `A:mat2`; `f2:complex->complex`;
        `modular_discriminant`; `z:complex`]
       SLASH_MUL_INVARIANT_POW) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `~(!z. z IN upper_halfplane ==> (f2:complex->complex) z = Cx(&0))` THEN
      REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0;
                  MODULAR_DISCRIMINANT_NONZERO];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC ANALYTIC_ORDER_LE_OF_ISINTEGRAL_ADJOIN_JQ_POW THEN
      MAP_EVERY EXISTS_TAC [`G:mat2->bool`; `w:num`; `X:mgd_lc`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`A:mat2`; `e:real`] THEN STRIP_TAC THEN
      MATCH_MP_TAC
        EVENTUALLY_NORM_SLASH_LE_OF_ISINTEGRAL_ADJOIN_JQ_INV_POW THEN
      MAP_EVERY EXISTS_TAC [`G:mat2->bool`; `M:num`; `X:mgd_lc`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fq"))) THEN
  EXISTS_TAC `\z. (--Cx(&1)) pow m * (f:complex->complex) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_CMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (f:complex->complex) /\ qexp1 (f1:complex->complex) /\
    qexp1 (f2:complex->complex) /\ qexp1 modular_discriminant`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THENL
     [MAP_EVERY EXISTS_TAC [`2 * m`; `G:mat2->bool`] THEN
      ASM_SIMP_TAC[MAT2_TPOW_1; CUSP_FORM_IMP_MODULAR_FORM];
      MAP_EVERY EXISTS_TAC [`w:num`; `G:mat2->bool`] THEN
      ASM_REWRITE_TAC[MAT2_TPOW_1];
      MAP_EVERY EXISTS_TAC [`w:num`; `G:mat2->bool`] THEN
      ASM_REWRITE_TAC[MAT2_TPOW_1];
      MAP_EVERY EXISTS_TAC [`12`; `group_carrier modular_group`] THEN
      REWRITE_TAC[MODULAR_GROUP_TRANSLATION; MODULAR_FORM_DELTA]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (\u. modular_discriminant u pow m) /\
    qexp1 (\u. (--Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) pow m)
        /\
    qexp1 (\z. (--Cx(&1)) pow m * (f:complex->complex) z)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_POW THEN ASM_REWRITE_TAC[ETA_AX];
      MP_TAC(ISPECL
       [`\u. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)`; `m:num`]
       QEXP1_POW) THEN
      REWRITE_TAC[QEXP_NEG_EISNORM_4_SQ_6_THETA];
      MP_TAC(ISPECL [`(--Cx(&1)) pow m`; `f:complex->complex`]
        QEXP1_CMUL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (\u. (f2:complex->complex) u * modular_discriminant u pow m) /\
    qexp1 (\u. (f1:complex->complex) u *
               (--Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) pow m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`f2:complex->complex`; `\u. modular_discriminant u pow m`]
        QEXP1_MUL);
      MP_TAC(ISPECL
       [`f1:complex->complex`;
        `\u. (--Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) pow m`]
       QEXP1_MUL)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> (f1:complex->complex) z *
            (--Cx(&1) * (eisenstein_e 4 z pow 2 * eisenstein_e 6 z)) pow m =
            ((--Cx(&1)) pow m * (f:complex->complex) z) *
            ((f2:complex->complex) z * modular_discriminant z pow m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "fq" (MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_domain(laurent_field complex_ring) /\
    laurent_theta complex_ring (modular_jq complex_ring) IN
    ring_carrier(laurent_field complex_ring) /\
    ~(laurent_embed complex_ring
      (\k:1->num. qcoefficient (&1) modular_discriminant (k one)) =
      ring_0 (laurent_field complex_ring)) /\
    ~(laurent_embed complex_ring
        (\k:1->num. qcoefficient (&1) (f2:complex->complex) (k one)) =
      ring_0 (laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD; FIELD_COMPLEX_RING;
             LAURENT_THETA; MODULAR_JQ] THEN
    CONJ_TAC THEN MATCH_MP_TAC LAURENT_EMBED_QCOEFF_NONZERO THEN
    ASM_REWRITE_TAC[MODULAR_DISCRIMINANT_NONZERO] THEN
    DISCH_THEN(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_field complex_ring`;
    `ring_mul (laurent_field complex_ring)
      (laurent_embed complex_ring
        (\k:1->num. qcoefficient (&1) (f2:complex->complex) (k one)))
      (ring_pow (laurent_field complex_ring)
        (laurent_embed complex_ring
          (\k:1->num. qcoefficient (&1) modular_discriminant (k one))) m)`]
          THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; LAURENT_EMBED_QCOEFF_IN;
               INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_mul (laurent_field complex_ring)
     (laurent_embed complex_ring
       (\k:1->num. qcoefficient (&1) (f1:complex->complex) (k one)))
     (ring_pow (laurent_field complex_ring)
       (ring_mul (laurent_field complex_ring)
         (laurent_theta complex_ring (modular_jq complex_ring))
         (laurent_embed complex_ring
           (\k:1->num. qcoefficient (&1) modular_discriminant (k one)))) m)`
           THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\u. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)`; `m:num`]
     LAURENT_EMBED_QCOEFF_POW) THEN
    MP_TAC(ISPECL
     [`f1:complex->complex`;
      `\u. (--Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) pow m`]
     QEXP1_LAURENT_SERIES_MUL) THEN
    MP_TAC(ISPECL
     [`\u. (f1:complex->complex) u *
           (--Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)) pow m`;
      `\u. ((--Cx(&1)) pow m * (f:complex->complex) u) *
           ((f2:complex->complex) u * modular_discriminant u pow m)`]
     LAURENT_EMBED_QCOEFF_UHP_EQ) THEN
    MP_TAC(ISPECL
     [`\z. (--Cx(&1)) pow m * (f:complex->complex) z`;
      `\u. (f2:complex->complex) u * modular_discriminant u pow m`]
     QEXP1_LAURENT_SERIES_MUL) THEN
    MP_TAC(ISPECL [`f2:complex->complex`; `\u. modular_discriminant u pow m`]
     QEXP1_LAURENT_SERIES_MUL) THEN
    MP_TAC(ISPECL [`modular_discriminant`; `m:num`] LAURENT_EMBED_QCOEFF_POW)
    THEN
    ASM_REWRITE_TAC[QEXP_NEG_EISNORM_4_SQ_6_THETA] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ASM_SIMP_TAC[RING_MUL_POW; LAURENT_EMBED_QCOEFF_IN] THEN
    UNDISCH_THEN
     `ring_mul (laurent_field complex_ring) X
       (laurent_embed complex_ring
         (\k:1->num. qcoefficient (&1) (f2:complex->complex) (k one))) =
      laurent_embed complex_ring
       (\k:1->num. qcoefficient (&1) (f1:complex->complex) (k one))`
     (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE
     `!(l:A ring) a b c d.
        ring_mul l (ring_mul l a b) (ring_mul l c d) =
        ring_mul l (ring_mul l a c) (ring_mul l b d)`) THEN
    ASM_SIMP_TAC[RING_POW; LAURENT_EMBED_QCOEFF_IN]]);;

remove_type_abbrev "mgd_lc";;
the_interface := mg_diff_orders_saved_interface;;
type_invention_error := mg_diff_orders_saved_tie;;
