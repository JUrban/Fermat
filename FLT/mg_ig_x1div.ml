(* ========================================================================= *)
(* Divisibility of the orders of j and j - 1728 at a place of the field of   *)
(* the level M where a form does not vanish.                                 *)
(*                                                                           *)
(* Let k be any field, F the field of q-expansions of Gamma_1(M) inside      *)
(* k((t)), g a form of weight wt on Gamma_1(M) with an integral q-expansion  *)
(* whose image x in k((t)) is not 0, and D the image of the q-expansion of   *)
(* Delta. At a place w of F where D^wt / x^12 has order 0,                   *)
(*   3 divides wt ord_w(j)  and  2 divides wt ord_w(j - 1728)                *)
(* (THREE_DVD_MUL_ORD_AND_TWO_DVD_MUL_ORD_SUB_X1). For j D = E4^3 and        *)
(* (j - 1728) D = E6^2 over every field (MODULAR_JQ_MUL_DELTA,               *)
(* MODULAR_JQ_SUB_1728_MUL_DELTA: c4, c6 and the discriminant of the Tate    *)
(* curve), so that j^wt D^wt / x^12 is the cube of E4^wt / x^4 and           *)
(* (j - 1728)^wt D^wt / x^12 the square of E6^wt / x^6, both in F.           *)
(*                                                                           *)
(* General lemmas (first section): an integral q-expansion is unique; the    *)
(* image of the q-expansion of Delta does not depend on the series chosen    *)
(* and is not 0; ratios of forms of one weight lie in F; j - c is not 0.     *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

let mg_ig_x1div_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_x1base.ml";;
type_invention_error := false;;
needs "FLT/mg_tate_weber.ml";;
type_invention_error := mg_ig_x1div_saved_tie;;

let mg_ig_x1div_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Integral q-expansions and their images.                                   *)
(* ------------------------------------------------------------------------- *)

(* The integral q-expansion of a function is unique.                         *)
let IS_INTEGRAL_QEXP_UNIQUE = prove
 (`!f (p:(1->num)->int) (q:(1->num)->int).
        is_integral_qexp f p /\ is_integral_qexp f q ==> p = q`,
  REWRITE_TAC[IS_INTEGRAL_QEXP] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
  SUBGOAL_THEN `m = (\i:1. (m:1->num) one)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]; ALL_TAC] THEN
  REWRITE_TAC[int_eq; GSYM CX_INJ] THEN ASM_MESON_TAC[]);;

(* The image of any integral q-expansion of Delta is the image of the        *)
(* series X * etaunit.                                                       *)
let INT_SERIES_C_DELTA_ANY = prove
 (`!(k:A ring) (pd:(1->num)->int).
        is_integral_qexp modular_discriminant pd
        ==> int_series_c k pd =
            laurent_ofint k
             (ring_mul (powser_ring integer_ring {0:num})
                (poly_var integer_ring 0) modular_etaunit)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_SERIES_C_DELTA_OFINT] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC IS_INTEGRAL_QEXP_UNIQUE THEN
  EXISTS_TAC `modular_discriminant` THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_MF_DELTA_ETAUNIT]);;

(* It is not 0 over any field.                                               *)
let INT_SERIES_C_DELTA_NONZERO = prove
 (`!(k:A ring) (pd:(1->num)->int).
        field k /\ is_integral_qexp modular_discriminant pd
        ==> ~(int_series_c k pd = ring_0 (laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INT_SERIES_C_DELTA_ANY; LAURENT_OFINT_DELTA_NONZERO]);;

(* j Delta = E4^3 over every field.                                          *)
let MODULAR_JQ_MUL_DELTA = prove
 (`!(k:A ring) (pd:(1->num)->int) (e4:(1->num)->int).
        field k /\ is_integral_qexp modular_discriminant pd /\
        is_integral_qexp (eisenstein_e 4) e4
        ==> ring_mul (laurent_field k) (modular_jq k) (int_series_c k pd) =
            ring_pow (laurent_field k) (int_series_c k e4) 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `e4 = (\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IS_INTEGRAL_QEXP_UNIQUE THEN EXISTS_TAC `eisenstein_e 4` THEN
    ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_EISNORM_4_EISEN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_SERIES_C_DELTA_ANY] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_JQ_MUL_DELTA_OFINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[laurent_ofint; INT_SERIES_C]);;

(* From j d = a^3 and 1728 d = a^3 - (-b)^2: (j - 1728) d = b^2.             *)
let RING_SUB_1728_MUL_LEMMA = prove
 (`!r (j:A) d a b.
        j IN ring_carrier r /\ d IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_mul r j d = ring_pow r a 3 /\
        ring_mul r (ring_of_num r 1728) d =
        ring_sub r (ring_pow r a 3) (ring_pow r (ring_neg r b) 2)
        ==> ring_mul r (ring_sub r j (ring_of_num r 1728)) d =
            ring_pow r b 2`,
  RING_TAC);;

(* (j - 1728) Delta = E6^2 over every field: the relation between c4, c6     *)
(* and the discriminant of the Tate curve.                                   *)
let MODULAR_JQ_SUB_1728_MUL_DELTA = prove
 (`!(k:A ring) (pd:(1->num)->int) (e6:(1->num)->int).
        field k /\ is_integral_qexp modular_discriminant pd /\
        is_integral_qexp (eisenstein_e 6) e6
        ==> ring_mul (laurent_field k)
              (ring_sub (laurent_field k) (modular_jq k)
                 (laurent_const k (ring_of_num k 1728)))
              (int_series_c k pd) =
            ring_pow (laurent_field k) (int_series_c k e6) 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `e6 = (\m:1->num. modular_eisen6 (\i. if i = 0 then m one else 0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IS_INTEGRAL_QEXP_UNIQUE THEN EXISTS_TAC `eisenstein_e 6` THEN
    ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_EISNORM_6];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `pd:(1->num)->int`;
    `\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0)`]
   MODULAR_JQ_MUL_DELTA) THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_EISNORM_4_EISEN] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_TATELAURENT_C4_C6_INT_SERIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_TATELAURENT_DISC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP INT_SERIES_C_DELTA_ANY th)]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `ring_1 (laurent_field (k:A ring))`;
    `ring_0 (laurent_field (k:A ring))`;
    `ring_0 (laurent_field (k:A ring))`;
    `laurent_ofint (k:A ring) modular_tatea4`;
    `laurent_ofint (k:A ring) modular_tatea6`] EC_C_RELATION) THEN
  REWRITE_TAC[GSYM modular_tatelaurent; RING_0; RING_1] THEN
  ASM_SIMP_TAC[LAURENT_OFINT_COEFF] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o CONJUNCT1) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC RING_SUB_1728_MUL_LEMMA THEN
  EXISTS_TAC
   `int_series_c (k:A ring)
     (\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0))` THEN
  ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD; MODULAR_JQ]);;

(* The constants lie in the field of the level M.                            *)
let X1_FIELD_CONST = prove
 (`!(k:A ring) M c.
        field k /\ c IN ring_carrier k
        ==> laurent_const k c IN ring_carrier (x1_function_field_c k M)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x1_function_field_c] THEN
  MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                RING_HOMOMORPHISM_IN_CARRIER]);;

(* The field of the level M lies in k((t)).                                  *)
let X1_FIELD_CARRIER_SUBSET = prove
 (`!(k:A ring) M.
        ring_carrier (x1_function_field_c k M) SUBSET
        ring_carrier (laurent_field k)`,
  REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C] THEN
  SMT_TAC[SUBRING_SUBFIELD_GENERATED; subring_of]);;

(* A ratio of two forms of one weight on Gamma_1(M) with integral            *)
(* q-expansions lies in the field of the level M.                            *)
let X1_FIELD_RATIO = prove
 (`!(k:A ring) M w f g (pf:(1->num)->int) (pg:(1->num)->int).
        field k /\
        modular_form w (congruence_subgroup_1 M) f /\
            modular_form w (congruence_subgroup_1 M) g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\
        ~(int_series_c k pg = ring_0 (laurent_field k))
        ==> ring_div (laurent_field k) (int_series_c k pf)
                                       (int_series_c k pg) IN
            ring_carrier (x1_function_field_c k M)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x1_function_field_c] THEN
  MATCH_MP_TAC INT_FORM_RATIOS_C_SUBSET_QEXP_FIELD THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
  MAP_EVERY EXISTS_TAC
   [`w:num`; `f:complex->complex`; `g:complex->complex`] THEN
  ASM_REWRITE_TAC[]);;

(* The same for powers of two forms: f^m / g^n when m wt(f) = n wt(g).       *)
let X1_FIELD_POW_RATIO = prove
 (`!(k:A ring) M a b f g (pf:(1->num)->int) (pg:(1->num)->int) m n.
        field k /\
        modular_form a (congruence_subgroup_1 M) f /\ is_integral_qexp f pf /\
        modular_form b (congruence_subgroup_1 M) g /\ is_integral_qexp g pg /\
        m * a = n * b /\
        ~(int_series_c k pg = ring_0 (laurent_field k))
        ==> ring_div (laurent_field k)
              (ring_pow (laurent_field k) (int_series_c k pf) m)
              (ring_pow (laurent_field k) (int_series_c k pg) n) IN
            ring_carrier (x1_function_field_c k M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  ASM_SIMP_TAC[GSYM INT_SERIES_C_POW] THEN
  MATCH_MP_TAC X1_FIELD_RATIO THEN
  MAP_EVERY EXISTS_TAC
   [`m * a:num`; `\z:complex. (f:complex->complex) z pow m`;
    `\z:complex. (g:complex->complex) z pow n`] THEN
  MP_TAC(ISPECL [`M:num`; `a:num`; `f:complex->complex`;
                 `pf:(1->num)->int`; `m:num`] INT_FORM_POW_GAMMA1) THEN
  MP_TAC(ISPECL [`M:num`; `b:num`; `g:complex->complex`;
                 `pg:(1->num)->int`; `n:num`] INT_FORM_POW_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `int_series_c (k:A ring)
      (ring_pow (powser_ring integer_ring (:1)) pg n) =
    ring_0 (laurent_field k)` THEN
  ASM_SIMP_TAC[INT_SERIES_C_POW; FIELD_POW_EQ_0;
               INT_SERIES_C_IN_LAURENT_FIELD]);;

(* Delta as a form of weight 12 on Gamma_1(M).                               *)
let MF_DELTA_MODULAR_FORM_GAMMA1 = prove
 (`!M. modular_form 12 (congruence_subgroup_1 M) modular_discriminant`,
  GEN_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT] THEN
  MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
  EXISTS_TAC `group_carrier modular_group` THEN
  REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GSYM MODULAR_FORM_ALT] THEN
  SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; DELTA_CUSP_FORM]);;

(* In a field, from c d = a^n: (a^wt / g^m)^n = c^wt (d^wt / g^(m n)).       *)
let FIELD_RATIO_POW_EQ = prove
 (`!r (a:A) g c d n m wt.
        field r /\ a IN ring_carrier r /\ g IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_mul r c d = ring_pow r a n
        ==> ring_pow r (ring_div r (ring_pow r a wt) (ring_pow r g m)) n =
            ring_mul r (ring_pow r c wt)
                       (ring_div r (ring_pow r d wt) (ring_pow r g (m * n)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_INV; RING_INV_POW;
               RING_POW_POW] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_INV] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_POW; RING_POW] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The divisibility: if c D = E^n in k((t)) for an element c of the field    *)
(* of the level M and the image E of a form of weight v, v n = 12, then n    *)
(* divides wt ord_w(c) at every place w where D^wt / x^12 has order 0.       *)
(* ------------------------------------------------------------------------- *)

let X1_ORD_ROOT_LEMMA = prove
 (`!(kf:C ring) M wt (gf:complex->complex) (pg:(1->num)->int)
    (pd:(1->num)->int) w c (ef:complex->complex) (e:(1->num)->int) v n.
     field kf /\
     modular_form wt (congruence_subgroup_1 M) gf /\ is_integral_qexp gf pg /\
     ~(int_series_c kf pg = ring_0 (laurent_field kf)) /\
     is_integral_qexp modular_discriminant pd /\
     curve_place (kf,x1_function_field_c kf M) (laurent_const kf) w /\
     curve_ord (x1_function_field_c kf M) w
       (ring_div (laurent_field kf)
          (ring_pow (laurent_field kf) (int_series_c kf pd) wt)
          (ring_pow (laurent_field kf) (int_series_c kf pg) 12)) = &0 /\
     c IN ring_carrier(x1_function_field_c kf M) /\
     modular_form v (congruence_subgroup_1 M) ef /\ is_integral_qexp ef e /\
     v * n = 12 /\
     ring_mul (laurent_field kf) c (int_series_c kf pd) =
     ring_pow (laurent_field kf) (int_series_c kf e) n
     ==> &n divides &wt * curve_ord (x1_function_field_c kf M) w c`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk mg qg nz qd pl ot cc me qe vn id" THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "fl" o el 1 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `int_series_c (kf:C ring) pg IN ring_carrier(laurent_field kf) /\
    int_series_c kf pd IN ring_carrier(laurent_field kf) /\
    int_series_c kf e IN ring_carrier(laurent_field kf) /\
    c IN ring_carrier(laurent_field kf)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD] THEN
    ASM_MESON_TAC[X1_FIELD_CARRIER_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_CASES_TAC `c = ring_0 (laurent_field (kf:C ring))` THENL
   [MP_TAC(ISPECL [`x1_function_field_c (kf:C ring) M`;
                   `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
      CURVE_ORD_0) THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_DIVIDES_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `x = ring_div (laurent_field (kf:C ring))
          (ring_pow (laurent_field kf) (int_series_c kf e) wt)
          (ring_pow (laurent_field kf) (int_series_c kf pg) v)` THEN
  ABBREV_TAC
   `t = ring_div (laurent_field (kf:C ring))
          (ring_pow (laurent_field kf) (int_series_c kf pd) wt)
          (ring_pow (laurent_field kf) (int_series_c kf pg) 12)` THEN
  SUBGOAL_THEN
   `x IN ring_carrier(x1_function_field_c (kf:C ring) M) /\
    t IN ring_carrier(x1_function_field_c kf M) /\
    ~(t = ring_0 (laurent_field kf))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x"; "t"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC X1_FIELD_POW_RATIO THEN
      MAP_EVERY EXISTS_TAC
       [`v:num`; `wt:num`; `ef:complex->complex`; `gf:complex->complex`] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC X1_FIELD_POW_RATIO THEN
      MAP_EVERY EXISTS_TAC
       [`12`; `wt:num`; `modular_discriminant`; `gf:complex->complex`] THEN
      ASM_REWRITE_TAC[MF_DELTA_MODULAR_FORM_GAMMA1] THEN ARITH_TAC;
      ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; FIELD_POW_EQ_0;
                   INT_SERIES_C_DELTA_NONZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field (kf:C ring)) x n =
    ring_mul (laurent_field kf) (ring_pow (laurent_field kf) c wt) t`
  (LABEL_TAC "xn") THENL
   [MP_TAC(ISPECL
     [`laurent_field (kf:C ring)`; `int_series_c (kf:C ring) e`;
      `int_series_c (kf:C ring) pg`;
      `c:((1->num)->C)#((1->num)->C)->bool`;
      `int_series_c (kf:C ring) pd`; `n:num`; `v:num`; `wt:num`]
     FIELD_RATIO_POW_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x1_function_field_c (kf:C ring) M) w
      (ring_pow (laurent_field kf) x n) =
    &n * curve_ord (x1_function_field_c kf M) w x /\
    curve_ord (x1_function_field_c kf M) w
      (ring_pow (laurent_field kf) c wt) =
    &wt * curve_ord (x1_function_field_c kf M) w c`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
        `laurent_const (kf:C ring)`;
        `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
        `x:((1->num)->C)#((1->num)->C)->bool`; `n:num`] CURVE_ORD_POW);
      MP_TAC(ISPECL
       [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
        `laurent_const (kf:C ring)`;
        `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
        `c:((1->num)->C)#((1->num)->C)->bool`; `wt:num`] CURVE_ORD_POW)] THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`;
    `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
    `ring_pow (laurent_field (kf:C ring)) c wt`;
    `t:((1->num)->C)#((1->num)->C)->bool`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[X1_FIELD_OPS] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0] THEN
    MP_TAC(ISPECL [`x1_function_field_c (kf:C ring) M`;
                   `c:((1->num)->C)#((1->num)->C)->bool`; `wt:num`]
      RING_POW) THEN
    ASM_REWRITE_TAC[X1_FIELD_OPS];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  REWRITE_TAC[int_divides; INT_ADD_RID] THEN DISCH_TAC THEN
  EXISTS_TAC `curve_ord (x1_function_field_c (kf:C ring) M) w x` THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let THREE_DVD_MUL_ORD_AND_TWO_DVD_MUL_ORD_SUB_X1 = prove
 (`!(kf:C ring) M wt (gf:complex->complex) (pg:(1->num)->int)
    (pd:(1->num)->int) w.
     field kf /\ ~(M = 0) /\
     modular_jq kf IN ring_carrier(x1_function_field_c kf M) /\
     modular_form wt (congruence_subgroup_1 M) gf /\ is_integral_qexp gf pg /\
     ~(int_series_c kf pg = ring_0 (laurent_field kf)) /\
     is_integral_qexp modular_discriminant pd /\
     curve_place (kf,x1_function_field_c kf M) (laurent_const kf) w /\
     curve_ord (x1_function_field_c kf M) w
       (ring_div (laurent_field kf)
          (ring_pow (laurent_field kf) (int_series_c kf pd) wt)
          (ring_pow (laurent_field kf) (int_series_c kf pg) 12)) = &0
     ==> &3 divides
         &wt * curve_ord (x1_function_field_c kf M) w (modular_jq kf) /\
         &2 divides
         &wt * curve_ord (x1_function_field_c kf M) w
                 (ring_sub (laurent_field kf) (modular_jq kf)
                    (laurent_const kf (ring_of_num kf 1728)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (laurent_field kf) (modular_jq kf)
      (laurent_const kf (ring_of_num kf 1728)) IN
    ring_carrier(x1_function_field_c (kf:C ring) M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`x1_function_field_c (kf:C ring) M`; `modular_jq (kf:C ring)`;
      `laurent_const (kf:C ring) (ring_of_num kf 1728)`] RING_SUB) THEN
    REWRITE_TAC[X1_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[X1_FIELD_CONST; RING_OF_NUM];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC X1_ORD_ROOT_LEMMA THENL
   [MAP_EVERY EXISTS_TAC
     [`gf:complex->complex`; `pg:(1->num)->int`; `pd:(1->num)->int`;
      `eisenstein_e 4`;
      `\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0)`; `4`];
    MAP_EVERY EXISTS_TAC
     [`gf:complex->complex`; `pg:(1->num)->int`; `pd:(1->num)->int`;
      `eisenstein_e 6`;
      `\m:1->num. modular_eisen6 (\i. if i = 0 then m one else 0)`; `6`]] THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_EISNORM_4_EISEN;
                  IS_INTEGRAL_QEXP_EISNORM_6] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[EISNORM_MODULAR_FORM_GAMMA1; ARITH; MODULAR_JQ_MUL_DELTA;
               MODULAR_JQ_SUB_1728_MUL_DELTA;
               IS_INTEGRAL_QEXP_EISNORM_4_EISEN; IS_INTEGRAL_QEXP_EISNORM_6]);;

the_interface := mg_ig_x1div_saved_interface;;
type_invention_error := mg_ig_x1div_saved_tie;;
