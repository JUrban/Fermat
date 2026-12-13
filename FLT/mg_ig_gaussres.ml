(* ========================================================================= *)
(* The residue field of the Gauss valuation of a field of q-expansions over  *)
(* Q(zeta_p) is the field of q-expansions over the residue field.            *)
(*                                                                           *)
(* Setting (cyclotomic_dvr_setting): lz = Q(zt) for a primitive p-th root of *)
(* unity zt, wa a discrete valuation ring of lz with p among its nonunits,   *)
(* (kf,pr) a residue map of wa. For a subgroup G of SL2(Z) that contains     *)
(* the translation T, fq = qexp_function_field_c rational_field G and fb     *)
(* its base change to lz (which is qexp_function_field_c lz G), the Gauss    *)
(* ring of fb consists of the z with z y = x for power series x, y over wa,  *)
(* y with a unit coefficient, and the residue of z is the quotient of the    *)
(* coefficientwise images of x and y in kf((t)).                             *)
(*                                                                           *)
(* Main theorems. GAUSS_REDUCTION_MEM_QEXP_FUNCTION_FIELD_C: every residue   *)
(* lies in qexp_function_field_c kf G, at every level (no condition ties p   *)
(* to G). GAUSS_REDUCTION_SURJECTIVE_QEXP_FUNCTION_FIELD_C: when pr is onto  *)
(* kf, every element of qexp_function_field_c kf G is such a residue.        *)
(* GAUSS_REDUCTION_MEM_X1_LEVEL and GAUSS_REDUCTION_MEM_X1_OF_X1: the same   *)
(* for Gamma_1(L).                                                           *)
(*                                                                           *)
(* The proof. Every element of fq is a ratio of forms with integral          *)
(* q-expansions (MEM_QEXP_FIELD_RAT_IFF_MEM_INT_FORM_RATIOS); after removal  *)
(* of the common power of p from the two expansions (INT_SERIES_CONTENT,     *)
(* INT_FORM_RATIO_NORMAL) its image in fb is in the Gauss ring only if the   *)
(* denominator is not 0 modulo p, and then its residue is the ratio of the   *)
(* reduced expansions (INT_RATIO_GAUSS_PRESENTATION,                         *)
(* INT_FORM_RATIO_GAUSS_RESIDUE). The field fb is spanned over fq by the     *)
(* powers t^i, i < p - 1, of t = 1 - zt, and t^(p-1) = p e with e a unit of  *)
(* wa (CYCLOTOMIC_DVR_SETTING_EISENSTEIN, _SPAN): so every element of the    *)
(* Gauss ring of fb is the image of an element of fq plus a multiple of t    *)
(* (VALUATION_EISENSTEIN_EXTENSION), and its residue is that of the element  *)
(* of fq.                                                                    *)
(*                                                                           *)
(* Section 1 holds general lemmas. The texts are read under prioritize_num   *)
(* with type_invention_error on; the interface is restored at the end.       *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 25 theorems of this file are kept.  *)

let mg_ig_gaussres_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_zb.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_basechangesum.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_ffk_joins.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_gamma0unitsfaith.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
type_invention_error := mg_ig_gaussres_saved_tie;;

let mg_ig_gaussres_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* Folds the abbreviations of the assumption list (equations t = v with v a  *)
(* variable) in the goal.                                                    *)
let IG_GAUSSRES_FOLD_TAC : tactic = fun (asl,w) ->
  let ok th =
    let c = concl th in
    is_eq c && is_var(rand c) && not(is_var(lhand c)) in
  REWRITE_TAC (filter ok (map snd asl)) (asl,w);;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* A power series in one variable whose coefficients lie in w has all its    *)
(* values in w.                                                              *)
let POWSER1_ALL_OF_COEFF = prove
 (`!(x:(1->num)->A) w m. (!n. coeff n x IN w) ==> x m IN w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m:1->num = (\v. m one)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `(m:1->num) one`) THEN REWRITE_TAC[COEFF]);;

(* The content of an integer power series at a prime: a series that is not   *)
(* 0 is a power of p times a series with a coefficient prime to p.           *)
let INT_SERIES_CONTENT = prove
 (`!p (q:(1->num)->int).
        prime p /\ ~(!m. q m = &0)
        ==> ?e q'. (!m. q m = &p pow e * q' m) /\ ?m. ~(&p divides q' m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `m0:1->num`) THEN
  MP_TAC(ISPEC `\e. !m:1->num. (&p:int) pow e divides q m` num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ (c ==> d) ==> ((a /\ b <=> c) ==> d)`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `0` THEN REWRITE_TAC[INT_POW; INT_DIVIDES_1]; ALL_TAC] THEN
    EXISTS_TAC `num_of_int(abs((q:(1->num)->int) m0))` THEN
    X_GEN_TAC `e:num` THEN DISCH_THEN(MP_TAC o SPEC `m0:1->num`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_POW; INT_ABS_NUM] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    MATCH_MP_TAC(INT_ARITH `e:int <= x ==> x <= y ==> e <= y`) THEN
    REWRITE_TAC[INT_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `2 EXP e` THEN
    SIMP_TAC[LT_IMP_LE; LT_POW2_REFL] THEN
    MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_SIMP_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2
   (MP_TAC o REWRITE_RULE[int_divides; SKOLEM_THM]) ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_TAC `q':(1->num)->int`) THEN
  MAP_EVERY EXISTS_TAC [`e:num`; `q':(1->num)->int`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e + 1`) THEN
  REWRITE_TAC[ARITH_RULE `~(e + 1 <= e)`] THEN
  X_GEN_TAC `m:1->num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:1->num`) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SPEC `m:1->num`) THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1] THEN
  MAP_EVERY SPEC_TAC
   [(`(&p:int) pow e`,`a:int`); (`&p:int`,`b:int`);
    (`(q':(1->num)->int) m`,`c:int`)] THEN
  CONV_TAC INTEGER_RULE);;

(* The contraction of a valuation subring along a field extension.           *)
let VALUATION_SUBRING_CONTRACTION = prove
 (`!(h:A->B) k l w.
        field_extension (k,l) h /\ valuation_subring l w
        ==> valuation_subring k {a | a IN ring_carrier k /\ h a IN w}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[valuation_subring] THEN CONJ_TAC THENL
   [REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                  MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    FIRST_ASSUM(fun th ->
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
               MATCH_MP RING_HOMOMORPHISM_ADD th;
               MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG; IN_SUBRING_ADD;
                 IN_SUBRING_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_INV] THEN
  SUBGOAL_THEN `(h:A->B) (ring_inv k x) = ring_inv l (h x)` SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `ring_0 k:A`] o CONJUNCT2) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  ASM_SIMP_TAC[RING_0]);;

(* Cancellation of a common factor in a quotient.                            *)
let FIELD_DIV_LMUL_CANCEL = prove
 (`!r c x y:A.
        field r /\ c IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ ~(c = ring_0 r) /\ ~(y = ring_0 r)
        ==> ring_div r (ring_mul r c x) (ring_mul r c y) = ring_div r x y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_mul r c y = ring_0 (r:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  FIELD_TAC);;

(* The series of integers c q(m) over a field k is the constant c times the  *)
(* series of q.                                                              *)
let INT_SERIES_C_CMUL = prove
 (`!(k:A ring) c (q:(1->num)->int).
        field k
        ==> int_series_c k (\m. c * q m) =
            ring_mul (laurent_field k) (laurent_const k (ring_of_int k c))
                     (int_series_c k q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p:(1->num)->int. p IN ring_carrier(powser_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; INTEGER_RING;
                IN_UNIV; SUBSET_UNIV; INFINITE] THEN
    MESON_TAC[HAS_SIZE_1; HAS_SIZE; FINITE_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\m:1->num. c * (q:(1->num)->int) m) =
    ring_mul (powser_ring integer_ring (:1)) (poly_const integer_ring c) q`
  SUBST1_TAC THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`integer_ring`; `c:int`; `q:(1->num)->int`]
      POWSER_MUL_CONST) THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[ring_powerseries; INTEGER_RING; IN_UNIV; INFINITE] THEN
    MESON_TAC[HAS_SIZE_1; HAS_SIZE; FINITE_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[INT_SERIES_C_POLY_CONST]);;

(* ========================================================================= *)
(* Section 2. Ratios of forms with integral q-expansions: the common power   *)
(* of p is removed.                                                          *)
(* ========================================================================= *)

(* A form whose integral q-expansion is p^e times a series q, divided by     *)
(* p^e, has the integral q-expansion q.                                      *)
let IS_INTEGRAL_QEXP_PRIME_POW_DIV = prove
 (`!wt G f (pf:(1->num)->int) p e (q:(1->num)->int).
        ring_mat2 (&1) (&1) (&0) (&1) IN G /\ modular_form wt G f /\
            is_integral_qexp f pf /\
        ~(p = 0) /\ (!m. pf m = &p pow e * q m)
        ==> modular_form wt G (\z. inv(Cx(&(p EXP e))) * f z) /\
            is_integral_qexp (\z. inv(Cx(&(p EXP e))) * f z) q`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_CMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (f:complex->complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`inv(Cx(&(p EXP e)))`; `f:complex->complex`] QEXP1_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP] THEN GEN_TAC THEN
  REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th; CX_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(a = Cx(&0)) ==> inv a * a * b = b`) THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_POW_EQ_0; REAL_OF_NUM_EQ]);;

(* The two series of a ratio over the rationals divided by a common power    *)
(* of p: the same weight, the same ratio.                                    *)
let INT_FORM_RATIO_RESCALE = prove
 (`!wt G f g (pf:(1->num)->int) (pg:(1->num)->int) p e
    (xf:(1->num)->int) (xg:(1->num)->int).
        ring_mat2 (&1) (&1) (&0) (&1) IN G /\
        modular_form wt G f /\ modular_form wt G g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\ ~(p = 0) /\
        (!m. pf m = &p pow e * xf m) /\ (!m. pg m = &p pow e * xg m) /\
        ~(int_series_c rational_field pg =
          ring_0(laurent_field rational_field))
        ==> (?f' g'. modular_form wt G f' /\ modular_form wt G g' /\
                     is_integral_qexp f' xf /\ is_integral_qexp g' xg) /\
            ~(int_series_c rational_field xg =
              ring_0(laurent_field rational_field)) /\
            ring_div (laurent_field rational_field)
              (int_series_c rational_field pf)
              (int_series_c rational_field pg) =
            ring_div (laurent_field rational_field)
              (int_series_c rational_field xf)
              (int_series_c rational_field xg)`,
  REPEAT GEN_TAC THEN INTRO_TAC "tg mf mg qf qg p0 ef eg nz" THEN
  MP_TAC(ISPEC `rational_field` LRF_BASICS) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(pf:(1->num)->int) = (\m. &p pow e * xf m) /\
    (pg:(1->num)->int) = (\m. &p pow e * xg m)`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  REMOVE_THEN "nz" MP_TAC THEN
  SIMP_TAC[INT_SERIES_C_CMUL; FIELD_RATIONAL_FIELD] THEN
  ABBREV_TAC
   `cc = laurent_const rational_field
           (ring_of_int rational_field (&p pow e))` THEN
  SUBGOAL_THEN
   `cc IN ring_carrier(laurent_field rational_field) /\
    ~(cc = ring_0(laurent_field rational_field))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cc" THEN
    SIMP_TAC[LAURENT_CONST; LAURENT_CONST_EQ_0; FIELD_RATIONAL_FIELD;
             RING_OF_INT] THEN
    REWRITE_TAC[RATIONAL_FIELD_RING_OF_INT; RATIONAL_FIELD_CLAUSES;
                int_pow_th; int_of_num_th; REAL_POW_EQ_0;
                REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(ISPECL [`rational_field`; `xf:(1->num)->int`]
    INT_SERIES_C_IN_LAURENT_FIELD) THEN
  ASSUME_TAC(ISPECL [`rational_field`; `xg:(1->num)->int`]
    INT_SERIES_C_IN_LAURENT_FIELD) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FIELD_RATIONAL_FIELD]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `~(int_series_c rational_field xg = ring_0(laurent_field rational_field))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`\z:complex. inv(Cx(&(p EXP e))) * (f:complex->complex) z`;
      `\z:complex. inv(Cx(&(p EXP e))) * (g:complex->complex) z`] THEN
    MP_TAC(ISPECL [`wt:num`; `G:mat2->bool`; `f:complex->complex`;
                   `\m:1->num. &p pow e * (xf:(1->num)->int) m`; `p:num`;
                   `e:num`; `xf:(1->num)->int`]
      IS_INTEGRAL_QEXP_PRIME_POW_DIV) THEN
    MP_TAC(ISPECL [`wt:num`; `G:mat2->bool`; `g:complex->complex`;
                   `\m:1->num. &p pow e * (xg:(1->num)->int) m`; `p:num`;
                   `e:num`; `xg:(1->num)->int`]
      IS_INTEGRAL_QEXP_PRIME_POW_DIV) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC FIELD_DIV_LMUL_CANCEL THEN ASM_REWRITE_TAC[]]);;

(* Every ratio over the rationals is a ratio of two integral q-expansions    *)
(* that are not both 0 over a field kf of characteristic p.                  *)
let INT_FORM_RATIO_NORMAL = prove
 (`!p G (kf:C ring) a.
        prime p /\ ring_mat2 (&1) (&1) (&0) (&1) IN G /\ field kf /\
            ring_char kf = p /\
        a IN int_form_ratios_c rational_field G
        ==> ?wt f g (xf:(1->num)->int) (xg:(1->num)->int).
              modular_form wt G f /\ modular_form wt G g /\
              is_integral_qexp f xf /\ is_integral_qexp g xg /\
              ~(int_series_c rational_field xg =
                ring_0(laurent_field rational_field)) /\
              a = ring_div (laurent_field rational_field)
                    (int_series_c rational_field xf)
                    (int_series_c rational_field xg) /\
              (~(int_series_c kf xg = ring_0(laurent_field kf)) \/
               ~(int_series_c kf xf = ring_0(laurent_field kf)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp tg fk ck ar" THEN
  SUBGOAL_THEN `~(p = 0)` (LABEL_TAC "p0") THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(1->num)->int.
        int_series_c (kf:C ring) q = ring_0(laurent_field kf) <=>
        !m. &p divides q m`
  (LABEL_TAC "pd") THENL
   [ASM_SIMP_TAC[INT_SERIES_C_EQ_0; RING_OF_INT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(1->num)->int.
        int_series_c rational_field q =
        ring_0(laurent_field rational_field) <=>
        !m. q m = &0`
  (LABEL_TAC "qz") THENL
   [SIMP_TAC[INT_SERIES_C_EQ_0; FIELD_RATIONAL_FIELD;
             RATIONAL_FIELD_RING_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  REMOVE_THEN "ar" (MP_TAC o REWRITE_RULE[INT_FORM_RATIOS_C; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `wt:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
     (X_CHOOSE_THEN `pg:(1->num)->int` (fun th ->
        let cs = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC (butlast cs) THEN
        SUBST_ALL_TAC (last cs))))))) THEN
  MP_TAC(ISPECL [`p:num`; `pg:(1->num)->int`] INT_SERIES_CONTENT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "qz" (fun th -> REWRITE_TAC[GSYM th]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `pg':(1->num)->int`
   (CONJUNCTS_THEN2 (LABEL_TAC "eg") (LABEL_TAC "ng")))) THEN
  DISJ_CASES_THEN2 (X_CHOOSE_TAC `xf:(1->num)->int`) (LABEL_TAC "nx")
   (SPEC `?xf:(1->num)->int. !m. (pf:(1->num)->int) m = &p pow n * xf m`
         EXCLUDED_MIDDLE)
  THENL
   [MP_TAC(ISPECL
     [`wt:num`; `G:mat2->bool`; `f:complex->complex`; `g:complex->complex`;
      `pf:(1->num)->int`; `pg:(1->num)->int`; `p:num`; `n:num`;
      `xf:(1->num)->int`; `pg':(1->num)->int`] INT_FORM_RATIO_RESCALE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `f':complex->complex`
       (X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC))
     STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`wt:num`; `f':complex->complex`; `g':complex->complex`;
      `xf:(1->num)->int`; `pg':(1->num)->int`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    DISJ1_TAC THEN
    USE_THEN "pd" (fun th -> REWRITE_TAC[th; NOT_FORALL_THM]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(!m:1->num. (pf:(1->num)->int) m = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "nx" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `pf:(1->num)->int` THEN ASM_REWRITE_TAC[INT_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `pf:(1->num)->int`] INT_SERIES_CONTENT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `pf':(1->num)->int`
   (CONJUNCTS_THEN2 (LABEL_TAC "ef") (LABEL_TAC "nf")))) THEN
  SUBGOAL_THEN `m1 < n` (LABEL_TAC "lt") THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    REMOVE_THEN "nx" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `\m:1->num. &p pow (m1 - n) * (pf':(1->num)->int) m` THEN
    X_GEN_TAC `m:1->num` THEN
    USE_THEN "ef" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_MUL_ASSOC; GSYM INT_POW_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= m1 ==> n + (m1 - n) = m1`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`wt:num`; `G:mat2->bool`; `f:complex->complex`; `g:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `p:num`; `m1:num`;
    `pf':(1->num)->int`;
    `\m:1->num. &p pow (n - m1) * (pg':(1->num)->int) m`]
   INT_FORM_RATIO_RESCALE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `m:1->num` THEN
    USE_THEN "eg" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_MUL_ASSOC; GSYM INT_POW_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `m1 < n ==> m1 + (n - m1) = n`];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `f':complex->complex`
     (X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`wt:num`; `f':complex->complex`; `g':complex->complex`;
    `pf':(1->num)->int`;
    `\m:1->num. &p pow (n - m1) * (pg':(1->num)->int) m`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  DISJ2_TAC THEN
  USE_THEN "pd" (fun th -> REWRITE_TAC[th; NOT_FORALL_THM]) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* Section 3. The Gauss presentation and the residue of a ratio of integral  *)
(* series whose denominator is not 0 over the residue field.                 *)
(* ========================================================================= *)

let INT_RATIO_GAUSS_PRESENTATION = prove
 (`!(k:A ring) w (kf:C ring) pr (pf:(1->num)->int) (pg:(1->num)->int).
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        ~(int_series_c kf pg = ring_0(laurent_field kf))
        ==> ~(int_series_c k pg = ring_0(laurent_field k)) /\
            laurent_gauss_presentation (k,w)
              (ring_div (laurent_field k) (int_series_c k pf)
                                           (int_series_c k pg))
              ((\m. ring_of_int k (pf m)),(\m. ring_of_int k (pg m))) /\
            laurent_gauss_residue (k,w) (kf,pr)
              (ring_div (laurent_field k) (int_series_c k pf)
                                           (int_series_c k pg)) =
            ring_div (laurent_field kf) (int_series_c kf pf)
                                         (int_series_c kf pg)`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs rm nz" THEN
  SUBGOAL_THEN `field (k:A ring) /\ (w:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["fkf",0; "p0",1; "pker",7]) THEN
  SUBGOAL_THEN `!j. (pr:A->C) (ring_of_int k j) = ring_of_int kf j`
  (LABEL_TAC "pri") THENL
   [USE_THEN "rm" (MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [valuation_residue_map]) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  SUBGOAL_THEN `?n. ~(ring_of_int kf (pg (\v:1. n:num)) = ring_0 (kf:C ring))`
  (X_CHOOSE_THEN `n0:num` ASSUME_TAC) THENL
   [REMOVE_THEN "nz" MP_TAC THEN
    ASM_SIMP_TAC[INT_SERIES_C_EQ_0] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `m:1->num` THEN
    MP_TAC(ISPECL [`\m:1->num. ring_of_int (kf:C ring) (pg m)`;
                   `{ring_0 (kf:C ring)}`; `m:1->num`]
      POWSER1_ALL_OF_COEFF) THEN
    ASM_REWRITE_TAC[COEFF; IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k (pg (\v:1. n0:num)) IN (w:A->bool) /\
    ~(ring_of_int k (pg (\v:1. n0:num)) IN valuation_nonunits (k:A ring) w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_INT] THEN
    USE_THEN "pker"
     (MP_TAC o SPEC `ring_of_int (k:A ring) (pg (\v:1. n0:num))`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_INT]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(int_series_c (k:A ring) pg = ring_0 (laurent_field k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_SERIES_C_EQ_0] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\v:1. n0:num`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_of_int k (pg (\v:1. n0:num)) IN
        valuation_nonunits (k:A ring) w)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o el 2 o CONJUNCTS o
      MATCH_MP VALUATION_NONUNITS_CLAUSES);
    ALL_TAC] THEN
  ABBREV_TAC
   `z = ring_div (laurent_field (k:A ring)) (int_series_c k pf)
                 (int_series_c k pg)` THEN
  SUBGOAL_THEN `z IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC RING_DIV THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_gauss_presentation (k,w)
      (z:((1->num)->A)#((1->num)->A)->bool)
      ((\m. ring_of_int k (pf m)),(\m. ring_of_int k (pg m)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[laurent_gauss_presentation; LRW_POWSER1_CARRIER; COEFF] THEN
    ASM_SIMP_TAC[RING_OF_INT; IN_SUBRING_INT] THEN
    CONJ_TAC THENL [EXISTS_TAC `n0:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_SERIES_C] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `int_series_c (k:A ring) pf`;
                   `int_series_c (k:A ring) pg`] FIELD_DIV_MUL_BOTH) THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
                 `z:((1->num)->A)#((1->num)->A)->bool`;
                 `\m:1->num. ring_of_int (k:A ring) (pf m)`;
                 `\m:1->num. ring_of_int (k:A ring) (pg m)`]
    LAURENT_GAUSS_RESIDUE_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(pr:A->C) o (\m:1->num. ring_of_int k (pf m)) =
    (\m. ring_of_int kf (pf m)) /\
    (pr:A->C) o (\m:1->num. ring_of_int k (pg m)) =
    (\m. ring_of_int kf (pg m))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_SERIES_C]);;

(* The product of a quotient with the reciprocal quotient.                   *)
let FIELD_DIV_MUL_SWAP = prove
 (`!r x y:A.
        field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ~(x = ring_0 r) /\ ~(y = ring_0 r)
        ==> ring_mul r (ring_div r x y) (ring_div r y x) = ring_1 r`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

(* The image over a field lz of characteristic 0 of a ratio over the         *)
(* rationals is the ratio of the series over lz.                             *)
let LAURENT_COEFFMAP_INT_RATIO_NONZERO = prove
 (`!(lz:B ring) (h:real->B) (xf:(1->num)->int) (xg:(1->num)->int).
        field lz /\ ring_homomorphism (rational_field,lz) h /\
        ~(int_series_c rational_field xg =
          ring_0(laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,lz) h
              (ring_div (laurent_field rational_field)
                (int_series_c rational_field xf)
                (int_series_c rational_field xg)) =
            ring_div (laurent_field lz) (int_series_c lz xf)
                                         (int_series_c lz xg) /\
            ~(int_series_c lz xg = ring_0(laurent_field lz))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `rational_field` LRF_BASICS) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`rational_field`; `lz:B ring`; `h:real->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `lz:B ring`; `h:real->B`]
    LAURENT_COEFFMAP_INT_SERIES_C) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field rational_field`; `laurent_field (lz:B ring)`;
      `laurent_coeffmap (rational_field,lz) (h:real->B)`;
      `int_series_c rational_field xf`; `int_series_c rational_field xg`]
     RING_HOMOMORPHISM_FIELD_DIV) THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD; FIELD_RATIONAL_FIELD];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `lz:B ring`; `h:real->B`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`int_series_c rational_field xg`;
      `ring_0(laurent_field rational_field)`]) THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD; FIELD_RATIONAL_FIELD;
                 RING_0] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th])]);;

(* A ratio whose denominator is 0 over the residue field and whose           *)
(* numerator is not has no Gauss presentation.                               *)
let INT_RATIO_NO_GAUSS_PRESENTATION = prove
 (`!(k:A ring) w (kf:C ring) pr (xf:(1->num)->int) (xg:(1->num)->int) x y.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        ~(int_series_c k xg = ring_0(laurent_field k)) /\
        int_series_c kf xg = ring_0(laurent_field kf) /\
        ~(int_series_c kf xf = ring_0(laurent_field kf))
        ==> ~(laurent_gauss_presentation (k,w)
               (ring_div (laurent_field k) (int_series_c k xf)
                                            (int_series_c k xg)) (x,y))`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs rm nzk zf nzf" THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (kf:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; valuation_residue_map]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
                 `xg:(1->num)->int`; `xf:(1->num)->int`]
    INT_RATIO_GAUSS_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div (laurent_field (k:A ring)) (int_series_c k xf)
             (int_series_c k xg) IN ring_carrier(laurent_field k) /\
    ring_div (laurent_field k) (int_series_c k xg)
             (int_series_c k xf) IN ring_carrier(laurent_field k) /\
    ring_mul (laurent_field k)
      (ring_div (laurent_field k) (int_series_c k xf) (int_series_c k xg))
      (ring_div (laurent_field k) (int_series_c k xg) (int_series_c k xf)) =
    ring_1(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; INT_SERIES_C_IN_LAURENT_FIELD;
                 FIELD_DIV_MUL_SWAP];
    ALL_TAC] THEN
  ABBREV_TAC
   `z1 = ring_div (laurent_field (k:A ring)) (int_series_c k xf)
                  (int_series_c k xg)` THEN
  ABBREV_TAC
   `z2 = ring_div (laurent_field (k:A ring)) (int_series_c k xg)
                  (int_series_c k xf)` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `z1:((1->num)->A)#((1->num)->A)->bool`; `x:(1->num)->A`; `y:(1->num)->A`;
    `z2:((1->num)->A)#((1->num)->A)->bool`;
    `\m:1->num. ring_of_int (k:A ring) (xg m)`;
    `\m:1->num. ring_of_int (k:A ring) (xf m)`]
   LAURENT_GAUSS_RESIDUE_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LAURENT_GAUSS_RESIDUE_1] THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `z1:((1->num)->A)#((1->num)->A)->bool`; `x:(1->num)->A`; `y:(1->num)->A`]
   LAURENT_GAUSS_RESIDUE_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_INV;
               INT_SERIES_C_IN_LAURENT_FIELD; FIELD_NONTRIVIAL]);;

(* The key lemma. For a ratio a over the rationals whose image over lz has a *)
(* Gauss presentation: the residue of the image lies in the field of         *)
(* q-expansions over kf, and if that residue is 0 then a is p times a ratio  *)
(* whose image has a Gauss presentation.                                     *)
let INT_FORM_RATIO_GAUSS_RESIDUE = prove
 (`!p (lz:B ring) (h:real->B) wa (kf:C ring) (pr:B->C) G a x y.
        prime p /\ field lz /\ ring_homomorphism (rational_field,lz) h /\
        valuation_subring lz wa /\ valuation_residue_map (lz,wa) (kf,pr) /\
        ring_char kf = p /\ ring_mat2 (&1) (&1) (&0) (&1) IN G /\
        a IN int_form_ratios_c rational_field G /\
        laurent_gauss_presentation (lz,wa)
          (laurent_coeffmap (rational_field,lz) h a) (x,y)
        ==> laurent_gauss_residue (lz,wa) (kf,pr)
              (laurent_coeffmap (rational_field,lz) h a) IN
            ring_carrier(qexp_function_field_c kf G) /\
            (laurent_gauss_residue (lz,wa) (kf,pr)
               (laurent_coeffmap (rational_field,lz) h a) =
             ring_0(laurent_field kf)
             ==> ?b x' y'.
                   b IN int_form_ratios_c rational_field G /\
                   laurent_gauss_presentation (lz,wa)
                     (laurent_coeffmap (rational_field,lz) h b) (x',y') /\
                   a = ring_mul (laurent_field rational_field)
                         (laurent_const rational_field
                           (ring_of_num rational_field p)) b)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp fl hh vs rm ck tg ar pa" THEN
  SUBGOAL_THEN `field (kf:C ring)` (LABEL_TAC "fk") THENL
   [ASM_SMT_TAC[valuation_residue_map]; ALL_TAC] THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "flk" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `rational_field` LRF_BASICS) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(LABEL_TAC "flq" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`p:num`; `G:mat2->bool`; `kf:C ring`;
                 `a:((1->num)->real)#((1->num)->real)->bool`]
    INT_FORM_RATIO_NORMAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wt:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `xf:(1->num)->int`
     (X_CHOOSE_THEN `xg:(1->num)->int` (fun th ->
        let cs = CONJUNCTS th in
        MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
         ["mf",0; "mg",1; "qf",2; "qg",3; "nzq",4; "dj",6] THEN
        SUBST_ALL_TAC (el 5 cs))))))) THEN
  MP_TAC(ISPECL [`lz:B ring`; `h:real->B`; `xf:(1->num)->int`;
                 `xg:(1->num)->int`] LAURENT_COEFFMAP_INT_RATIO_NONZERO) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "nzl")) THEN
  ASM_CASES_TAC `int_series_c (kf:C ring) xg = ring_0(laurent_field kf)` THENL
   [SUBGOAL_THEN `~(int_series_c (kf:C ring) xf = ring_0(laurent_field kf))`
    ASSUME_TAC THENL
     [REMOVE_THEN "dj" MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`; `kf:C ring`; `pr:B->C`;
                   `xf:(1->num)->int`; `xg:(1->num)->int`;
                   `x:(1->num)->B`; `y:(1->num)->B`]
      INT_RATIO_NO_GAUSS_PRESENTATION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`; `kf:C ring`; `pr:B->C`;
                 `xf:(1->num)->int`; `xg:(1->num)->int`]
    INT_RATIO_GAUSS_PRESENTATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[el 2 (CONJUNCTS th)]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD];
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
      MAP_EVERY EXISTS_TAC
       [`wt:num`; `f:complex->complex`; `g:complex->complex`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `int_series_c (kf:C ring) xf = ring_0(laurent_field kf)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (kf:C ring)`; `int_series_c (kf:C ring) xf`;
                   `int_series_c (kf:C ring) xg`] FIELD_DIV_MUL_BOTH) THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD; RING_MUL_LZERO] THEN
    DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1);
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_SERIES_C_EQ_0; RING_OF_INT_EQ_0] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [int_divides] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->int` (LABEL_TAC "xq")) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_div (laurent_field rational_field)
       (int_series_c rational_field q) (int_series_c rational_field xg)`;
    `\m:1->num. ring_of_int (lz:B ring) (q m)`;
    `\m:1->num. ring_of_int (lz:B ring) (xg m)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
    MAP_EVERY EXISTS_TAC
     [`wt:num`; `\z:complex. inv(Cx(&(p EXP 1))) * (f:complex->complex) z`;
      `g:complex->complex`] THEN
    MP_TAC(ISPECL [`wt:num`; `G:mat2->bool`; `f:complex->complex`;
                   `xf:(1->num)->int`; `p:num`; `1`; `q:(1->num)->int`]
      IS_INTEGRAL_QEXP_PRIME_POW_DIV) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INT_POW_1] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SMT_TAC[PRIME_0];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`lz:B ring`; `h:real->B`; `q:(1->num)->int`;
                   `xg:(1->num)->int`] LAURENT_COEFFMAP_INT_RATIO_NONZERO) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`; `kf:C ring`; `pr:B->C`;
                   `q:(1->num)->int`; `xg:(1->num)->int`]
      INT_RATIO_GAUSS_PRESENTATION) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o el 1 o CONJUNCTS);
    SUBGOAL_THEN `(xf:(1->num)->int) = (\m. &p * q m)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SIMP_TAC[INT_SERIES_C_CMUL; FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; ring_div] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_INV; INT_SERIES_C_IN_LAURENT_FIELD;
                 FIELD_RATIONAL_FIELD; LAURENT_CONST; RING_OF_NUM]]);;

(* ========================================================================= *)
(* Section 4. The cyclotomic setting: t = 1 - zt is a nonunit, t^(p-1) is p  *)
(* times a unit, and the powers t^i, i < p - 1, span lz over the rationals.  *)
(* ========================================================================= *)

let CYCLOTOMIC_DVR_SETTING_EISENSTEIN = prove
 (`!p (lz:B ring) (h:real->B) zt wa.
        cyclotomic_dvr_setting p (lz,h) zt wa
        ==> ring_sub lz (ring_1 lz) zt IN valuation_nonunits lz wa /\
            ~(ring_sub lz (ring_1 lz) zt = ring_0 lz) /\
            (?e. e IN wa /\ ~(e IN valuation_nonunits lz wa) /\
                 ring_pow lz (ring_sub lz (ring_1 lz) zt) (p - 1) =
                 ring_mul lz (ring_of_num lz p) e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cyclotomic_dvr_setting] THEN
  INTRO_TAC "pp fl c0 hh zc zo sg vs dv pn zw" THEN
  SUBGOAL_THEN `(wa:B->bool) subring_of lz` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  ABBREV_TAC `t:B = ring_sub lz (ring_1 lz) zt` THEN
  SUBGOAL_THEN `(t:B) IN wa` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`; `ring_1 lz:B`; `zt:B`]
      IN_SUBRING_SUB) THEN
    ASM_SIMP_TAC[IN_SUBRING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_associates (subring_generated lz (wa:B->bool))
      (ring_pow lz (t:B) (p - 1)) (ring_of_num lz p)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`subring_generated lz (wa:B->bool)`; `zt:B`;
                   `p:num`; `1`] RING_ASSOCIATES_PRIME_POWER_ORDER) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN;
                 CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_ORDER_SUBRING_GENERATED; EXP_1; PHI_PRIME; ARITH_EQ;
                 RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
                 ring_sub; CONJUNCT2 SUBRING_GENERATED] THEN
    REWRITE_TAC[GSYM ring_sub] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[ring_associates]) THEN
  DISCH_THEN(MP_TAC o (fun th -> CONJ (CONJUNCT2 th) (CONJUNCT1 th))) THEN
  REWRITE_TAC[GSYM ring_associates] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_ASSOCIATES; INTEGRAL_DOMAIN_SUBRING_GENERATED;
               FIELD_IMP_INTEGRAL_DOMAIN; VALUATION_NONUNITS_RING_UNIT;
               CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "tq" o SYM)) o
    CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `(t:B) IN valuation_nonunits lz wa` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_NONUNITS_OF_POW THEN EXISTS_TAC `p - 1` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`; `u:B`; `ring_of_num lz p:B`]
      VALUATION_NONUNITS_MUL_IN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`lz:B ring`; `ring_1 lz:B`; `zt:B`] RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(MP_TAC o SYM) THEN
    MP_TAC(ISPECL [`lz:B ring`; `zt:B`] RING_ORDER_EQ_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_MESON_TAC[PRIME_1];
    EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[]]);;

let CYCLOTOMIC_DVR_SETTING_SPAN = prove
 (`!p (lz:B ring) (h:real->B) zt wa.
        cyclotomic_dvr_setting p (lz,h) zt wa
        ==> field_extension (rational_field,lz) h /\
            ring_span (rational_field,lz) h
              (IMAGE (\i. ring_pow lz (ring_sub lz (ring_1 lz) zt) i)
                     {i | i < p - 1}) =
            ring_carrier lz`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cyclotomic_dvr_setting] THEN
  INTRO_TAC "pp fl c0 hh zc zo sg vs dv pn zw" THEN
  SUBGOAL_THEN `field_extension (rational_field,lz) (h:real->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension; FIELD_RATIONAL_FIELD] THEN
    MP_TAC(ISPECL [`rational_field`; `lz:B ring`; `h:real->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 rational_field`) THEN
    REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t:B = ring_sub lz (ring_1 lz) zt` THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier lz` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier
     (subfield_generated lz
       ((t:B) INSERT IMAGE (h:real->B) (ring_carrier rational_field))) =
    ring_carrier lz`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    USE_THEN "sg" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; SING_SUBSET] THEN
    SUBGOAL_THEN
     `zt:B =
      ring_sub (subfield_generated lz
                 (t INSERT IMAGE (h:real->B) (ring_carrier rational_field)))
               (ring_1 (subfield_generated lz
                 (t INSERT IMAGE h (ring_carrier rational_field)))) t`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_sub; CONJUNCT2 SUBFIELD_GENERATED] THEN
      REWRITE_TAC[GSYM ring_sub] THEN EXPAND_TAC "t" THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
       `!r z:B. ring_sub r (ring_1 r) (ring_sub r (ring_1 r) z) = z`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real->B`; `rational_field`; `lz:B ring`; `zt:B`;
                 `p:num`] PRIME_ROOT_ONE_SUB_POLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cp:(1->num)->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `algebraic_over (rational_field,lz) (h:real->B) t`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebraic_over] THEN EXISTS_TAC `cp:(1->num)->real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real->B`; `rational_field`; `lz:B ring`; `t:B`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:real->B`; `rational_field`; `lz:B ring`;
                 `cp:(1->num)->real`; `t:B`]
    RING_SIMPLE_ALGEBRAIC_EXTENSION_SPAN) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_THEN(LABEL_TAC "sp") THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[RING_SPAN_SUBSET] THEN
  USE_THEN "sp" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  MATCH_MP_TAC RING_SPAN_MONO THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `j < poly_deg rational_field (cp:(1->num)->real)` THEN
  UNDISCH_TAC `poly_deg rational_field (cp:(1->num)->real) <= p - 1` THEN
  ARITH_TAC);;

(* The characteristic of the target of a residue map is the prime that is a  *)
(* nonunit.                                                                  *)
let VALUATION_RESIDUE_MAP_CHAR = prove
 (`!(k:A ring) w (kf:C ring) pr p.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        prime p /\ ring_of_num k p IN valuation_nonunits k w
        ==> ring_char kf = p`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs rm pp pn" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "pker" (el 7 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(pr:A->C) (ring_of_num k p) = ring_of_num kf p`
  ASSUME_TAC THENL
   [USE_THEN "rm" (MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [valuation_residue_map]) THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (k:A ring) p IN w` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o el 1 o CONJUNCTS o
      MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "pker" (MP_TAC o SPEC `ring_of_num (k:A ring) p`) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
  USE_THEN "pp" (MP_TAC o SPEC `ring_char (kf:C ring)` o CONJUNCT2 o
    GEN_REWRITE_RULE I [prime]) THEN
  ASM_REWRITE_TAC[RING_CHAR_EQ_1; TRIVIAL_RING_10] THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

(* The powers of a nonzero nonunit of a valuation ring are distinct.         *)
let VALUATION_NONUNIT_POW_INJECTIVE = prove
 (`!(k:A ring) w t i j.
        valuation_subring k w /\ t IN valuation_nonunits k w /\
        ~(t = ring_0 k) /\ ring_pow k t i = ring_pow k t j
        ==> i = j`,
  SUBGOAL_THEN
   `!(k:A ring) w t i d.
        valuation_subring k w /\ t IN valuation_nonunits k w /\
        ~(t = ring_0 k)
        ==> ~(ring_pow k t (i + SUC d) = ring_pow k t i)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `field (k:A ring) /\ (t:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
      REWRITE_TAC[subring_of] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `t:A`; `SUC d`]
      VALUATION_NONUNITS_POW_IN) THEN
    ASM_REWRITE_TAC[NOT_SUC] THEN
    SUBGOAL_THEN `ring_pow k (t:A) (SUC d) = ring_1 k` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_pow k (t:A) i`;
                     `ring_pow k (t:A) (SUC d)`; `ring_1 k:A`]
        INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1;
                   INTEGRAL_DOMAIN_POW_EQ_0; RING_MUL_RID;
                   GSYM RING_POW_ADD];
      FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o
        MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `~(i < j) /\ ~(j < i) ==> i = j`) THEN
  CONJ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    REWRITE_RULE[LT_EXISTS]) THEN
  ASM_MESON_TAC[]);;

(* The base change of a subfield f0 of the Laurent series over the           *)
(* rationals to lz: every element is a sum over i < p - 1 of images of       *)
(* elements of f0 times the powers of the constant t = 1 - zt.               *)
let CYCLOTOMIC_BASE_CHANGE_SPAN = prove
 (`!p (lz:B ring) (h:real->B) zt wa f0 y.
        cyclotomic_dvr_setting p (lz,h) zt wa /\
        ring_carrier f0 subfield_of laurent_field rational_field /\
        y IN ring_carrier(laurent_base_change (rational_field,lz) h f0)
        ==> ?c. (!i. i < p - 1 ==> c i IN ring_carrier f0) /\
                y = ring_sum (laurent_field lz) {i | i < p - 1}
                     (\i. ring_mul (laurent_field lz)
                            (laurent_coeffmap (rational_field,lz) h (c i))
                            (ring_pow (laurent_field lz)
                               (laurent_const lz
                                 (ring_sub lz (ring_1 lz) zt)) i))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cs sf yb" THEN
  USE_THEN "cs" (STRIP_ASSUME_TAC o MATCH_MP CYCLOTOMIC_DVR_SETTING_SPAN) THEN
  USE_THEN "cs" (MP_TAC o MATCH_MP CYCLOTOMIC_DVR_SETTING_EISENSTEIN) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  USE_THEN "cs" (fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i
      (CONJUNCTS(REWRITE_RULE[cyclotomic_dvr_setting] th)))) [1;3;7]) THEN
  ABBREV_TAC `t:B = ring_sub lz (ring_1 lz) zt` THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier lz` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let cs = CONJUNCTS(MATCH_MP VALUATION_NONUNITS_CLAUSES th) in
      MP_TAC(el 0 cs) THEN MP_TAC(el 1 cs)) THEN
    SUBGOAL_THEN `(t:B) IN valuation_nonunits lz wa` MP_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[subring_of] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `lz:B ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `lz:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ch")
   (LABEL_TAC "cc" o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`lz:B ring`; `h:real->B`;
    `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
    `IMAGE (\i. ring_pow lz (t:B) i) {i | i < p - 1}`;
    `y:((1->num)->B)#((1->num)->B)->bool`] LAURENT_BASE_CHANGE_SPAN_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->((1->num)->real)#((1->num)->real)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "gc") SUBST1_TAC)) THEN
  EXISTS_TAC
   `\i. (g:B->((1->num)->real)#((1->num)->real)->bool)
        (ring_pow lz (t:B) i)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. i < p - 1
        ==> (g:B->((1->num)->real)#((1->num)->real)->bool)
            (ring_pow lz (t:B) i) IN ring_carrier f0`
  (LABEL_TAC "gi") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "gc" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`; `t:B`]
      VALUATION_NONUNIT_POW_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  USE_THEN "ch" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  MATCH_MP_TAC RING_MUL_SYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_POW THEN USE_THEN "cc" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rational_field`; `lz:B ring`; `h:real->B`;
    `(g:B->((1->num)->real)#((1->num)->real)->bool) (ring_pow lz (t:B) i)`]
   LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  USE_THEN "sf" (MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "gi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* Section 5. The Gauss ring of the base change: every element is the image  *)
(* of a ratio over the rationals plus a multiple of t = 1 - zt.              *)
(* ========================================================================= *)

let GAUSS_REDUCTION_DECOMPOSITION = prove
 (`!p (lz:B ring) (h:real->B) zt wa (kf:C ring) (pr:B->C) G z x y.
        cyclotomic_dvr_setting p (lz,h) zt wa /\
        valuation_residue_map (lz,wa) (kf,pr) /\
        ring_mat2 (&1) (&1) (&0) (&1) IN G /\
        z IN ring_carrier(laurent_base_change (rational_field,lz) h
                           (qexp_function_field_c rational_field G)) /\
        laurent_gauss_presentation (lz,wa) z (x,y)
        ==> ?a xa ya z' x' y'.
              a IN int_form_ratios_c rational_field G /\
              laurent_gauss_presentation (lz,wa)
                (laurent_coeffmap (rational_field,lz) h a) (xa,ya) /\
              z' IN ring_carrier(laurent_field lz) /\
              laurent_gauss_presentation (lz,wa) z' (x',y') /\
              z = ring_add (laurent_field lz)
                    (laurent_coeffmap (rational_field,lz) h a)
                    (ring_mul (laurent_field lz)
                      (laurent_const lz (ring_sub lz (ring_1 lz) zt)) z')`,
  REPEAT GEN_TAC THEN INTRO_TAC "cs rm tg zf pz" THEN
  USE_THEN "cs" (fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i
      (CONJUNCTS(REWRITE_RULE[cyclotomic_dvr_setting] th))))
     ["pp",0; "fl",1; "hh",3; "vs",7; "dv",8; "pn",9]) THEN
  USE_THEN "cs" (MP_TAC o MATCH_MP CYCLOTOMIC_DVR_SETTING_EISENSTEIN) THEN
  ABBREV_TAC `t:B = ring_sub lz (ring_1 lz) zt` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tn") (CONJUNCTS_THEN2
   (LABEL_TAC "t0") (X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 (LABEL_TAC "ew")
     (CONJUNCTS_THEN2 (LABEL_TAC "en") (LABEL_TAC "te")))))) THEN
  SUBGOAL_THEN `ring_char (kf:C ring) = p` (LABEL_TAC "ck") THENL
   [MATCH_MP_TAC(ISPECL
     [`lz:B ring`; `wa:B->bool`; `kf:C ring`; `pr:B->C`; `p:num`]
     VALUATION_RESIDUE_MAP_CHAR) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`; `kf:C ring`; `pr:B->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["fk",0; "prc",3; "pker",7]) THEN
  SUBGOAL_THEN
   `(wa:B->bool) subring_of lz /\
    (!a:B. a IN wa ==> a IN ring_carrier lz) /\
    (!a:B. a IN valuation_nonunits lz wa ==> a IN wa)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ws") (CONJUNCTS_THEN2 (LABEL_TAC "wc")
    (LABEL_TAC "nw"))) THENL
   [USE_THEN "vs" (fun th ->
      let cs = CONJUNCTS(MATCH_MP VALUATION_NONUNITS_CLAUSES th) in
      REWRITE_TAC[el 0 cs] THEN MP_TAC(el 0 cs) THEN MP_TAC(el 1 cs)) THEN
    REWRITE_TAC[subring_of] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `lz:B ring` LRF_BASICS) THEN
  USE_THEN "fl" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "fll" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN
  USE_THEN "fk" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "flk" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `rational_field` LRF_BASICS) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(LABEL_TAC "flq" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `lz:B ring` LAURENT_CONST) THEN
  USE_THEN "fl" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ch")
   (LABEL_TAC "cc" o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`rational_field`; `lz:B ring`; `h:real->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(LABEL_TAC "cmh") THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier(qexp_function_field_c rational_field G)
         ==> a IN int_form_ratios_c rational_field G) /\
    (!a. a IN int_form_ratios_c rational_field G
         ==> a IN ring_carrier(qexp_function_field_c rational_field G)) /\
    ring_carrier(qexp_function_field_c rational_field G) subfield_of
    laurent_field rational_field /\
    field(qexp_function_field_c rational_field G) /\
    (!c. c IN ring_carrier rational_field
         ==> laurent_const rational_field c IN
             ring_carrier(qexp_function_field_c rational_field G)) /\
    ring_0(qexp_function_field_c rational_field G) =
    ring_0(laurent_field rational_field) /\
    ring_1(qexp_function_field_c rational_field G) =
    ring_1(laurent_field rational_field) /\
    ring_neg(qexp_function_field_c rational_field G) =
    ring_neg(laurent_field rational_field) /\
    ring_add(qexp_function_field_c rational_field G) =
    ring_add(laurent_field rational_field) /\
    ring_mul(qexp_function_field_c rational_field G) =
    ring_mul(laurent_field rational_field)`
  MP_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED] THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "tg" (fun th ->
        REWRITE_TAC[MATCH_MP QEXP_FUNCTION_FIELD_C_RAT_CARRIER th]);
      USE_THEN "tg" (fun th ->
        REWRITE_TAC[MATCH_MP QEXP_FUNCTION_FIELD_C_RAT_CARRIER th]);
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[LAURENT_CONST; FIELD_RATIONAL_FIELD];
        DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `fq = qexp_function_field_c rational_field G` THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["fqc1",0; "fqc2",1; "fqs",2; "ffq",3; "fqk",4] THEN
    LABEL_TAC "fqo"
     (end_itlist CONJ (tl(tl(tl(tl(tl(CONJUNCTS th)))))))) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier fq
        ==> a IN ring_carrier(laurent_field rational_field)`
  (LABEL_TAC "fql") THENL
   [USE_THEN "fqs" (MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp_function_field_c (lz:B ring) G =
    laurent_base_change (rational_field,lz) (h:real->B) fq /\
    field(laurent_base_change (rational_field,lz) h fq) /\
    (!u. u IN ring_carrier(laurent_base_change (rational_field,lz) h fq)
         ==> u IN ring_carrier(laurent_field lz)) /\
    (!c. c IN ring_carrier lz
         ==> laurent_const lz c IN
             ring_carrier(laurent_base_change (rational_field,lz) h fq)) /\
    (!a. a IN ring_carrier fq
         ==> laurent_coeffmap (rational_field,lz) h a IN
             ring_carrier(laurent_base_change (rational_field,lz) h fq)) /\
    (!s (g:num->((1->num)->B)#((1->num)->B)->bool).
         FINITE s /\
         (!i. i IN s
              ==> g i IN
                  ring_carrier(laurent_base_change (rational_field,lz) h fq))
         ==> ring_sum (laurent_base_change (rational_field,lz) h fq) s g =
             ring_sum (laurent_field lz) s g) /\
    ring_0(laurent_base_change (rational_field,lz) h fq) =
    ring_0(laurent_field lz) /\
    ring_1(laurent_base_change (rational_field,lz) h fq) =
    ring_1(laurent_field lz) /\
    ring_neg(laurent_base_change (rational_field,lz) h fq) =
    ring_neg(laurent_field lz) /\
    ring_add(laurent_base_change (rational_field,lz) h fq) =
    ring_add(laurent_field lz) /\
    ring_mul(laurent_base_change (rational_field,lz) h fq) =
    ring_mul(laurent_field lz) /\
    ring_pow(laurent_base_change (rational_field,lz) h fq) =
    ring_pow(laurent_field lz)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "fq" THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[laurent_base_change; CONJUNCT2 SUBFIELD_GENERATED;
                RING_POW_SUBFIELD_GENERATED] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[REWRITE_RULE[SUBSET]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
       [USE_THEN "cc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        FIRST_ASSUM ACCEPT_TAC];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `laurent_field rational_field` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        USE_THEN "fql" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_ACCEPT_TAC RING_SUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `fb = laurent_base_change (rational_field,lz) (h:real->B) fq` THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["fbq",0; "ffb",1; "fbl",2; "fbc",3; "fbm",4; "fbs",5] THEN
    LABEL_TAC "fbo"
     (end_itlist CONJ (tl(tl(tl(tl(tl(tl(CONJUNCTS th))))))))) THEN
  SUBGOAL_THEN `valuation_subring fb (laurent_gauss_ring (lz:B ring,wa) fb)`
  (LABEL_TAC "h3") THENL
   [USE_THEN "fbq" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_GAUSS_VALUATION_SUBRING THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!u. u IN valuation_nonunits fb (laurent_gauss_ring (lz:B ring,wa) fb)
         ==> laurent_gauss_residue (lz,wa) (kf:C ring,pr) u =
             ring_0(laurent_field kf)) /\
    (!u. u IN laurent_gauss_ring (lz,wa) fb /\
         laurent_gauss_residue (lz,wa) (kf,pr) u = ring_0(laurent_field kf)
         ==> u IN valuation_nonunits fb (laurent_gauss_ring (lz,wa) fb))`
  (CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "n2")) THENL
   [MP_TAC(ISPECL
     [`lz:B ring`; `wa:B->bool`; `kf:C ring`; `pr:B->C`;
      `IMAGE (laurent_const (lz:B ring)) (ring_carrier lz) UNION
       IMAGE (laurent_coeffmap (rational_field,lz) (h:real->B))
             (ring_carrier fq)`] LAURENT_GAUSS_RING_NONUNITS) THEN
    REWRITE_TAC[GSYM laurent_base_change] THEN IG_GAUSSRES_FOLD_TAC THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!u. u IN laurent_gauss_ring (lz:B ring,wa) fb
         ==> u IN ring_carrier fb /\
             ?x y. laurent_gauss_presentation (lz,wa) u (x,y)) /\
    (!u x y. u IN ring_carrier fb /\
             laurent_gauss_presentation (lz:B ring,wa) u (x,y)
             ==> u IN laurent_gauss_ring (lz,wa) fb)`
  (CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "m2")) THENL
   [REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN wa
        ==> laurent_const (lz:B ring) c IN laurent_gauss_ring (lz,wa) fb /\
            laurent_gauss_residue (lz,wa) (kf:C ring,pr)
              (laurent_const lz c) = laurent_const kf (pr c)`
  (LABEL_TAC "cw") THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "m2" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`poly_const (lz:B ring) c:(1->num)->B`;
        `poly_1 (lz:B ring):(1->num)->B`] THEN
      CONJ_TAC THENL
       [USE_THEN "fbc" MATCH_MP_TAC THEN USE_THEN "wc" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LAURENT_GAUSS_PRESENTATION_CONST THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_CONST THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (fq,fb) (laurent_coeffmap (rational_field,lz) (h:real->B))`
  (LABEL_TAC "h1") THENL
   [SUBGOAL_THEN
     `ring_homomorphism (fq,fb)
        (laurent_coeffmap (rational_field,lz) (h:real->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "fqo" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "fbo" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cmh" (STRIP_ASSUME_TAC o
        REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[field_extension] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ISPECL
     [`fq:(((1->num)->real)#((1->num)->real)->bool)ring`;
      `fb:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_coeffmap (rational_field,lz) (h:real->B)`]
     FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_1 fq:((1->num)->real)#((1->num)->real)->bool`) THEN
    REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    MATCH_MP_TAC FIELD_NONTRIVIAL THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `v = {a | a IN ring_carrier fq /\
             laurent_coeffmap (rational_field,lz) (h:real->B) a IN
             laurent_gauss_ring (lz,wa) fb}` THEN
  SUBGOAL_THEN
   `!a. a IN v <=>
        a IN ring_carrier fq /\
        laurent_coeffmap (rational_field,lz) (h:real->B) a IN
        laurent_gauss_ring (lz,wa) fb`
  (LABEL_TAC "vd") THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `valuation_subring fq (v:(((1->num)->real)#((1->num)->real)->bool)->bool)`
  (LABEL_TAC "h2") THENL
   [EXPAND_TAC "v" THEN MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION THEN
    EXISTS_TAC `fb:(((1->num)->B)#((1->num)->B)->bool)ring` THEN
    REWRITE_TAC[ETA_AX] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier fq
        ==> (laurent_coeffmap (rational_field,lz) (h:real->B) x IN
             laurent_gauss_ring (lz,wa) fb <=> x IN v)`
  (LABEL_TAC "h4") THENL
   [USE_THEN "vd" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,lz) (h:real->B)
      (laurent_const rational_field (ring_of_num rational_field p)) =
    laurent_const lz (ring_of_num lz p)`
  (LABEL_TAC "cp0") THENL
   [MP_TAC(ISPECL [`rational_field`; `lz:B ring`; `h:real->B`;
                   `ring_of_num rational_field p`] LAURENT_COEFFMAP_CONST) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; RING_OF_NUM] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    USE_THEN "hh" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const rational_field (ring_of_num rational_field p) IN
    (v:(((1->num)->real)#((1->num)->real)->bool)->bool)`
  (LABEL_TAC "h5") THENL
   [USE_THEN "vd" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [USE_THEN "fqk" MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM];
      USE_THEN "cp0" SUBST1_TAC THEN
      USE_THEN "cw" (MP_TAC o SPEC `ring_of_num (lz:B ring) p`) THEN
      ANTS_TAC THENL
       [USE_THEN "nw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN valuation_nonunits fq
              (v:(((1->num)->real)#((1->num)->real)->bool)->bool)
        ==> ?b. b IN v /\
                a = ring_mul fq
                     (laurent_const rational_field
                       (ring_of_num rational_field p)) b`
  (LABEL_TAC "h6") THENL
   [X_GEN_TAC `a:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:((1->num)->real)#((1->num)->real)->bool) IN v`
    (LABEL_TAC "av") THENL
     [USE_THEN "h2" (MP_TAC o el 1 o CONJUNCTS o
        MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "vd" (fun vd -> USE_THEN "av" (fun av ->
      STRIP_ASSUME_TAC(REWRITE_RULE[vd] av))) THEN
    USE_THEN "m1" (MP_TAC o SPEC
     `laurent_coeffmap (rational_field,lz) (h:real->B) a`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `xa:(1->num)->B`
     (X_CHOOSE_THEN `ya:(1->num)->B` ASSUME_TAC) o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`fq:(((1->num)->real)#((1->num)->real)->bool)ring`;
      `v:(((1->num)->real)#((1->num)->real)->bool)->bool`;
      `fb:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_gauss_ring (lz:B ring,wa) fb`;
      `laurent_coeffmap (rational_field,lz) (h:real->B)`;
      `a:((1->num)->real)#((1->num)->real)->bool`]
     VALUATION_NONUNITS_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "h1" (ACCEPT_TAC o el 2 o CONJUNCTS o
        REWRITE_RULE[field_extension]);
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      FIRST_ASSUM(fun th' -> MP_TAC(EQ_MP (SYM th) th'))) THEN
    DISCH_THEN(fun th -> USE_THEN "n1" (fun n1 ->
      ASSUME_TAC(MATCH_MP n1 th))) THEN
    MP_TAC(ISPECL
     [`p:num`; `lz:B ring`; `h:real->B`; `wa:B->bool`; `kf:C ring`;
      `pr:B->C`; `G:mat2->bool`;
      `a:((1->num)->real)#((1->num)->real)->bool`;
      `xa:(1->num)->B`; `ya:(1->num)->B`] INT_FORM_RATIO_GAUSS_RESIDUE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "fqc1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:((1->num)->real)#((1->num)->real)->bool`
     (X_CHOOSE_THEN `xb:(1->num)->B` (X_CHOOSE_THEN `yb:(1->num)->B`
       STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `b:((1->num)->real)#((1->num)->real)->bool` THEN
    CONJ_TAC THENL
     [USE_THEN "vd" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN
       `(b:((1->num)->real)#((1->num)->real)->bool) IN ring_carrier fq`
      ASSUME_TAC THENL
       [USE_THEN "fqc2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "m2" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`xb:(1->num)->B`; `yb:(1->num)->B`] THEN
      CONJ_TAC THENL
       [USE_THEN "fbm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "fqo" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const (lz:B ring) t IN
    valuation_nonunits fb (laurent_gauss_ring (lz,wa) fb)`
  (LABEL_TAC "h7") THENL
   [USE_THEN "n2" MATCH_MP_TAC THEN
    USE_THEN "cw" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL
     [USE_THEN "nw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC) THEN
    SUBGOAL_THEN `(pr:B->C) t = ring_0 kf` SUBST1_TAC THENL
     [USE_THEN "pker" (MP_TAC o SPEC `t:B`) THEN
      ANTS_TAC THENL
       [USE_THEN "nw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN
    USE_THEN "fk" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier lz /\ (e:B) IN ring_carrier lz`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "wc" MATCH_MP_TAC THENL
     [USE_THEN "nw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(laurent_const (lz:B ring) t = ring_0 fb)`
  (LABEL_TAC "h8") THENL
   [USE_THEN "fbo" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`lz:B ring`; `t:B`] LAURENT_CONST_EQ_0) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const (lz:B ring) e IN laurent_gauss_ring (lz,wa) fb`
  (LABEL_TAC "h9") THENL
   [USE_THEN "cw" (MP_TAC o SPEC `e:B`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_const (lz:B ring) e IN
      valuation_nonunits fb (laurent_gauss_ring (lz,wa) fb))`
  (LABEL_TAC "h10") THENL
   [DISCH_THEN(fun th -> USE_THEN "n1" (fun n1 ->
      MP_TAC(MATCH_MP n1 th))) THEN
    USE_THEN "cw" (MP_TAC o SPEC `e:B`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`kf:C ring`; `(pr:B->C) e`] LAURENT_CONST_EQ_0) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "prc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pker" (MP_TAC o SPEC `e:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow fb (laurent_const (lz:B ring) t) (p - 1) =
    ring_mul fb
     (laurent_coeffmap (rational_field,lz) (h:real->B)
       (laurent_const rational_field (ring_of_num rational_field p)))
     (laurent_const lz e)`
  (LABEL_TAC "h11") THENL
   [USE_THEN "fbo" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cp0" SUBST1_TAC THEN
    USE_THEN "ch" (fun th ->
      MP_TAC(SPECL [`t:B`; `p - 1`] (MATCH_MP RING_HOMOMORPHISM_POW th)) THEN
      MP_TAC(SPECL [`ring_of_num (lz:B ring) p`; `e:B`]
        (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    REWRITE_TAC[RING_OF_NUM] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < p - 1` (LABEL_TAC "h12") THENL
   [USE_THEN "pp" (MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier fb
        ==> ?c. (!i. i < p - 1 ==> c i IN ring_carrier fq) /\
                y = ring_sum fb {i | i < p - 1}
                     (\i. ring_mul fb
                            (laurent_coeffmap (rational_field,lz) (h:real->B)
                              (c i))
                            (ring_pow fb (laurent_const lz t) i))`
  (LABEL_TAC "h13") THENL
   [X_GEN_TAC `u:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `lz:B ring`; `h:real->B`; `zt:B`; `wa:B->bool`;
      `fq:(((1->num)->real)#((1->num)->real)->bool)ring`;
      `u:((1->num)->B)#((1->num)->B)->bool`]
     CYCLOTOMIC_BASE_CHANGE_SPAN) THEN
    IG_GAUSSRES_FOLD_TAC THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `c:num->((1->num)->real)#((1->num)->real)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "cq") SUBST1_TAC)) THEN
    EXISTS_TAC `c:num->((1->num)->real)#((1->num)->real)->bool` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "fbo" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN USE_THEN "fbs" MATCH_MP_TAC THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fbo" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [USE_THEN "fbm" MATCH_MP_TAC THEN USE_THEN "cq" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_POW THEN USE_THEN "fbc" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_coeffmap (rational_field,lz) (h:real->B)`;
    `fq:(((1->num)->real)#((1->num)->real)->bool)ring`;
    `fb:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `v:(((1->num)->real)#((1->num)->real)->bool)->bool`;
    `laurent_gauss_ring (lz:B ring,wa) fb`;
    `laurent_const rational_field (ring_of_num rational_field p)`;
    `laurent_const (lz:B ring) t`; `laurent_const (lz:B ring) e`; `p - 1`]
   VALUATION_EISENSTEIN_EXTENSION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:((1->num)->B)#((1->num)->B)->bool` o
    CONJUNCT1) THEN
  ANTS_TAC THENL
   [USE_THEN "m2" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:(1->num)->B`; `y:(1->num)->B`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:((1->num)->real)#((1->num)->real)->bool`
   (X_CHOOSE_THEN `z':((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "av") (CONJUNCTS_THEN2 (LABEL_TAC "zw")
       (LABEL_TAC "ze"))))) THEN
  USE_THEN "vd" (fun vd -> USE_THEN "av" (fun av ->
    STRIP_ASSUME_TAC(REWRITE_RULE[vd] av))) THEN
  USE_THEN "m1" (MP_TAC o SPEC
   `laurent_coeffmap (rational_field,lz) (h:real->B) a`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xa:(1->num)->B`
   (X_CHOOSE_THEN `ya:(1->num)->B` ASSUME_TAC) o CONJUNCT2) THEN
  USE_THEN "m1" (MP_TAC o SPEC `z':((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x':(1->num)->B`
     (X_CHOOSE_THEN `y':(1->num)->B` ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`a:((1->num)->real)#((1->num)->real)->bool`;
    `xa:(1->num)->B`; `ya:(1->num)->B`;
    `z':((1->num)->B)#((1->num)->B)->bool`;
    `x':(1->num)->B`; `y':(1->num)->B`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "fqc1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "fbl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "ze" MP_TAC THEN
    USE_THEN "fbo" (fun th -> REWRITE_TAC[th])]);;

(* ========================================================================= *)
(* Section 6. The residues of the Gauss ring lie in the field of             *)
(* q-expansions over the residue field.                                      *)
(* ========================================================================= *)

let GAUSS_REDUCTION_MEM_QEXP_FUNCTION_FIELD_C = prove
 (`!p (lz:B ring) (h:real->B) zt wa (kf:C ring) (pr:B->C) G z x y.
        cyclotomic_dvr_setting p (lz,h) zt wa /\
        valuation_residue_map (lz,wa) (kf,pr) /\
        ring_mat2 (&1) (&1) (&0) (&1) IN G /\
        z IN ring_carrier(laurent_base_change (rational_field,lz) h
                           (qexp_function_field_c rational_field G)) /\
        laurent_gauss_presentation (lz,wa) z (x,y)
        ==> ring_div (laurent_field kf) (laurent_embed kf (pr o x))
                     (laurent_embed kf (pr o y)) IN
            ring_carrier(qexp_function_field_c kf G)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cs rm tg zf pz" THEN
  USE_THEN "cs" (fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i
      (CONJUNCTS(REWRITE_RULE[cyclotomic_dvr_setting] th))))
     ["pp",0; "fl",1; "hh",3; "vs",7; "pn",9]) THEN
  USE_THEN "cs" (LABEL_TAC "tn" o CONJUNCT1 o
    MATCH_MP CYCLOTOMIC_DVR_SETTING_EISENSTEIN) THEN
  SUBGOAL_THEN `ring_char (kf:C ring) = p` (LABEL_TAC "ck") THENL
   [MATCH_MP_TAC(ISPECL
     [`lz:B ring`; `wa:B->bool`; `kf:C ring`; `pr:B->C`; `p:num`]
     VALUATION_RESIDUE_MAP_CHAR) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `lz:B ring`; `h:real->B`; `zt:B`; `wa:B->bool`; `kf:C ring`;
    `pr:B->C`; `G:mat2->bool`; `z:((1->num)->B)#((1->num)->B)->bool`;
    `x:(1->num)->B`; `y:(1->num)->B`] GAUSS_REDUCTION_DECOMPOSITION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:((1->num)->real)#((1->num)->real)->bool`
   (X_CHOOSE_THEN `xa:(1->num)->B` (X_CHOOSE_THEN `ya:(1->num)->B`
     (X_CHOOSE_THEN `z':((1->num)->B)#((1->num)->B)->bool`
       (X_CHOOSE_THEN `x':(1->num)->B` (X_CHOOSE_THEN `y':(1->num)->B`
         (fun th ->
            let cs = CONJUNCTS th in
            MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
             ["ar",0; "pa",1; "zc",2; "pz1",3; "ze",4]))))))) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,lz) (h:real->B) a IN
    ring_carrier(laurent_field lz)`
  (LABEL_TAC "cac") THENL
   [MP_TAC(ISPECL [`rational_field`; `lz:B ring`; `h:real->B`;
                   `a:((1->num)->real)#((1->num)->real)->bool`]
      LAURENT_COEFFMAP) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MP_TAC(ISPECL [`rational_field`; `G:mat2->bool`]
        INT_FORM_RATIOS_C_SUBSET_LAURENT_FIELD) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`lz:B ring`; `wa:B->bool`; `kf:C ring`; `pr:B->C`;
    `ring_sub lz (ring_1 lz) (zt:B)`;
    `z':((1->num)->B)#((1->num)->B)->bool`;
    `x':(1->num)->B`; `y':(1->num)->B`]
   LAURENT_GAUSS_RESIDUE_NONUNIT_MUL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ptz") (LABEL_TAC "rtz")) THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field lz)
      (laurent_const lz (ring_sub lz (ring_1 lz) (zt:B))) z' IN
    ring_carrier(laurent_field lz)`
  (LABEL_TAC "tzc") THENL
   [MP_TAC(ISPEC `lz:B ring` LRF_BASICS) THEN
    USE_THEN "fl" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
    MATCH_MP_TAC RING_MUL THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MP_TAC(ISPEC `lz:B ring` LAURENT_CONST) THEN
    USE_THEN "fl" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    USE_THEN "vs" (fun th ->
      let cs = CONJUNCTS(MATCH_MP VALUATION_NONUNITS_CLAUSES th) in
      MP_TAC(el 0 cs) THEN MP_TAC(el 1 cs)) THEN
    USE_THEN "tn" MP_TAC THEN REWRITE_TAC[subring_of] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`lz:B ring`; `wa:B->bool`; `kf:C ring`; `pr:B->C`;
    `laurent_coeffmap (rational_field,lz) (h:real->B) a`;
    `xa:(1->num)->B`; `ya:(1->num)->B`;
    `ring_mul (laurent_field lz)
       (laurent_const lz (ring_sub lz (ring_1 lz) (zt:B))) z'`;
    `poly_mul lz (poly_const lz (ring_sub lz (ring_1 lz) (zt:B)))
              (x':(1->num)->B)`;
    `poly_mul (lz:B ring) (poly_1 lz) (y':(1->num)->B)`]
   LAURENT_GAUSS_RESIDUE_ADD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "ze" (SUBST1_TAC o SYM) THEN
  USE_THEN "rtz" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`lz:B ring`; `wa:B->bool`; `kf:C ring`; `pr:B->C`;
    `laurent_coeffmap (rational_field,lz) (h:real->B) a`;
    `xa:(1->num)->B`; `ya:(1->num)->B`]
   LAURENT_GAUSS_RESIDUE_IN_CARRIER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_ADD_RZERO th]) THEN
  MP_TAC(ISPECL
   [`lz:B ring`; `wa:B->bool`; `kf:C ring`; `pr:B->C`;
    `z:((1->num)->B)#((1->num)->B)->bool`;
    `x:(1->num)->B`; `y:(1->num)->B`]
   LAURENT_GAUSS_RESIDUE_PRESENTATION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "ze" SUBST1_TAC THEN MATCH_MP_TAC RING_ADD THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `lz:B ring`; `h:real->B`; `wa:B->bool`; `kf:C ring`;
    `pr:B->C`; `G:mat2->bool`;
    `a:((1->num)->real)#((1->num)->real)->bool`;
    `xa:(1->num)->B`; `ya:(1->num)->B`] INT_FORM_RATIO_GAUSS_RESIDUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

(* ========================================================================= *)
(* Section 7. Every element of the field of q-expansions over the residue    *)
(* field is a residue (for a residue map onto kf; any valuation ring w that  *)
(* is a discrete valuation ring).                                            *)
(* ========================================================================= *)

let QEXP_GAUSS_RESIDUE_IMAGE_SUBFIELD = prove
 (`!(k:A ring) w (kf:C ring) pr G.
        valuation_subring k w /\ DVR(subring_generated k w) /\
        valuation_residue_map (k,w) (kf,pr)
        ==> IMAGE (laurent_gauss_residue (k,w) (kf,pr))
                  (laurent_gauss_ring (k,w) (qexp_function_field_c k G))
            subfield_of laurent_field kf`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs dv rm" THEN
  SUBGOAL_THEN `field (kf:C ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_residue_map]; ALL_TAC] THEN
  MP_TAC(ISPEC `kf:C ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:A ring) G`;
    `laurent_gauss_ring (k:A ring,w) (qexp_function_field_c k G)`;
    `laurent_field (kf:C ring)`;
    `laurent_gauss_residue (k:A ring,w) (kf:C ring,pr)`]
   VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_GAUSS_VALUATION_SUBRING THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_HOMOMORPHISM THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `a:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
       int_form_ratios_c k G`] LAURENT_GAUSS_RING_NONUNITS) THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `a:((1->num)->A)#((1->num)->A)->bool`) THEN
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

let QEXP_GAUSS_RESIDUE_SURJECTIVE = prove
 (`!(k:A ring) w (kf:C ring) pr G zb.
        valuation_subring k w /\ DVR(subring_generated k w) /\
        valuation_residue_map (k,w) (kf,pr) /\
        IMAGE pr w = ring_carrier kf /\
        zb IN ring_carrier(qexp_function_field_c kf G)
        ==> ?z x y.
              z IN ring_carrier(qexp_function_field_c k G) /\
              laurent_gauss_presentation (k,w) z (x,y) /\
              ring_div (laurent_field kf) (laurent_embed kf (pr o x))
                       (laurent_embed kf (pr o y)) = zb`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs dv rm on zb" THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (kf:C ring) /\ (w:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; valuation_residue_map]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (kf:C ring) G) SUBSET
    IMAGE (laurent_gauss_residue (k:A ring,w) (kf,pr))
          (laurent_gauss_ring (k,w) (qexp_function_field_c k G))`
  MP_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC QEXP_GAUSS_RESIDUE_IMAGE_SUBFIELD THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "on" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `laurent_const (k:A ring) a` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_CONST THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN CONJ_TAC THENL
       [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[LAURENT_CONST];
          REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
          MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC];
        MAP_EVERY EXISTS_TAC
         [`poly_const (k:A ring) a:(1->num)->A`;
          `poly_1 (k:A ring):(1->num)->A`] THEN
        MATCH_MP_TAC LAURENT_GAUSS_PRESENTATION_CONST THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    X_GEN_TAC `xr:((1->num)->C)#((1->num)->C)->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `wt:num` (X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
       (X_CHOOSE_THEN `pg:(1->num)->int` (fun th ->
          let cs = CONJUNCTS th in
          MAP_EVERY ASSUME_TAC (butlast cs) THEN
          SUBST1_TAC (last cs))))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
                   `pf:(1->num)->int`; `pg:(1->num)->int`]
      INT_RATIO_GAUSS_PRESENTATION) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `ring_div (laurent_field (k:A ring)) (int_series_c k pf)
               (int_series_c k pg)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_DIV THEN
        ASM_SIMP_TAC[INT_SERIES_C_IN_LAURENT_FIELD];
        REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
        MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
        MAP_EVERY EXISTS_TAC
         [`wt:num`; `f:complex->complex`; `g:complex->complex`] THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY EXISTS_TAC
       [`\m:1->num. ring_of_int (k:A ring) (pf m)`;
        `\m:1->num. ring_of_int (k:A ring) (pg m)`] THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `zb:((1->num)->C)#((1->num)->C)->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:((1->num)->A)#((1->num)->A)->bool`
   (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
  REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:(1->num)->A`
     (X_CHOOSE_THEN `y:(1->num)->A` ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`z:((1->num)->A)#((1->num)->A)->bool`; `x:(1->num)->A`;
    `y:(1->num)->A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_PRESENTATION THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`;
    `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
     int_form_ratios_c k G`] RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The same in the cyclotomic setting, for the base change of the field      *)
(* over the rationals.                                                       *)
let GAUSS_REDUCTION_SURJECTIVE_QEXP_FUNCTION_FIELD_C = prove
 (`!p (lz:B ring) (h:real->B) zt wa (kf:C ring) (pr:B->C) G zb.
        cyclotomic_dvr_setting p (lz,h) zt wa /\
        valuation_residue_map (lz,wa) (kf,pr) /\
        IMAGE pr wa = ring_carrier kf /\
        zb IN ring_carrier(qexp_function_field_c kf G)
        ==> ?z x y.
              z IN ring_carrier(laurent_base_change (rational_field,lz) h
                                 (qexp_function_field_c rational_field G)) /\
              laurent_gauss_presentation (lz,wa) z (x,y) /\
              ring_div (laurent_field kf) (laurent_embed kf (pr o x))
                       (laurent_embed kf (pr o y)) = zb`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cyclotomic_dvr_setting] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC QEXP_GAUSS_RESIDUE_SURJECTIVE THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 8. The levels Gamma_1(L).                                         *)
(* ========================================================================= *)

let GAUSS_REDUCTION_MEM_X1_LEVEL = prove
 (`!p L (lz:B ring) (h:real->B) zt wa (kf:C ring) (pr:B->C) z x y.
        cyclotomic_dvr_setting p (lz,h) zt wa /\
        valuation_residue_map (lz,wa) (kf,pr) /\
        z IN ring_carrier(laurent_base_change (rational_field,lz) h
                           (x1_function_field L)) /\
        laurent_gauss_presentation (lz,wa) z (x,y)
        ==> ring_div (laurent_field kf) (laurent_embed kf (pr o x))
                     (laurent_embed kf (pr o y)) IN
            ring_carrier(x1_function_field_c kf L)`,
  REWRITE_TAC[x1_function_field; x1_function_field_c] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GAUSS_REDUCTION_MEM_QEXP_FUNCTION_FIELD_C THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `lz:B ring`; `h:real->B`; `zt:B`; `wa:B->bool`;
    `z:((1->num)->B)#((1->num)->B)->bool`] THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION]);;

the_interface := mg_ig_gaussres_saved_interface;;
type_invention_error := mg_ig_gaussres_saved_tie;;
