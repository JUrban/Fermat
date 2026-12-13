(* ========================================================================= *)
(* The field of the level M inside k((t)): general lemmas.                   *)
(*                                                                           *)
(* Images of integer power series in k((t)) (int_series_c) of products and   *)
(* powers; products and powers of forms on Gamma_1(M) with integral          *)
(* q-expansions; the Eisenstein series of level one as forms on Gamma_1(M);  *)
(* orders of x - c at a place where x - a vanishes; the operations of the    *)
(* field of the level M and its structure as a function field in j over an   *)
(* algebraically closed field of constants; the integral q-expansion of      *)
(* Delta as the series X * etaunit, which is not 0 over any field; the       *)
(* ratio x^12 / Delta for the image x of a form of weight one.               *)
(*                                                                           *)
(* No statement here rests on a hypothesis. The texts are read under         *)
(* prioritize_num with type_invention_error on; the interface is restored    *)
(* at the end.                                                               *)
(* ========================================================================= *)

let mg_ig_x1base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ffk_index.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Elliptic/diophantine.ml";;
type_invention_error := false;;
needs "Elliptic/nfdioph.ml";;
type_invention_error := false;;
needs "Elliptic/nfheight.ml";;
type_invention_error := false;;
needs "Elliptic/ecisog.ml";;
type_invention_error := false;;
needs "Elliptic/mordell.ml";;
type_invention_error := false;;
needs "Elliptic/nagell.ml";;
type_invention_error := false;;
needs "Elliptic/flt4.ml";;
type_invention_error := false;;
needs "Elliptic/ecreduce.ml";;
type_invention_error := false;;
needs "Elliptic/congruent.ml";;
type_invention_error := false;;
needs "Elliptic/eisenstein.ml";;
type_invention_error := false;;
needs "Elliptic/flt3.ml";;
type_invention_error := false;;
needs "Elliptic/euler.ml";;
type_invention_error := false;;
needs "Elliptic/eds.ml";;
type_invention_error := false;;
needs "Elliptic/mwheight.ml";;
type_invention_error := false;;
needs "Elliptic/descent2.ml";;
type_invention_error := false;;
needs "Elliptic/posdef.ml";;
type_invention_error := false;;
needs "Elliptic/descent3.ml";;
type_invention_error := false;;
needs "Elliptic/ecrank.ml";;
type_invention_error := false;;
needs "Elliptic/ectorsion.ml";;
type_invention_error := false;;
needs "Elliptic/mordellweil.ml";;
type_invention_error := false;;
needs "Elliptic/nfmw.ml";;
type_invention_error := false;;
needs "Elliptic/nfcanheight.ml";;
type_invention_error := false;;
needs "Elliptic/edsval.ml";;
type_invention_error := false;;
needs "Elliptic/frey.ml";;
type_invention_error := false;;
needs "Elliptic/minimal.ml";;
type_invention_error := false;;
needs "Elliptic/mordell3.ml";;
type_invention_error := false;;
needs "Elliptic/sylvester.ml";;
type_invention_error := false;;
needs "Elliptic/kodaira.ml";;
type_invention_error := false;;
needs "Elliptic/nfreduce.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "Algebra/powseries.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Elliptic/formalgroup.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ectatepar.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Elliptic/ecaddlaws.ml";;
type_invention_error := false;;
needs "Elliptic/ectateseries.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_tateformal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eisen4.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tatej.ml";;
type_invention_error := false;;
needs "FLT/modcurve_diffqexp.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/fourier.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_theta.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_thetaeta.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "FLT/modcurve_starbank.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_zetaeven.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_eisint.ml";;
type_invention_error := false;;
needs "FLT/modcurve_thetaj.ml";;
type_invention_error := mg_ig_x1base_saved_tie;;

let mg_ig_x1base_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Images of integer series, products and powers of forms with integral      *)
(* q-expansions.                                                             *)
(* ------------------------------------------------------------------------- *)

(* An integer series that is 1 modulo the characteristic has the image 1.    *)
let INT_SERIES_C_EQ_1 = prove
 (`!(k:A ring) (p:(1->num)->int).
        field k /\
        (!m. ring_of_int k (p m) =
             if m one = 0 then ring_1 k else ring_0 k)
        ==> int_series_c k p = ring_1 (laurent_field k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o el 2 o CONJUNCTS) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[INT_SERIES_C] THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES; poly_1; poly_const; monomial_1;
                  FUN_EQ_THM; FORALL_ONE_THM]);;

(* Every integer series in one variable lies in the ring of power series.   *)
let INT_POWSER1_IN_CARRIER = prove
 (`!p:(1->num)->int. p IN ring_carrier(powser_ring integer_ring (:1))`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; INTEGER_RING;
              IN_UNIV; SUBSET_UNIV; INFINITE] THEN
  MESON_TAC[HAS_SIZE_1; HAS_SIZE; FINITE_SUBSET; SUBSET_UNIV]);;

(* The image of a power of an integer series.                                *)
let INT_SERIES_C_POW = prove
 (`!(k:A ring) (p:(1->num)->int) n.
        field k
        ==> int_series_c k
              (ring_pow (powser_ring integer_ring (:1)) p n) =
            ring_pow (laurent_field k) (int_series_c k p) n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INT_SERIES_C_RING_HOMOMORPHISM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  SIMP_TAC[INT_POWSER1_IN_CARRIER]);;

(* The q-expansion of E6 = eisenstein_e 6 is integral: 1 - 504 sum           *)
(* sigma_5(n) q^n.                                                           *)
let IS_INTEGRAL_QEXP_EISNORM_6_SIGMA = prove
 (`is_integral_qexp (eisenstein_e 6)
     (\m:1->num. if m one =
      0 then &1 else --(&504 * &(divisor_sum 5 (m one))))`,
  REWRITE_TAC[IS_INTEGRAL_QEXP; QCOEFF_E6_SIGMA] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[int_of_num_th; int_neg_th; int_mul_th]);;

(* Products and powers of forms on Gamma_1(M) with integral q-expansions.    *)
let INT_FORM_PRODUCT_GAMMA1 = prove
 (`!M k l f g (pf:(1->num)->int) (pg:(1->num)->int).
        modular_form k (congruence_subgroup_1 M) f /\
            modular_form l (congruence_subgroup_1 M) g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg
        ==> modular_form (k + l) (congruence_subgroup_1 M) (\z. f z * g z) /\
            is_integral_qexp (\z. f z * g z)
              (ring_mul (powser_ring integer_ring (:1)) pf pg)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                   `pf:(1->num)->int`; `pg:(1->num)->int`]
      IS_INTEGRAL_QEXP_MUL_QEXP1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]] THEN
    ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW;
                  CONGRUENCE_SUBGROUP_1_TRANSLATION]]);;

let INT_FORM_POW_GAMMA1 = prove
 (`!M k f (pf:(1->num)->int) n.
        modular_form k (congruence_subgroup_1 M) f /\ is_integral_qexp f pf
        ==> modular_form (n * k) (congruence_subgroup_1 M) (\z. f z pow n) /\
            is_integral_qexp (\z. f z pow n)
              (ring_pow (powser_ring integer_ring (:1)) pf n)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_POW THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:complex->complex`; `pf:(1->num)->int`; `n:num`]
      FFK_IS_INTEGRAL_QEXP_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]] THEN
    ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW;
                  CONGRUENCE_SUBGROUP_1_TRANSLATION]]);;

(* The image of a product of integer series.                                 *)
let INT_SERIES_C_PRODUCT = prove
 (`!(k:A ring) (p:(1->num)->int) (q:(1->num)->int).
        field k
        ==> int_series_c k
              (ring_mul (powser_ring integer_ring (:1)) p q) =
            ring_mul (laurent_field k)
              (int_series_c k p) (int_series_c k q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INT_SERIES_C_RING_HOMOMORPHISM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  SIMP_TAC[INT_POWSER1_IN_CARRIER]);;

(* The Eisenstein series of level one as forms on Gamma_1(M).                *)
let EISNORM_MODULAR_FORM_GAMMA1 = prove
 (`!M k. 4 <= k /\ EVEN k
  ==> modular_form k (congruence_subgroup_1 M) (eisenstein_e k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT] THEN
  MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
  EXISTS_TAC `group_carrier modular_group` THEN
  REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GSYM MODULAR_FORM_ALT] THEN
  MATCH_MP_TAC EISNORM_MODULAR_FORM THEN ASM_REWRITE_TAC[]);;

(* At a place where x - a has positive order, x - b is a unit for every      *)
(* constant b other than a.                                                  *)
let CURVE_ORD_SUB_CONST_OTHER = prove
 (`!k l (h:A->B) w x a b.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        x IN ring_carrier l /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = b) /\ &0 < curve_ord l w (ring_sub l x (h a))
        ==> ~(ring_sub l x (h b) = ring_0 l) /\
            curve_ord l w (ring_sub l x (h b)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ h b IN ring_carrier l /\
    ring_sub k a b IN ring_carrier k /\ ~(ring_sub k a b = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l x ((h:A->B) a) = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `&0 < curve_ord l w (ring_sub l x ((h:A->B) a))` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) (ring_sub k a b) IN ring_carrier l /\
    ~(h (ring_sub k a b) = ring_0 l) /\
    curve_ord l w (h (ring_sub k a b)) = &0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
      MATCH_MP_TAC CURVE_ORD_CONST THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l x ((h:A->B) b) =
    ring_add l (h (ring_sub k a b)) (ring_sub l x (h a))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    MAP_EVERY UNDISCH_TAC
     [`(h:A->B) a IN ring_carrier l`; `(h:A->B) b IN ring_carrier l`;
      `(x:B) IN ring_carrier l`] THEN
    SPEC_TAC(`(h:A->B) a`,`u:B`) THEN SPEC_TAC(`(h:A->B) b`,`v:B`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `(h:A->B) (ring_sub k a b)`; `ring_sub l x ((h:A->B) a)`]
   CURVE_ORD_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_ADD_EQ_0; RING_SUB] THEN DISCH_TAC THEN
  UNDISCH_TAC `&0 < curve_ord l w (ring_sub l x ((h:A->B) a))` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `(h:A->B) (ring_sub k a b)`] CURVE_ORD_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_LT_REFL]);;

(* At a place where x - a has positive order, x is integral.                 *)
let CURVE_ORD_NONNEG_OF_SUB_CONST_POS = prove
 (`!k l (h:A->B) w x a.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        x IN ring_carrier l /\ a IN ring_carrier k /\
        &0 < curve_ord l w (ring_sub l x (h a))
        ==> &0 <= curve_ord l w x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  ASM_CASES_TAC `a:A = ring_0 k` THENL
   [UNDISCH_TAC `&0 < curve_ord l w (ring_sub l x ((h:A->B) a))` THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN INT_ARITH_TAC;
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `a:A`;
      `ring_0 k:A`] CURVE_ORD_SUB_CONST_OTHER) THEN
    ASM_SIMP_TAC[RING_0; RING_SUB_RZERO] THEN INT_ARITH_TAC]);;

(* The order of a product of the x - b over a finite set of constants.       *)
let CURVE_ORD_PRODUCT_SUB_CONST = prove
 (`!k l (h:A->B) w x a.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        x IN ring_carrier l /\ a IN ring_carrier k /\
        &0 < curve_ord l w (ring_sub l x (h a))
        ==> !s. FINITE s
                ==> s SUBSET ring_carrier k
                    ==> ring_product l s (\b. ring_sub l x (h b)) IN
                        ring_carrier l /\
                        ~(ring_product l s (\b. ring_sub l x (h b)) =
                          ring_0 l) /\
                        curve_ord l w
                          (ring_product l s (\b. ring_sub l x (h b))) =
                        if a IN s then curve_ord l w (ring_sub l x (h a))
                        else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; NOT_IN_EMPTY; RING_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN ASM_MESON_TAC[CURVE_ORD_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `s:A->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub l x ((h:A->B) b) IN ring_carrier l /\
    ~(ring_sub l x (h b) = ring_0 l) /\
    curve_ord l w (ring_sub l x (h b)) =
    if a = b then curve_ord l w (ring_sub l x (h a)) else &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUB; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_CASES_TAC `a:A = b` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `&0 < curve_ord l w (ring_sub l x ((h:A->B) a))` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_ORD_SUB_CONST_OTHER THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `a:A`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `ring_sub l x ((h:A->B) b)`;
    `ring_product l s (\b. ring_sub l x ((h:A->B) b))`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN ASM_CASES_TAC `a:A = b` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* A function that is transcendental over an algebraically closed field of   *)
(* constants takes every value at some place.                                *)
let CURVE_PLACE_ZERO_EXISTS_ALGCLOSED = prove
 (`!k l (h:A->B) x a.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        a IN ring_carrier k
        ==> ?w. curve_place (k,l) h w /\
                &0 < curve_ord l w (ring_sub l x (h a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`]
    CURVE_ZEROS_SUM_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "mem") (LABEL_TAC "sum")))) THEN
  ASM_CASES_TAC `s:(B->bool)->bool = {}` THENL
   [REMOVE_THEN "sum" MP_TAC THEN
    ASM_REWRITE_TAC[ISUM_CLAUSES; INT_OF_NUM_EQ] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`I:B->B`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`] EXTENSION_DEGREE_EQ_0) THEN
    ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    ASM_SMT_TAC[]]);;

let X1_FIELD_OPS = prove
 (`!(k:A ring) M.
        ring_0 (x1_function_field_c k M) = ring_0 (laurent_field k) /\
        ring_1 (x1_function_field_c k M) = ring_1 (laurent_field k) /\
        ring_neg (x1_function_field_c k M) = ring_neg (laurent_field k) /\
        ring_add (x1_function_field_c k M) = ring_add (laurent_field k) /\
        ring_mul (x1_function_field_c k M) = ring_mul (laurent_field k) /\
        ring_pow (x1_function_field_c k M) = ring_pow (laurent_field k) /\
        ring_sub (x1_function_field_c k M) = ring_sub (laurent_field k)`,
  REWRITE_TAC[x1_function_field_c; QEXP_FIELD_OPS; FUN_EQ_THM; ring_sub]);;

let X1_FIELD_RING_PRODUCT = prove
 (`!(k:A ring) M s (g:K->((1->num)->A)#((1->num)->A)->bool).
        (!i. i IN s ==> g i IN ring_carrier(x1_function_field_c k M))
        ==> ring_product (x1_function_field_c k M) s g =
            ring_product (laurent_field k) s g`,
  REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)
   [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  SIMP_TAC[RING_PRODUCT_SUBRING_GENERATED; SUBRING_SUBFIELD_GENERATED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

(* Over an algebraically closed field the field of the level M is a function *)
(* field in the variable j (theorems of FLT/mg_ffk_index.ml and              *)
(* FLT/mg_ffk_bc.ml).                                                        *)
let X1_FIELD_FUNCTION_FIELD = prove
 (`!(k:A ring) M.
        algebraically_closed_field k /\ ~(M = 0)
        ==> field (x1_function_field_c k M) /\
            field_extension (k,x1_function_field_c k M) (laurent_const k) /\
            modular_jq k IN ring_carrier(x1_function_field_c k M) /\
            transcendental_over (k,x1_function_field_c k M)
              (laurent_const k) (modular_jq k) /\
            finite_extension
             (subfield_generated (x1_function_field_c k M)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              x1_function_field_c k M) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[x1_function_field_c] THEN
  MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `sl2_t IN congruence_subgroup_1 M` ASSUME_TAC THENL
   [REWRITE_TAC[sl2_t; IN_GAMMA1] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_1 M`]
    EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1]);;

(* A function that is transcendental over the constants is no constant.      *)
let TRANSCENDENTAL_SUB_CONST_NONZERO = prove
 (`!k l (h:A->B) x c.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        c IN ring_carrier k
        ==> ~(ring_sub l x (h c) = ring_0 l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[transcendental_over] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_MESON_TAC[ALGEBRAIC_OVER_IMAGE]);;

let DELTA_ETAUNIT_COEFF = prove
 (`!n. real_of_int
        (ring_mul (powser_ring integer_ring {0:num})
           (poly_var integer_ring 0) modular_etaunit
           (\i. if i = 0 then n else 0)) =
       if n = 0 then &0 else rpowser_pow dedekind_eta_unit 24 (n - 1)`,
  SIMP_TAC[TATEJ_RC_MUL_AT; POWSER_VAR; IN_SING; TATEJ_ETAUNIT_CARRIER] THEN
  REWRITE_TAC[TATEJ_RC_CLAUSES; TATEJ_RC_ETAUNIT; ETA_AX] THEN
  REWRITE_TAC[TATEJ_RPOWSER_MUL_MONO; REAL_MUL_LID] THEN
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`]);;

let IS_INTEGRAL_QEXP_MF_DELTA_ETAUNIT = prove
 (`is_integral_qexp modular_discriminant
     (\m:1->num. ring_mul (powser_ring integer_ring {0:num})
                   (poly_var integer_ring 0) modular_etaunit
                   (\i. if i = 0 then m one else 0))`,
  REWRITE_TAC[IS_INTEGRAL_QEXP; QCOEFF_DELTA_ETA; DELTA_ETAUNIT_COEFF]);;

let INT_SERIES_C_DELTA_OFINT = prove
 (`!k:A ring.
        int_series_c k
         (\m:1->num. ring_mul (powser_ring integer_ring {0:num})
                       (poly_var integer_ring 0) modular_etaunit
                       (\i. if i = 0 then m one else 0)) =
        laurent_ofint k
         (ring_mul (powser_ring integer_ring {0:num})
            (poly_var integer_ring 0) modular_etaunit)`,
  REWRITE_TAC[INT_SERIES_C; laurent_ofint]);;

(* The series of Delta is not 0 over any field.                              *)
let LAURENT_OFINT_DELTA_NONZERO = prove
 (`!k:A ring.
        field k
        ==> ~(laurent_ofint k
               (ring_mul (powser_ring integer_ring {0:num})
                  (poly_var integer_ring 0) modular_etaunit) =
              ring_0 (laurent_field k))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_JQ_MUL_DELTA_OFINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[GSYM IMP_CONJ_ALT; TAUT `p ==> ~q <=> q ==> ~p`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[FIELD_POW_EQ_0; LAURENT_OFINT_COEFF] THEN ARITH_TAC);;

(* The elements of the identity lie in the field of the level M: the        *)
(* constant 1728, the factors j - a, the ratio x^12 / Delta for the image x  *)
(* of a form of weight one.                                                  *)
let X1_FIELD_SUB_CONST = prove
 (`!(k:A ring) M a.
        algebraically_closed_field k /\ ~(M = 0) /\ a IN ring_carrier k
        ==> ring_sub (laurent_field k) (modular_jq k) (laurent_const k a) IN
            ring_carrier (x1_function_field_c k M) /\
            ~(ring_sub (laurent_field k) (modular_jq k) (laurent_const k a) =
              ring_0 (laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x1_function_field_c (k:A ring) M`; `laurent_const (k:A ring)`;
    `modular_jq (k:A ring)`; `a:A`] TRANSCENDENTAL_SUB_CONST_NONZERO) THEN
  ASM_REWRITE_TAC[X1_FIELD_OPS] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`x1_function_field_c (k:A ring) M`; `modular_jq (k:A ring)`;
    `laurent_const (k:A ring) a`] RING_SUB) THEN
  REWRITE_TAC[X1_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                RING_HOMOMORPHISM_IN_CARRIER]);;

let X1_FIELD_DIV_DELTA = prove
 (`!(kf:C ring) M f pf.
        field kf /\ modular_form 1 (congruence_subgroup_1 M) f /\
            is_integral_qexp f pf
        ==> ring_div (laurent_field kf)
              (ring_pow (laurent_field kf) (int_series_c kf pf) 12)
              (int_series_c kf
                (\m:1->num. ring_mul (powser_ring integer_ring {0:num})
                              (poly_var integer_ring 0) modular_etaunit
                              (\i. if i = 0 then m one else 0))) IN
            ring_carrier (x1_function_field_c kf M)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM INT_SERIES_C_POW] THEN
  REWRITE_TAC[x1_function_field_c] THEN
  MATCH_MP_TAC INT_FORM_RATIOS_C_SUBSET_QEXP_FIELD THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
  MAP_EVERY EXISTS_TAC
   [`12`; `\z:complex. (f:complex->complex) z pow 12`; `modular_discriminant`]
   THEN
  MP_TAC(ISPECL [`M:num`; `1`; `f:complex->complex`; `pf:(1->num)->int`;
                 `12`] INT_FORM_POW_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_MF_DELTA_ETAUNIT;
                  INT_SERIES_C_DELTA_OFINT] THEN
  ASM_SIMP_TAC[LAURENT_OFINT_DELTA_NONZERO] THEN
  REWRITE_TAC[MODULAR_FORM_ALT] THEN
  MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
  EXISTS_TAC `group_carrier modular_group` THEN
  REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GSYM MODULAR_FORM_ALT] THEN
  SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; DELTA_CUSP_FORM]);;

the_interface := mg_ig_x1base_saved_interface;;
type_invention_error := mg_ig_x1base_saved_tie;;
