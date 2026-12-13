(* ========================================================================= *)
(* The Weber functions of the Tate curve at a point of order M in the        *)
(* function field of X_1(M), and the diamond automorphisms on them.          *)
(*                                                                           *)
(* Second file of two (after FLT/mg_tate_fourier.ml).                        *)
(*                                                                           *)
(* The theorems are C4_MUL_TORICPOINT_FST_DIV_C6_MEM_QEXP_FIELD_GAMMA1 and   *)
(* EXISTS_QEXP_FIELD_GAMMAH_BOT_EQ_TORICPOINT_POW.                           *)
(*                                                                           *)
(* For a field k with an element zt of order M >= 2 and x = x(zt^s) the      *)
(* x-coordinate of the toric point of zt^s on the Tate curve over k((q)),    *)
(* M not dividing s, the two Laurent series                                  *)
(*   c4 (1 + 12 x) / c6   and   (x + 6 x^2 + 2 a4) / c4                      *)
(* lie in the q-expansion function field of Gamma_1(M) over k, and an action *)
(* rho of Gamma_0(M) on that field by diamond pullbacks sends the series of  *)
(* zt^t to those of zt^t' when t' d = t mod M, d the lower right entry.      *)
(*                                                                           *)
(* Route. c4 = E_4 and c6 = -E_6 as images of integer series                 *)
(* (MODULAR_TATELAURENT_C4 of FLT/modcurve_eisen4.ml; MODULAR_TATELAURENT_   *)
(* C6 here from MODULAR_TATEPOWSER_C6 of FLT/modcurve_cuspcoeff.ml). The     *)
(* two identities of the previous file give                                  *)
(*   c4 (1 + 12 x) / c6 = -(1/M^3) sum_c zt^(s c) (E_4 b_c / E_6),           *)
(*   (x + 6 x^2 + 2 a4) / c4 = (1/M^5) sum_c zt^(s c) (d_c / E_4),           *)
(* where E_4 b_c / E_6 and d_c / E_4 are ratios of forms on Gamma_1(M) with  *)
(* integral q-expansions (E_4 B_c and E_6 of weight 6, D_c and E_4 of weight *)
(* 4): elements of the field. A diamond pullback sends the ratio for c to    *)
(* the ratio for c d (the forms B_c, D_c are permuted by Gamma_0(M)), and    *)
(* reindexing the sum by c -> d c gives the claim.                           *)
(*                                                                           *)
(* Numeral priorities: num, complex, real, int from the top, pinned after    *)
(* the needs lines; the needed files are read with type_invention_error      *)
(* off, the text below with it on; the interface and the flag are restored   *)
(* at the end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

let mg_tate_weber_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tate_fourier.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Elliptic/ecjinv.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Library/sl2z.ml";;
type_invention_error := false;;
needs "Algebra/hopf.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqcoeff.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frobplaces.ml";;
type_invention_error := false;;
needs "FLT/modcurve_qexpfrobplace.ml";;
type_invention_error := false;;
needs "FLT/modcurve_qexparithfrob.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/ecdivpoly.ml";;
type_invention_error := false;;
needs "FLT/ecedsnet.ml";;
type_invention_error := false;;
needs "FLT/ecdivmul.ml";;
type_invention_error := false;;
needs "FLT/ecdivtors.ml";;
type_invention_error := false;;
needs "FLT/ecdivdeg.ml";;
type_invention_error := false;;
needs "FLT/ecsupersingj.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mf_levelaut.ml";;
type_invention_error := false;;
needs "FLT/cohlevel.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0counts.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_laurentindep.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/integralfinite.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fibreproducts.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/exterior.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/twochart.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_levelhgauss.ml";;
type_invention_error := false;;
needs "FLT/mf_fldefs.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_charlplace.ml";;
type_invention_error := false;;
needs "FLT/ecssjperfect.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/xhdrdiamondfrob.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/padics_state.ml";;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Elliptic/ecfrob.ml";;
type_invention_error := false;;
needs "Elliptic/supersing.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/eclegendrevr.ml";;
type_invention_error := false;;
needs "FLT/modcurve_laurentderiv.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tateorigin.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_eisen4.ml";;
type_invention_error := false;;
needs "FLT/modcurve_cuspcoeff.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_g0ptrace.ml";;
type_invention_error := false;;
needs "FLT/jonefinite_alg.ml";;
type_invention_error := false;;
needs "FLT/jonefinite.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_joins.ml";;

let mg_tate_weber_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Section 1. E_4 and E_6: integral q-expansions (the integer series         *)
(* modular_eisen4, modular_eisen6 in the variable 0, read as series in one   *)
(* variable), and c4 = E_4, c6 = -E_6 for the Tate curve over k((q)).        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_EISEN4_COEFF = prove
 (`!n. modular_eisen4 (\i. if i = 0 then n else 0) =
       if n = 0 then &1
       else &240 * isum {d | d divides n} (\d. &d pow 3)`,
  GEN_TAC THEN REWRITE_TAC[modular_eisen4] THEN SIMP_TAC[]);;

let MODULAR_EISEN6_COEFF = prove
 (`!n. modular_eisen6 (\i. if i = 0 then n else 0) =
       if n = 0 then &1
       else -- &504 * isum {d | d divides n} (\d. &d pow 5)`,
  GEN_TAC THEN REWRITE_TAC[modular_eisen6] THEN SIMP_TAC[]);;

let IS_INTEGRAL_QEXP_EISNORM_4_EISEN = prove
 (`is_integral_qexp (eisenstein_e 4)
     (\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0))`,
  REWRITE_TAC[IS_INTEGRAL_QEXP; QCOEFF_E4_SIGMA; MODULAR_EISEN4_COEFF] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[int_of_num_th] THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; int_isum; int_pow_th] THEN
  ASM_SIMP_TAC[divisor_sum; REAL_OF_NUM_SUM; FINITE_DIVISORS;
               GSYM REAL_OF_NUM_POW]);;

let IS_INTEGRAL_QEXP_EISNORM_6 = prove
 (`is_integral_qexp (eisenstein_e 6)
     (\m:1->num. modular_eisen6 (\i. if i = 0 then m one else 0))`,
  REWRITE_TAC[IS_INTEGRAL_QEXP; QCOEFF_E6_SIGMA; MODULAR_EISEN6_COEFF] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[int_of_num_th] THEN
  REWRITE_TAC[int_mul_th; int_neg_th; int_of_num_th; int_isum;
              int_pow_th] THEN
  ASM_SIMP_TAC[divisor_sum; REAL_OF_NUM_SUM; FINITE_DIVISORS;
               GSYM REAL_OF_NUM_POW] THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `x:real = y ==> --(&504 * x) = -- &504 * y`) THEN
  REFL_TAC);;

(* An integer series with constant term 1 has a nonzero image.               *)
let INT_SERIES_C_NONZERO = prove
 (`!(k:A ring) (p:(1->num)->int).
        field k /\ p (\v:1. 0) = &1
        ==> ~(int_series_c k p = ring_0 (laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[INT_SERIES_C] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\m:1->num. ring_of_int (k:A ring) (p m)`;
                 `&0:int`] LAURENT_COEFF_EMBED) THEN
  ASM_SIMP_TAC[LRF_COEFF_0; RING_OF_INT_1; INT_SERIES_C_IN_CARRIER;
               INT_LE_REFL; NUM_OF_INT_OF_NUM; COEFF] THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

(* c6 of the Tate curve over k((q)) is minus the image of E_6 (the twin of   *)
(* MODULAR_TATELAURENT_C4).                                                  *)
let MODULAR_TATELAURENT_C6 =
  let c6_map = prove
   (`!k k' (h:A->B) a1 a2 a3 a4 a6.
          ring_homomorphism(k,k') h /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
          a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
          a6 IN ring_carrier k
          ==> ec_c6(k',h a1,h a2,h a3,h a4,h a6) =
              h(ec_c6(k,a1,a2,a3,a4,a6))`,
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[ec_c6; ec_b2; ec_b4; ec_b6] THEN
    FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th [])) in
  prove
   (`!k:A ring.
          field k
          ==> ec_c6(modular_tatelaurent k) =
              ring_neg (laurent_field k) (laurent_ofint k modular_eisen6)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(powser_ring integer_ring {0},laurent_field k)
                       (laurent_ofint (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_OFINT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_tatea4 IN ring_carrier(powser_ring integer_ring {0}) /\
      modular_tatea6 IN ring_carrier(powser_ring integer_ring {0}) /\
      modular_eisen6 IN ring_carrier(powser_ring integer_ring {0})`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN
      REWRITE_TAC[modular_tatea4; modular_tatea6; modular_eisen6] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[modular_tatelaurent] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th);
                  GSYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    MP_TAC(ISPECL [`powser_ring integer_ring {0}`; `laurent_field(k:A ring)`;
                   `laurent_ofint(k:A ring)`;
                   `ring_1(powser_ring integer_ring {0})`;
                   `ring_0(powser_ring integer_ring {0})`;
                   `ring_0(powser_ring integer_ring {0})`;
                   `modular_tatea4`; `modular_tatea6`] c6_map) THEN
    ASM_REWRITE_TAC[RING_1; RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM modular_tatepowser; MODULAR_TATEPOWSER_C6] THEN
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_NEG th)) THEN
    ASM_REWRITE_TAC[]);;

(* c4 and c6 of the Tate curve as images of integer series in one variable,  *)
(* and they are not zero.                                                    *)
let MODULAR_TATELAURENT_C4_C6_INT_SERIES = prove
 (`!k:A ring.
        field k
        ==> ec_c4(modular_tatelaurent k) =
            int_series_c k
             (\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0)) /\
            ec_c6(modular_tatelaurent k) =
            ring_neg (laurent_field k)
             (int_series_c k
               (\m:1->num. modular_eisen6 (\i. if i = 0 then m one else 0))) /\
            ~(int_series_c k
               (\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0)) =
              ring_0 (laurent_field k)) /\
            ~(int_series_c k
               (\m:1->num. modular_eisen6 (\i. if i = 0 then m one else 0)) =
              ring_0 (laurent_field k))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULAR_TATELAURENT_C4] THEN
    REWRITE_TAC[laurent_ofint; INT_SERIES_C];
    ASM_SIMP_TAC[MODULAR_TATELAURENT_C6] THEN
    REWRITE_TAC[laurent_ofint; INT_SERIES_C];
    MATCH_MP_TAC INT_SERIES_C_NONZERO THEN
    ASM_REWRITE_TAC[MODULAR_EISEN4_COEFF];
    MATCH_MP_TAC INT_SERIES_C_NONZERO THEN
    ASM_REWRITE_TAC[MODULAR_EISEN6_COEFF]]);;

(* ------------------------------------------------------------------------- *)
(* Section 2. Ratios of forms in the q-expansion function field.             *)
(* ------------------------------------------------------------------------- *)

(* From n y = sum_c a_c b_c and m n = 1, y / q = m sum_c                     *)
(* a_c (b_c / q).                                                            *)
let RING_DIV_EQ_SUM_DIV = prove
 (`!(f:A ring) (s:K->bool) a b m n y q.
        FINITE s /\ m IN ring_carrier f /\ n IN ring_carrier f /\
        y IN ring_carrier f /\ q IN ring_carrier f /\
        (!c. c IN s ==> a c IN ring_carrier f /\ b c IN ring_carrier f) /\
        ring_mul f m n = ring_1 f /\
        ring_mul f n y = ring_sum f s (\c. ring_mul f (a c) (b c))
        ==> ring_div f y q =
            ring_mul f m
             (ring_sum f s (\c. ring_mul f (a c) (ring_div f (b c) q)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN `ring_inv f (q:A) IN ring_carrier f` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f (q:A)`,`v:A`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum f s (\c:K. ring_mul f (a c) (ring_mul f (b c) v)) =
    ring_mul f (ring_mul f n y) (v:A)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_mul f m n = ring_1 f:A` THEN
  FOURIER_RING_TAC `f:A ring` [`m:A`; `n:A`; `y:A`; `v:A`]);;

(* A ratio of two forms of one weight with integral q-expansions lies in the *)
(* q-expansion function field and so do the constants.                       *)
let DIV_MEM_QEXP_FUNCTION_FIELD_C = prove
 (`!(k:A ring) G w hf gf (hp:(1->num)->int) (gp:(1->num)->int).
        field k /\ modular_form w G hf /\ modular_form w G gf /\
        is_integral_qexp hf hp /\ is_integral_qexp gf gp /\
        ~(int_series_c k gp = ring_0 (laurent_field k))
        ==> ring_div (laurent_field k) (int_series_c k hp)
                                       (int_series_c k gp) IN
            ring_carrier(qexp_function_field_c k G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER];
    REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
    MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
    MAP_EVERY EXISTS_TAC
     [`w:num`; `hf:complex->complex`; `gf:complex->complex`] THEN
    ASM_REWRITE_TAC[]]);;

let LAURENT_CONST_IN_QEXP_FUNCTION_FIELD_C = prove
 (`!(k:A ring) G a.
        field k /\ a IN ring_carrier k
        ==> laurent_const k a IN ring_carrier(qexp_function_field_c k G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE]);;

(* The combinations k1 sum_{c < M} z^(s c) ra_c of elements ra_c of the      *)
(* field lie in the field.                                                   *)
let WEBER_SUM_IN_QEXP_FUNCTION_FIELD_C = prove
 (`!(k:A ring) G M z s kc ra.
        field k /\ z IN ring_carrier k /\ kc IN ring_carrier k /\
        (!c. ra c IN ring_carrier(qexp_function_field_c k G))
        ==> ring_mul (laurent_field k) (laurent_const k kc)
              (ring_sum (laurent_field k) {c | c < M}
                 (\c. ring_mul (laurent_field k)
                        (laurent_const k (ring_pow k z (s * c))) (ra c)))
            IN ring_carrier(qexp_function_field_c k G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. ring_mul (laurent_field k)
          (laurent_const k (ring_pow k (z:A) (s * c))) (ra c) IN
        ring_carrier(qexp_function_field_c k G)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`qexp_function_field_c (k:A ring) G`;
      `laurent_const k (ring_pow k (z:A) (s * c))`;
      `(ra:num->((1->num)->A)#((1->num)->A)->bool) c`] RING_MUL) THEN
    ASM_SIMP_TAC[LAURENT_CONST_IN_QEXP_FUNCTION_FIELD_C; RING_POW] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:A ring) G`; `laurent_const k (kc:A)`;
    `ring_sum (qexp_function_field_c (k:A ring) G) {c | c < M}
       (\c. ring_mul (laurent_field k)
              (laurent_const k (ring_pow k (z:A) (s * c)))
              ((ra:num->((1->num)->A)#((1->num)->A)->bool) c))`]
   RING_MUL) THEN
  ASM_SIMP_TAC[LAURENT_CONST_IN_QEXP_FUNCTION_FIELD_C; RING_SUM] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_SUBFIELD_GENERATED THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM QEXP_FUNCTION_FIELD_C]);;

(* ------------------------------------------------------------------------- *)
(* Section 3. Diamond pullbacks. For a family of forms hf c on Gamma_1(M)    *)
(* that an element gm of Gamma_0(M) permutes by c -> c a (a its upper left   *)
(* entry), with integral q-expansions hp c depending on c MOD M, and a       *)
(* denominator gf fixed by gm, a diamond pullback rho sends the ratio for c  *)
(* to the ratio for c d (d the lower right entry, a d = 1 mod M); and then   *)
(* rho gm sends k1 sum_c z^(t c) ra_c to k1 sum_c z^(t' c) ra_c when         *)
(* t' d = t mod M.                                                           *)
(* ------------------------------------------------------------------------- *)

let WEBER_RATIO_DIAMOND = prove
 (`!(k:A ring) M rho w (hf:num->complex->complex) (hp:num->(1->num)->int)
    gf (gp:(1->num)->int) gm c.
        field k /\ ~(M = 0) /\
        is_diamond_pullback_mod_l k M {1} rho /\
            gm IN congruence_subgroup_0 M /\
        (!c. modular_form w (congruence_subgroup_1 M) (hf c)) /\
        modular_form w (congruence_subgroup_1 M) gf /\
        (!c. is_integral_qexp (hf c) (hp c)) /\ is_integral_qexp gf gp /\
        ~(int_series_c k gp = ring_0 (laurent_field k)) /\
        (!c z. z IN upper_halfplane
               ==> modular_slash (&w) gm (hf c) z =
                   hf (c * num_of_int(gm$1$1 rem &M)) z) /\
        (!z. z IN upper_halfplane ==> modular_slash (&w) gm gf z = gf z) /\
        (!c. hp (c MOD M) = hp c)
        ==> rho gm (ring_div (laurent_field k) (int_series_c k (hp c))
                                               (int_series_c k gp)) =
            ring_div (laurent_field k)
              (int_series_c k (hp (c * num_of_int(gm$2$2 rem &M))))
              (int_series_c k gp)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `gm:mat2`] GAMMA0_DIAGONAL_REM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ag = num_of_int((gm:mat2)$1$1 rem &M)` THEN
  ABBREV_TAC `dg = num_of_int((gm:mat2)$2$2 rem &M)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(hp:num->(1->num)->int) ((c * dg) * ag) = hp c`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `!c. (hp:num->(1->num)->int) c = hp (c MOD M)`
     (fun th -> ONCE_REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[GSYM CONG] THEN
    UNDISCH_TAC `(ag * dg == 1) (mod M)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  UNDISCH_TAC `is_diamond_pullback_mod_l (k:A ring) M {1} rho` THEN
  REWRITE_TAC[IS_DIAMOND_PULLBACK_MOD_L; GAMMAH_TRIVIAL] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`gm:mat2`; `w:num`; `(hf:num->complex->complex) (c * dg)`;
    `gf:complex->complex`; `(hf:num->complex->complex) ((c * dg) * ag)`;
    `gf:complex->complex`; `(hp:num->(1->num)->int) (c * dg)`;
    `gp:(1->num)->int`; `(hp:num->(1->num)->int) ((c * dg) * ag)`;
    `gp:(1->num)->int`;
    `ring_div (laurent_field k)
       (int_series_c k ((hp:num->(1->num)->int) c))
       (int_series_c (k:A ring) gp)`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC DIV_MEM_QEXP_FUNCTION_FIELD_C THEN
  MAP_EVERY EXISTS_TAC
   [`w:num`; `(hf:num->complex->complex) c`; `gf:complex->complex`] THEN
  ASM_REWRITE_TAC[]);;

let WEBER_SUM_DIAMOND = prove
 (`!(k:A ring) M z rho gm
    (ra:num->((1->num)->A)#((1->num)->A)->bool) kc t t'.
        field k /\ z IN ring_carrier k /\ ring_order k z = M /\ ~(M = 0) /\
        kc IN ring_carrier k /\ gm IN congruence_subgroup_0 M /\
        rho gm IN group_carrier
          (galois_group (k,qexp_function_field_c k (congruence_subgroup_1 M))
                        (laurent_const k)) /\
        (!c. ra c IN
         ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M))) /\
        (!c. rho gm (ra c) = ra (c * num_of_int(gm$2$2 rem &M))) /\
        (!c. ra (c MOD M) = ra c) /\
        (t' * num_of_int(gm$2$2 rem &M) == t) (mod M)
        ==> rho gm
             (ring_mul (laurent_field k) (laurent_const k kc)
               (ring_sum (laurent_field k) {c | c < M}
                  (\c. ring_mul (laurent_field k)
                         (laurent_const k (ring_pow k z (t * c))) (ra c)))) =
            ring_mul (laurent_field k) (laurent_const k kc)
              (ring_sum (laurent_field k) {c | c < M}
                 (\c. ring_mul (laurent_field k)
                        (laurent_const k (ring_pow k z (t' * c))) (ra c)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `gm:mat2`] GAMMA0_DIAGONAL_REM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `dg = num_of_int((gm:mat2)$2$2 rem &M)` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (NUMBER_RULE
   `(a * d == 1) (mod n) ==> coprime(d:num,n)`)) THEN
  SUBGOAL_THEN
   `!h.
       (!c. h c IN
        ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M)))
        ==> ring_sum
            (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))
                     {c:num | c < M} h =
            ring_sum (laurent_field k) {c | c < M} h`
  (LABEL_TAC "sum") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC RING_SUM_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM QEXP_FUNCTION_FIELD_C];
    ALL_TAC] THEN
  ABBREV_TAC `fq =
      qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)` THEN
  SUBGOAL_THEN `ring_mul fq = ring_mul (laurent_field (k:A ring))`
  (LABEL_TAC "mul") THENL
   [EXPAND_TAC "fq" THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(fq,fq)
     ((rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)) gm)`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> laurent_const k (a:A) IN ring_carrier fq /\
            rho (gm:mat2) (laurent_const k a) = laurent_const k a`
  (LABEL_TAC "const") THENL
   [EXPAND_TAC "fq" THEN
    ASM_SMT_TAC[LAURENT_CONST_IN_QEXP_FUNCTION_FIELD_C; GALOIS_GROUP_FIXES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier k /\ x IN ring_carrier fq
          ==> ring_mul (laurent_field k) (laurent_const k (a:A)) x IN
              ring_carrier fq /\
              rho (gm:mat2)
                  (ring_mul (laurent_field k) (laurent_const k a) x) =
              ring_mul (laurent_field k) (laurent_const k a) (rho gm x)`
  (LABEL_TAC "smul") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "mul" (SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      USE_THEN "hom" (fun th ->
        MP_TAC(SPECL [`laurent_const k (a:A)`;
                      `x:((1->num)->A)#((1->num)->A)->bool`]
               (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. (!c. h c IN ring_carrier fq)
        ==> ring_sum (laurent_field k) {c:num | c < M} h IN
            ring_carrier fq /\
            rho (gm:mat2) (ring_sum (laurent_field (k:A ring)) {c | c < M} h) =
            ring_sum (laurent_field k) {c | c < M} (\c. rho gm (h c))`
  (LABEL_TAC "rsum") THENL
   [X_GEN_TAC `h:num->((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    USE_THEN "sum" (MP_TAC o SPEC
     `h:num->((1->num)->A)#((1->num)->A)->bool`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "sum" (MP_TAC o SPEC
     `\c:num. (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)) gm (h c)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC GALOIS_GROUP_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`laurent_const (k:A ring)`; `k:A ring`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[RING_SUM] THEN
    USE_THEN "hom" (fun th ->
      MP_TAC(ISPECL [`h:num->((1->num)->A)#((1->num)->A)->bool`;
                     `{c:num | c < M}`]
             (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u c. ring_mul (laurent_field k)
            (laurent_const k (ring_pow k (z:A) (u * c)))
            ((ra:num->((1->num)->A)#((1->num)->A)->bool) c) IN
          ring_carrier fq`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `M:num`; `dg:num`;
    `\c:num. ring_mul (laurent_field k)
               (laurent_const k (ring_pow k (z:A) (t' * c)))
               ((ra:num->((1->num)->A)#((1->num)->A)->bool) c)`]
   RING_SUM_MOD_MULT_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `t * c`; `t' * (dg * c) MOD M`]
      RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`dg * c`; `M:num`] CONG_MOD) THEN
    UNDISCH_TAC `(t' * dg == t) (mod M)` THEN
    SPEC_TAC(`(dg * c) MOD M`,`q:num`) THEN CONV_TAC NUMBER_RULE;
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Section 4. The ratios E_4 b_c / E_6 and d_c / E_4: elements of the        *)
(* function field of Gamma_1(M), permuted by the diamond pullbacks.          *)
(* ------------------------------------------------------------------------- *)

let modular_weber_beta = new_definition
 `modular_weber_beta (k:A ring) M c =
    ring_div (laurent_field k)
     (int_series_c k
       (ring_mul (powser_ring integer_ring (:1))
          (\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0))
          (modular_toric_b M c)))
     (int_series_c k
       (\m:1->num. modular_eisen6 (\i. if i = 0 then m one else 0)))`;;

let modular_weber_delta = new_definition
 `modular_weber_delta (k:A ring) M c =
    ring_div (laurent_field k)
     (int_series_c k (modular_toric_d M c))
     (int_series_c k
       (\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0)))`;;

let MODULAR_WEBER_RATIO_MOD = prove
 (`!(k:A ring) M c.
        modular_weber_beta k M (c MOD M) = modular_weber_beta k M c /\
        modular_weber_delta k M (c MOD M) = modular_weber_delta k M c`,
  REWRITE_TAC[modular_weber_beta; modular_weber_delta; MODULAR_TORIC_B_MOD;
              MODULAR_TORIC_D_MOD]);;

let MODULAR_WEBER_RATIOS = prove
 (`!(k:A ring) M.
        field k /\ ~(M = 0)
        ==> (!c. modular_weber_beta k M c IN
                 ring_carrier(qexp_function_field_c k
                              (congruence_subgroup_1 M)) /\
                 modular_weber_delta k M c IN
                 ring_carrier(qexp_function_field_c k
                              (congruence_subgroup_1 M))) /\
            (!rho gm c.
                is_diamond_pullback_mod_l k M {1} rho /\
                    gm IN congruence_subgroup_0 M
                ==> rho gm (modular_weber_beta k M c) =
                    modular_weber_beta k M
                      (c * num_of_int(gm$2$2 rem &M)) /\
                    rho gm (modular_weber_delta k M c) =
                    modular_weber_delta k M
                      (c * num_of_int(gm$2$2 rem &M)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_TORIC_FOURIER_FORMS) THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:num->complex->complex`
   (X_CHOOSE_THEN `df:num->complex->complex` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    MODULAR_TATELAURENT_C4_C6_INT_SERIES) THEN
  SUBGOAL_THEN
   `modular_form 4 (congruence_subgroup_1 M) (eisenstein_e 4) /\
    modular_form 6 (congruence_subgroup_1 M) (eisenstein_e 6)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `group_carrier modular_group` THEN
    REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GSYM MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. modular_form 6 (congruence_subgroup_1 M)
       (\z. eisenstein_e 4 z * bf c z) /\
        is_integral_qexp
            (\z. eisenstein_e 4 z * (bf:num->complex->complex) c z)
         (ring_mul (powser_ring integer_ring (:1))
           (\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0))
           (modular_toric_b M c))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`4`; `2`; `congruence_subgroup_1 M`; `eisenstein_e 4`;
                     `(bf:num->complex->complex) c`]
        MODULAR_FORM_PRODUCT) THEN
      ASM_REWRITE_TAC[ARITH];
      MP_TAC(ISPECL
       [`eisenstein_e 4`; `(bf:num->complex->complex) c`;
        `\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0)`;
        `modular_toric_b M c`] IS_INTEGRAL_QEXP_MUL_QEXP1) THEN
      ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_EISNORM_4_EISEN] THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THENL
       [MAP_EVERY EXISTS_TAC [`4`; `congruence_subgroup_1 M`];
        MAP_EVERY EXISTS_TAC [`2`; `congruence_subgroup_1 M`]] THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[modular_weber_beta; modular_weber_delta] THEN
    CONJ_TAC THEN MATCH_MP_TAC DIV_MEM_QEXP_FUNCTION_FIELD_C THENL
     [MAP_EVERY EXISTS_TAC
       [`6`; `\z. eisenstein_e 4 z * (bf:num->complex->complex) c z`;
        `eisenstein_e 6`];
      MAP_EVERY EXISTS_TAC
       [`4`; `(df:num->complex->complex) c`; `eisenstein_e 4`]] THEN
    ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_EISNORM_6;
                    IS_INTEGRAL_QEXP_EISNORM_4_EISEN];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> modular_slash (&4) gm (eisenstein_e 4) z = eisenstein_e 4 z /\
            modular_slash (&6) gm (eisenstein_e 6) z = eisenstein_e 6 z`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `gm IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    MP_TAC(SPEC `6` EISNORM_MODULAR_FORM) THEN
    MP_TAC(SPEC `4` EISNORM_MODULAR_FORM) THEN
    REWRITE_TAC[ARITH; MODULAR_FORM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[modular_weber_beta; modular_weber_delta] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `M:num`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)`;
      `6`; `\c z. eisenstein_e 4 z * (bf:num->complex->complex) c z`;
      `\c. ring_mul (powser_ring integer_ring (:1))
             (\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0))
             (modular_toric_b M c)`;
      `eisenstein_e 6`;
      `\m:1->num. modular_eisen6 (\i. if i = 0 then m one else 0)`;
      `gm:mat2`; `c:num`] WEBER_RATIO_DIAMOND) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_EISNORM_6; MODULAR_TORIC_B_MOD] THEN
    ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`e:num`; `x:complex`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`4`; `2`; `gm:mat2`; `eisenstein_e 4`;
                   `(bf:num->complex->complex) e`] SLASH_PRODUCT) THEN
    REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)`;
      `4`; `df:num->complex->complex`; `modular_toric_d M`;
      `eisenstein_e 4`;
      `\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0)`;
      `gm:mat2`; `c:num`] WEBER_RATIO_DIAMOND) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IS_INTEGRAL_QEXP_EISNORM_4_EISEN;
                    MODULAR_TORIC_D_MOD] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 5. The two Weber functions at zt^s as combinations of the ratios: *)
(*   c4 (1 + 12 x) / c6 = -(1/M^3) sum_c zt^(s c) beta_c,                    *)
(*   (x + 6 x^2 + 2 a4) / c4 = (1/M^5) sum_c zt^(s c) delta_c.               *)
(* ------------------------------------------------------------------------- *)

(* y / (-q) = -(y / q).                                                      *)
let RING_DIV_RNEG = prove
 (`!(r:A ring) y q.
        y IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_div r y (ring_neg r q) = ring_neg r (ring_div r y q)`,
  SIMP_TAC[ring_div; RING_INV_NEG; RING_MUL_RNEG; RING_INV]);;

let WEBER_EXPANSIONS =
  let int_mul = prove
   (`!(k:A ring) (p:(1->num)->int) q.
        field k
        ==> int_series_c k (ring_mul (powser_ring integer_ring (:1)) p q) =
            ring_mul (laurent_field k) (int_series_c k p) (int_series_c k q)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP INT_SERIES_C_RING_HOMOMORPHISM) THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    REWRITE_TAC[LRW_POWSER1_CARRIER; INTEGER_RING; IN_UNIV])
  and const_inv = prove
   (`!(k:A ring) a.
        field k /\ a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> ring_mul (laurent_field k) (laurent_const k (ring_inv k a))
                                       (laurent_const k a) =
            ring_1 (laurent_field k)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_INV;
                   FIELD_MUL_LINV; MATCH_MP RING_HOMOMORPHISM_1 th])) in
  prove
   (`!(k:A ring) M zt s.
        field k /\ zt IN ring_carrier k /\ ring_order k zt = M /\
        ~(M = 0) /\ ~(M divides s)
        ==> ring_div (laurent_field k)
              (ring_mul (laurent_field k) (ec_c4 (modular_tatelaurent k))
                 (ring_add (laurent_field k) (ring_1 (laurent_field k))
                    (ring_mul (laurent_field k)
                       (ring_of_num (laurent_field k) 12)
                       (FST (modular_toricpoint k 1 (ring_pow k zt s))))))
              (ec_c6 (modular_tatelaurent k)) =
            ring_neg (laurent_field k)
             (ring_mul (laurent_field k)
               (laurent_const k
                 (ring_inv k (ring_pow k (ring_of_num k M) 3)))
               (ring_sum (laurent_field k) {c | c < M}
                  (\c. ring_mul (laurent_field k)
                         (laurent_const k (ring_pow k zt (s * c)))
                         (modular_weber_beta k M c)))) /\
            ring_div (laurent_field k)
              (ring_add (laurent_field k)
                 (ring_add (laurent_field k)
                    (FST (modular_toricpoint k 1 (ring_pow k zt s)))
                    (ring_mul (laurent_field k)
                       (ring_of_num (laurent_field k) 6)
                       (ring_pow (laurent_field k)
                          (FST (modular_toricpoint k 1 (ring_pow k zt s)))
                          2)))
                 (ring_mul (laurent_field k)
                    (ring_of_num (laurent_field k) 2)
                    (laurent_ofint k modular_tatea4)))
              (ec_c4 (modular_tatelaurent k)) =
            ring_mul (laurent_field k)
              (laurent_const k
                (ring_inv k (ring_pow k (ring_of_num k M) 5)))
              (ring_sum (laurent_field k) {c | c < M}
                 (\c. ring_mul (laurent_field k)
                        (laurent_const k (ring_pow k zt (s * c)))
                        (modular_weber_delta k M c)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow k (zt:A) s IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (laurent_field k) (ring_1 (laurent_field k))
        (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 12)
           (FST (modular_toricpoint k 1 (ring_pow k (zt:A) s)))) IN
      ring_carrier (laurent_field k) /\
      ring_add (laurent_field k)
        (ring_add (laurent_field k)
           (FST (modular_toricpoint k 1 (ring_pow k zt s)))
           (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 6)
              (ring_pow (laurent_field k)
                 (FST (modular_toricpoint k 1 (ring_pow k zt s))) 2)))
        (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 2)
           (laurent_ofint k modular_tatea4)) IN
      ring_carrier (laurent_field k)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `ring_pow k (zt:A) s`]
          MODULAR_TORIC_WSERIES);
        MP_TAC(ISPECL [`k:A ring`; `ring_pow k (zt:A) s`]
          MODULAR_TORIC_FSERIES)] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `ys:(1->num)->A` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[LRF_EMBED];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `zt:A`; `M:num`; `s:num`]
      MODULAR_TORIC_FOURIER_IDENTITIES) THEN
    ASM_SIMP_TAC[LAURENT_RING_OF_NUM_POW] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
      MODULAR_TATELAURENT_C4_C6_INT_SERIES) THEN
    ASM_REWRITE_TAC[modular_weber_beta; modular_weber_delta] THEN
    ABBREV_TAC
     `y2 = ring_add (laurent_field k) (ring_1 (laurent_field k))
            (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 12)
               (FST (modular_toricpoint k 1 (ring_pow k (zt:A) s))))` THEN
    ABBREV_TAC
     `y4 = ring_add (laurent_field k)
            (ring_add (laurent_field k)
               (FST (modular_toricpoint k 1 (ring_pow k (zt:A) s)))
               (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 6)
                  (ring_pow (laurent_field k)
                     (FST (modular_toricpoint k 1 (ring_pow k zt s))) 2)))
            (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 2)
               (laurent_ofint k modular_tatea4))` THEN
    ABBREV_TAC
     `e4 = int_series_c (k:A ring)
            (\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0))` THEN
    ABBREV_TAC
     `e6 = int_series_c (k:A ring)
            (\m:1->num. modular_eisen6 (\i. if i = 0 then m one else 0))` THEN
    STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `e4 IN ring_carrier (laurent_field (k:A ring)) /\
      e6 IN ring_carrier (laurent_field k)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["e4"; "e6"] THEN
      ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. a IN ring_carrier k
          ==> laurent_const k (a:A) IN ring_carrier (laurent_field k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. laurent_const k (ring_pow k (zt:A) (s * c)) IN
          ring_carrier (laurent_field k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. int_series_c (k:A ring) p IN ring_carrier (laurent_field k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num k M = ring_0 k:A)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_OF_NUM_RING_ORDER_NONZERO THEN
      EXISTS_TAC `zt:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e. ring_pow k (ring_of_num k M) e IN ring_carrier k /\
          ring_inv k (ring_pow k (ring_of_num k M) e:A) IN ring_carrier k /\
          ring_mul (laurent_field k)
            (laurent_const k (ring_inv k (ring_pow k (ring_of_num k M) e)))
            (laurent_const k (ring_pow k (ring_of_num k M) e)) =
          ring_1 (laurent_field k)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SIMP_TAC[RING_INV; RING_POW; RING_OF_NUM] THEN
      MATCH_MP_TAC const_inv THEN
      ASM_SIMP_TAC[RING_POW; RING_OF_NUM; FIELD_POW_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e. laurent_const k (ring_pow k (ring_of_num k M) e:A) IN
          ring_carrier (laurent_field k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_NUM]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_DIV_RNEG; RING_MUL] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL
       [`laurent_field (k:A ring)`; `{c:num | c < M}`;
        `\c. laurent_const k (ring_pow k (zt:A) (s * c))`;
        `\c. int_series_c (k:A ring)
              (ring_mul (powser_ring integer_ring (:1))
                 (\m:1->num. modular_eisen4 (\i. if i = 0 then m one else 0))
                 (modular_toric_b M c))`;
        `laurent_const k (ring_inv k (ring_pow k (ring_of_num k M) 3):A)`;
        `laurent_const k (ring_pow k (ring_of_num k M) 3:A)`;
        `ring_mul (laurent_field k) e4
           (y2:((1->num)->A)#((1->num)->A)->bool)`;
        `e6:((1->num)->A)#((1->num)->A)->bool`] RING_DIV_EQ_SUM_DIV) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; int_mul] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul (laurent_field k) e4
          (ring_mul (laurent_field k)
             (laurent_const k (ring_pow k (ring_of_num k M) 3:A)) y2)` THEN
      CONJ_TAC THENL
       [FOURIER_RING_TAC `laurent_field (k:A ring)`
         [`laurent_const k (ring_pow k (ring_of_num k M) 3:A)`;
          `e4:((1->num)->A)#((1->num)->A)->bool`;
          `y2:((1->num)->A)#((1->num)->A)->bool`];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FOURIER_RING_TAC `laurent_field (k:A ring)`
       [`laurent_const k (ring_pow k (zt:A) (s * c))`;
        `int_series_c (k:A ring) (modular_toric_b M c)`;
        `e4:((1->num)->A)#((1->num)->A)->bool`];
      MP_TAC(ISPECL
       [`laurent_field (k:A ring)`; `{c:num | c < M}`;
        `\c. laurent_const k (ring_pow k (zt:A) (s * c))`;
        `\c. int_series_c (k:A ring) (modular_toric_d M c)`;
        `laurent_const k (ring_inv k (ring_pow k (ring_of_num k M) 5):A)`;
        `laurent_const k (ring_pow k (ring_of_num k M) 5:A)`;
        `y4:((1->num)->A)#((1->num)->A)->bool`;
        `e4:((1->num)->A)#((1->num)->A)->bool`] RING_DIV_EQ_SUM_DIV) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT]; DISCH_THEN ACCEPT_TAC]]);;

(* The combinations of the ratios lie in the function field of Gamma_1(M).   *)
let WEBER_NEG_IN_QEXP_FUNCTION_FIELD_C = prove
 (`!(k:A ring) G x.
        x IN ring_carrier(qexp_function_field_c k G)
        ==> ring_neg (laurent_field k) x IN
            ring_carrier(qexp_function_field_c k G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`qexp_function_field_c (k:A ring) G`;
                 `x:((1->num)->A)#((1->num)->A)->bool`] RING_NEG) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED]);;

let WEBER_COMBINATIONS_IN_QEXP_FUNCTION_FIELD_C = prove
 (`!(k:A ring) M zt.
        field k /\ zt IN ring_carrier k /\ ~(M = 0)
        ==> !s. ring_mul (laurent_field k)
                  (laurent_const k
                    (ring_inv k (ring_pow k (ring_of_num k M) 3)))
                  (ring_sum (laurent_field k) {c | c < M}
                     (\c. ring_mul (laurent_field k)
                            (laurent_const k (ring_pow k zt (s * c)))
                            (modular_weber_beta k M c))) IN
                ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M))
                    /\
                ring_neg (laurent_field k)
                 (ring_mul (laurent_field k)
                   (laurent_const k
                     (ring_inv k (ring_pow k (ring_of_num k M) 3)))
                   (ring_sum (laurent_field k) {c | c < M}
                      (\c. ring_mul (laurent_field k)
                             (laurent_const k (ring_pow k zt (s * c)))
                             (modular_weber_beta k M c)))) IN
                ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M))
                    /\
                ring_mul (laurent_field k)
                  (laurent_const k
                    (ring_inv k (ring_pow k (ring_of_num k M) 5)))
                  (ring_sum (laurent_field k) {c | c < M}
                     (\c. ring_mul (laurent_field k)
                            (laurent_const k (ring_pow k zt (s * c)))
                            (modular_weber_delta k M c))) IN
                ring_carrier(qexp_function_field_c k
                             (congruence_subgroup_1 M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_WEBER_RATIOS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM] o CONJUNCT1) THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC WEBER_NEG_IN_QEXP_FUNCTION_FIELD_C) THEN
  MATCH_MP_TAC WEBER_SUM_IN_QEXP_FUNCTION_FIELD_C THEN
  ASM_SIMP_TAC[RING_INV; RING_POW; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Section 6. The two main statements.                                       *)
(* ------------------------------------------------------------------------- *)

let EXISTS_QEXP_FIELD_GAMMAH_BOT_EQ_TORICPOINT_POW = prove
 (`!(k:A ring) M zt.
     field k /\ 2 <= M /\ zt IN ring_carrier k /\ ring_order k zt = M
     ==> ?w1 w2.
           (!t. coprime(t,M)
                ==> w1 t IN ring_carrier
                             (qexp_function_field_c k (gammaH M {1})) /\
                    w2 t IN ring_carrier
                             (qexp_function_field_c k (gammaH M {1})) /\
                    w1 t =
                    ring_div (laurent_field k)
                     (ring_mul (laurent_field k)
                        (ec_c4 (modular_tatelaurent k))
                        (ring_add (laurent_field k)
                           (ring_1 (laurent_field k))
                           (ring_mul (laurent_field k)
                              (ring_of_num (laurent_field k) 12)
                              (FST (modular_toricpoint k 1
                                      (ring_pow k zt t))))))
                     (ec_c6 (modular_tatelaurent k)) /\
                    w2 t =
                    ring_div (laurent_field k)
                     (ring_add (laurent_field k)
                        (ring_add (laurent_field k)
                           (FST (modular_toricpoint k 1 (ring_pow k zt t)))
                           (ring_mul (laurent_field k)
                              (ring_of_num (laurent_field k) 6)
                              (ring_pow (laurent_field k)
                                 (FST (modular_toricpoint k 1
                                         (ring_pow k zt t))) 2)))
                        (ring_mul (laurent_field k)
                           (ring_of_num (laurent_field k) 2)
                           (laurent_ofint k modular_tatea4)))
                     (ec_c4 (modular_tatelaurent k))) /\
           (!rho. (!gm. gm IN congruence_subgroup_0 M
                        ==> rho gm IN group_carrier
                              (galois_group
                                (k,qexp_function_field_c k (gammaH M {1}))
                                (laurent_const k))) /\
                  (!gm gm'. gm IN congruence_subgroup_0 M /\
                   gm' IN congruence_subgroup_0 M
                            ==> rho (ring_matrix_mul integer_ring gm gm') =
                                rho gm o rho gm') /\
                  is_diamond_pullback_mod_l k M {1} rho
                  ==> !gm t t'.
                        gm IN congruence_subgroup_0 M /\ coprime(t,M) /\
                            coprime(t',M) /\
                        (&t' * gm$2$2 == &t) (mod &M)
                        ==> rho gm (w1 t) = w1 t' /\ rho gm (w2 t) = w2 t')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GAMMAH_TRIVIAL] THEN
  SUBGOAL_THEN `~(M = 0) /\ ~(M = 1)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= M` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!t. coprime(t,M) ==> ~(M divides t)` ASSUME_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `M divides 1` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`M divides t`; `coprime(t:num,M)`] THEN
      CONV_TAC NUMBER_RULE;
      ASM_REWRITE_TAC[DIVIDES_ONE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`]
    WEBER_COMBINATIONS_IN_QEXP_FUNCTION_FIELD_C) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM]) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_WEBER_RATIOS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM]) THEN
  EXISTS_TAC
   `\t. ring_neg (laurent_field k)
         (ring_mul (laurent_field k)
           (laurent_const k (ring_inv k (ring_pow k (ring_of_num k M) 3)))
           (ring_sum (laurent_field k) {c | c < M}
              (\c. ring_mul (laurent_field k)
                     (laurent_const k (ring_pow k (zt:A) (t * c)))
                     (modular_weber_beta k M c))))` THEN
  EXISTS_TAC
   `\t. ring_mul (laurent_field k)
          (laurent_const k (ring_inv k (ring_pow k (ring_of_num k M) 5)))
          (ring_sum (laurent_field k) {c | c < M}
             (\c. ring_mul (laurent_field k)
                    (laurent_const k (ring_pow k (zt:A) (t * c)))
                    (modular_weber_delta k M c)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`; `t:num`]
      WEBER_EXPANSIONS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC
   `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
             (((1->num)->A)#((1->num)->A)->bool)` THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`gm:mat2`; `t:num`; `t':num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t' * num_of_int((gm:mat2)$2$2 rem &M) == t) (mod M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS; INT_OF_NUM_EQ] THEN
    MP_TAC(SPECL [`(gm:mat2)$2$2`; `&M:int`] INT_REM_MOD_SELF) THEN
    UNDISCH_TAC `(&t' * (gm:mat2)$2$2 == &t) (mod &M)` THEN
    SPEC_TAC(`(gm:mat2)$2$2 rem &M`,`r:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M))
        ==> rho (gm:mat2) (ring_neg (laurent_field (k:A ring)) x) =
            ring_neg (laurent_field k) (rho gm x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_const (k:A ring)`;
      `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)) gm`;
      `k:A ring`; `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`]
     GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `zt:A`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)`;
      `gm:mat2`; `modular_weber_beta (k:A ring) M`;
      `ring_inv k (ring_pow k (ring_of_num k M) 3):A`; `t:num`; `t':num`]
     WEBER_SUM_DIAMOND);
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `zt:A`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)`;
      `gm:mat2`; `modular_weber_delta (k:A ring) M`;
      `ring_inv k (ring_pow k (ring_of_num k M) 5):A`; `t:num`; `t':num`]
     WEBER_SUM_DIAMOND)] THEN
  ASM_SIMP_TAC[RING_INV; RING_POW; RING_OF_NUM; MODULAR_WEBER_RATIO_MOD]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_tate_weber_saved_interface;;
type_invention_error := mg_tate_weber_saved_tie;;
