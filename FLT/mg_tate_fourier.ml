(* ========================================================================= *)
(* Integral Fourier components of the Weierstrass forms on Gamma_1(M) and    *)
(* the toric point of the Tate curve over a field with a primitive M-th      *)
(* root of unity.                                                            *)
(*                                                                           *)
(* The theorem is EXISTS_GAMMA1_INTEGRAL_QEXP_FOURIER_AND_TORICPOINT_EQ_SUM. *)
(*                                                                           *)
(* The x-coordinate of the toric point of c is the Laurent series            *)
(*   x(c) = c/(1 - c)^2 + sum_n (sum_{d | n} d (c^d + c^-d - 2)) q^n         *)
(* (modular_toricpoint k 1 c of FLT/modcurve_tateslots.ml), and for          *)
(* zc = exp(2 pi i / M) the forms W_t of                                     *)
(* EXISTS_GAMMA1_TWO_EQ_WEIERSTRASSP_AND_SLASH_AND_QEXPANSION_COEFF          *)
(* (FLT/mf_wpgamma1.ml), weight 2 on Gamma_1(M), have the q-expansion        *)
(* 1 + 12 x(zc^t). The theorem: there are forms B_c of weight 2 and D_c of   *)
(* weight 4 on Gamma_1(M) with INTEGER q-expansions b_c, d_c, permuted by    *)
(* Gamma_0(M), such that over every field k with an element z of order M     *)
(*   M^3 (1 + 12 x(z^s)) = sum_{c < M} z^(s c) b_c,                          *)
(*   M^5 (x(z^s) + 6 x(z^s)^2 + 2 a4) = sum_{c < M} z^(s c) d_c              *)
(* for all s not divisible by M (a4 the coefficient of the Tate curve).      *)
(*                                                                           *)
(* Route. An integer function f on the residues mod M is evaluated at an     *)
(* M-th root of unity u of a ring by cyclic_eval r M u f = sum_j f(j) u^j;   *)
(* this is additive, multiplicative for the convolution cyclic_conv, and     *)
(* sends the indicator of e mod M to u^e (section 2). With                   *)
(*   cyclic_four M c f = M f(c mod M) - sum_j f(j)                           *)
(* one has, for z of order M in an integral domain,                          *)
(*   sum_{c < M} z^(s c) cyclic_four M c f = M cyclic_eval(z^s) f            *)
(* for M not dividing s (CYCLIC_FOUR_SUM: only the vanishing of the sum of   *)
(* the powers of z^s is used) and                                            *)
(*   sum_{0 < t < M} z^(-t c) cyclic_eval(z^t) f = cyclic_four M c f         *)
(* (CYCLIC_FOUR_INV, orthogonality). Section 3 writes M^2 times the n-th     *)
(* coefficient of x(u), u^M = 1, u <> 1, as cyclic_eval u of an integer      *)
(* function (the template; u/(1 - u)^2 by (1 - u) sum_j j u^j = -M), and     *)
(* likewise M^2 (1 + 12 x) and M^4 (x + 6 x^2 + 2 a4). Section 4: b_c and    *)
(* d_c are cyclic_four M c of the templates. Section 5: B_c = M^2 sum_t      *)
(* zc^(-t c) W_t and D_c = M^4 sum_t zc^(-t c) (W_t^2 - E_4)/24 have these   *)
(* q-expansions by orthogonality, and Gamma_0(M) permutes them because it    *)
(* permutes the W_t. Section 6: the two identities over a field, coefficient *)
(* by coefficient.                                                           *)
(*                                                                           *)
(* Section 1: the sum of j u^j, the inverse of a root of unity, M <> 0 in    *)
(* a field with an element of order M, and the reindexing of a sum over      *)
(* the nonzero residues by a unit.                                           *)
(*                                                                           *)
(* Numeral priorities: num, complex, real, int from the top, pinned after    *)
(* the needs lines; the needed files are read with type_invention_error      *)
(* off, the text below with it on; the interface and the flag are restored   *)
(* at the end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 45 of the 46 theorems of this file are kept.  *)

let mg_tate_fourier_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_tateslots.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_zcyclo.ml";;
type_invention_error := false;;
needs "FLT/mf_ellcurve.ml";;
type_invention_error := false;;
needs "FLT/mf_ecgroup.ml";;
type_invention_error := false;;
needs "FLT/mf_ecclass.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_fricke.ml";;
type_invention_error := false;;
needs "FLT/mf_wpqexp.ml";;
type_invention_error := false;;
needs "FLT/mf_levelnstruct.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorsqn.ml";;
type_invention_error := false;;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "100/sqrt.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
prioritize_num();; prioritize_int();;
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
needs "FLT/mf_sixsq.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_periods.ml";;
type_invention_error := false;;
needs "FLT/mf_perinj.ml";;
type_invention_error := false;;
needs "FLT/mf_g0gens.ml";;
type_invention_error := false;;
needs "FLT/mf_heckering.ml";;
type_invention_error := false;;
needs "FLT/mf_heckecomm.ml";;
type_invention_error := false;;
needs "FLT/mf_heckemodp.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgred.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgeigen.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeintegral.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorsmod.ml";;
type_invention_error := false;;
needs "FLT/mf_wpgamma1.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_parhoms.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0genus.ml";;
type_invention_error := false;;
needs "FLT/mf_arith.ml";;

let mg_tate_fourier_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tactics: carrier conditions of ring expressions; a rewrite with a         *)
(* conditional lemma on finite sums; ring identities in given atoms (each    *)
(* atom in the carrier, the compound ones generalized, the equations of the  *)
(* goal as hypotheses).                                                      *)
(* ------------------------------------------------------------------------- *)

let FOURIER_CARRIER_TAC =
  REPEAT STRIP_TAC THEN BETA_TAC THEN
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC RING_SUM; FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_ACCEPT_TAC RING_0; MATCH_ACCEPT_TAC RING_1;
    MATCH_ACCEPT_TAC RING_OF_NUM; MATCH_ACCEPT_TAC RING_OF_INT;
    MATCH_MP_TAC RING_POW; MATCH_MP_TAC RING_INV; MATCH_MP_TAC RING_NEG;
    MATCH_MP_TAC RING_ADD THEN CONJ_TAC;
    MATCH_MP_TAC RING_SUB THEN CONJ_TAC;
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC;
    MATCH_MP_TAC RING_DIV THEN CONJ_TAC]);;

let FOURIER_SUMRW_TAC th =
  let rw = PART_MATCH (lhand o rand) th in
  W(fun (asl,w) ->
     let tm = find_term (fun t -> can rw t) w in
     MP_TAC(rw tm) THEN ANTS_TAC THENL
      [ASM_SIMP_TAC[FINITE_NUMSEG_LT; FINITE_NUMSEG; FINITE_DELETE;
                    FINITE_DIVISORS] THEN
       FOURIER_CARRIER_TAC;
       DISCH_THEN SUBST1_TAC]);;

let FOURIER_RING_TAC (rtm:term) (atoms:term list) : tactic =
  let car = mk_icomb(mk_const("ring_carrier",[]),rtm) in
  let step t =
    SUBGOAL_THEN (mk_icomb(mk_icomb(mk_const("IN",[]),t),car)) MP_TAC THENL
     [FOURIER_CARRIER_TAC; ALL_TAC] THEN
    (if is_var t then ALL_TAC else
     W(fun (asl,w) ->
         let v = variant (frees w) (mk_var("ra",type_of t)) in
         SPEC_TAC(t,v) THEN GEN_TAC)) in
  MAP_EVERY step atoms THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN
  (if is_var rtm then ALL_TAC else
   W(fun (asl,w) ->
       SPEC_TAC(rtm,variant (frees w) (mk_var("rr",type_of rtm))))) THEN
  RING_TAC;;

(* ------------------------------------------------------------------------- *)
(* Section 1. Roots of unity in a ring.                                      *)
(* ------------------------------------------------------------------------- *)

(* (1 - u) sum_{j < m} j u^j + m u^m = (sum_{j < m} u^j) u, in any ring.     *)
let RING_SUM_NUM_MUL_POW = prove
 (`!(r:A ring) u m.
        u IN ring_carrier r
        ==> ring_add r
             (ring_mul r (ring_sub r (ring_1 r) u)
                (ring_sum r {j | j < m}
                   (\j. ring_mul r (ring_of_num r j) (ring_pow r u j))))
             (ring_mul r (ring_of_num r m) (ring_pow r u m)) =
            ring_mul r (ring_sum r {j | j < m} (\j. ring_pow r u j)) u`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES; RING_OF_NUM_0] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_SUB; RING_1; RING_POW;
                 RING_ADD_LZERO; RING_0];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
               RING_MUL; RING_OF_NUM; RING_POW] THEN
  REWRITE_TAC[ring_of_num; ring_pow] THEN
  FOURIER_RING_TAC `r:A ring`
   [`ring_sum r {j | j < m}
       (\j. ring_mul r (ring_of_num r j) (ring_pow r (u:A) j))`;
    `ring_sum r {j | j < m} (\j. ring_pow r (u:A) j)`;
    `ring_pow r (u:A) m`; `ring_of_num r m:A`; `u:A`]);;

(* The inverse of an M-th root of unity is its (M - 1)-th power.             *)
let RING_INV_ROOT_OF_UNITY = prove
 (`!(r:A ring) u M.
        u IN ring_carrier r /\ ~(M = 0) /\ ring_pow r u M = ring_1 r
        ==> ring_inv r u = ring_pow r u (M - 1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
  ASM_SIMP_TAC[RING_POW] THEN
  UNDISCH_TAC `ring_pow r (u:A) M = ring_1 r` THEN
  SUBGOAL_THEN `M = SUC(M - 1)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]]);;

(* A power of an element of order M: an M-th root of unity, trivial exactly  *)
(* when M divides the exponent.                                              *)
let RING_ORDER_POW_ROOT = prove
 (`!(r:A ring) z M t.
        z IN ring_carrier r /\ ring_order r z = M
        ==> ring_pow r z t IN ring_carrier r /\
            ring_pow r (ring_pow r z t) M = ring_1 r /\
            (ring_pow r z t = ring_1 r <=> M divides t)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
  ASM_SIMP_TAC[RING_POW_EQ_1] THEN CONV_TAC NUMBER_RULE);;

(* In a field with an element of order n <> 0 the number n is not 0.         *)
let RING_OF_NUM_RING_ORDER_NONZERO = prove
 (`!(k:A ring) z n.
        field k /\ z IN ring_carrier k /\ ring_order k z = n /\ ~(n = 0)
        ==> ~(ring_of_num k n = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  ASM_CASES_TAC `ring_char (k:A ring) = 0` THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  UNDISCH_TAC `ring_char (k:A ring) divides n` THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `1`; `ring_pow k (z:A) m`]
    FIELD_CHAR_POW_EQ_1) THEN
  ASM_SIMP_TAC[RING_POW; EXP_1; RING_POW_POW] THEN
  ASM_SIMP_TAC[RING_POW_EQ_1; NOT_IMP] THEN
  CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  UNDISCH_TAC `~(ring_char (k:A ring) * m = 0)` THEN
  SPEC_TAC(`ring_char (k:A ring)`,`p:num`) THEN GEN_TAC THEN
  REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`2`; `p:num`; `m:num`] LE_MULT_RCANCEL) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(m = 0)` THEN ARITH_TAC);;

(* Reindexing a sum over the nonzero residues mod p by t -> (a t) MOD p,     *)
(* for a coprime to p.                                                       *)
let RING_SUM_MOD_MULT_REINDEX_NONZERO = prove
 (`!(r:A ring) p a f.
        ~(p = 0) /\ coprime(a,p)
        ==> ring_sum r ({t | t < p} DELETE 0) (\t. f((a * t) MOD p)) =
            ring_sum r ({t | t < p} DELETE 0) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `1`; `p:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
  SUBGOAL_THEN
   `!t. t < p
        ==> (a * (b * t) MOD p) MOD p = t /\ (b * (a * t) MOD p) MOD p = t`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN REWRITE_TAC[MOD_MULT_RMOD] THEN
    CONJ_TAC THEN MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `t MOD p` THEN
    (CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[MOD_LT]]) THEN
    REWRITE_TAC[GSYM CONG] THEN
    UNDISCH_TAC `(a * b == 1) (mod p)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\t. (a * t) MOD p` THEN EXISTS_TAC `\t. (b * t) MOD p` THEN
  REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MOD_LT_EQ] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; MOD_0] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 2. Integer functions on the residues mod M, evaluated at an M-th  *)
(* root of unity u of a ring: cyclic_eval r M u f = sum_{j < M} f(j) u^j     *)
(* (the image of sum_j f(j) [j] of the integral group ring of Z/M under      *)
(* [1] -> u). It is additive, sends the indicator of e MOD M to u^e, and is  *)
(* multiplicative for the convolution cyclic_conv.                           *)
(* ------------------------------------------------------------------------- *)

let cyclic_eval = new_definition
 `cyclic_eval (r:A ring) M (u:A) (f:num->int) =
        ring_sum r {j | j < M}
                 (\j. ring_mul r (ring_of_int r (f j)) (ring_pow r u j))`;;

let cyclic_conv = new_definition
 `cyclic_conv M (f:num->int) (h:num->int) =
        \j. isum {i | i < M}
              (\i. isum {l | l < M}
                     (\l. (f i * h l) *
                          (if j = (i + l) MOD M then &1 else &0)))`;;

let CYCLIC_EVAL = prove
 (`!(r:A ring) M u f. cyclic_eval r M u f IN ring_carrier r`,
  REWRITE_TAC[cyclic_eval; RING_SUM]);;

let CYCLIC_EVAL_ADD = prove
 (`!(r:A ring) M u (f:num->int) (h:num->int).
        u IN ring_carrier r
        ==> cyclic_eval r M u (\j. f j + h j) =
            ring_add r (cyclic_eval r M u f) (cyclic_eval r M u h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cyclic_eval; RING_OF_INT_ADD] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_OF_INT; RING_POW] THEN
  FOURIER_SUMRW_TAC RING_SUM_ADD THEN REFL_TAC);;

let CYCLIC_EVAL_SUB = prove
 (`!(r:A ring) M u (f:num->int) (h:num->int).
        u IN ring_carrier r
        ==> cyclic_eval r M u (\j. f j - h j) =
            ring_sub r (cyclic_eval r M u f) (cyclic_eval r M u h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cyclic_eval; RING_OF_INT_SUB] THEN
  ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_OF_INT; RING_POW] THEN
  FOURIER_SUMRW_TAC RING_SUM_SUB THEN REFL_TAC);;

let CYCLIC_EVAL_CMUL = prove
 (`!(r:A ring) M u (a:int) (f:num->int).
        u IN ring_carrier r
        ==> cyclic_eval r M u (\j. a * f j) =
            ring_mul r (ring_of_int r a) (cyclic_eval r M u f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cyclic_eval; RING_OF_INT_MUL] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_OF_INT; RING_POW] THEN
  FOURIER_SUMRW_TAC RING_SUM_LMUL THEN REFL_TAC);;

let CYCLIC_EVAL_ISUM = prove
 (`!(r:A ring) M u (s:K->bool) (f:K->num->int).
        FINITE s /\ u IN ring_carrier r
        ==> cyclic_eval r M u (\j. isum s (\i. f i j)) =
            ring_sum r s (\i. cyclic_eval r M u (f i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cyclic_eval] THEN
  ASM_SIMP_TAC[RING_OF_INT_ISUM] THEN CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN FOURIER_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_RMUL THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_INT]);;

let CYCLIC_EVAL_DELTA = prove
 (`!(r:A ring) M u e.
        ~(M = 0) /\ u IN ring_carrier r /\ ring_pow r u M = ring_1 r
        ==> cyclic_eval r M u (\j. if j = e MOD M then &1 else &0) =
            ring_pow r u e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cyclic_eval] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {j | j < M}
      (\j. if j = e MOD M then ring_pow r (u:A) (e MOD M) else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT_1; RING_OF_INT_0; RING_MUL_LID; RING_MUL_LZERO;
                 RING_POW];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[MOD_LT_EQ; RING_POW] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_POW_MOD_ORDER_GEN THEN ASM_REWRITE_TAC[]]);;

let CYCLIC_EVAL_CONV = prove
 (`!(r:A ring) M u (f:num->int) (h:num->int).
        ~(M = 0) /\ u IN ring_carrier r /\ ring_pow r u M = ring_1 r
        ==> cyclic_eval r M u (cyclic_conv M f h) =
            ring_mul r (cyclic_eval r M u f) (cyclic_eval r M u h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cyclic_conv] THEN
  ASM_SIMP_TAC[CYCLIC_EVAL_ISUM; FINITE_NUMSEG_LT; CYCLIC_EVAL_CMUL;
               CYCLIC_EVAL_DELTA] THEN
  REWRITE_TAC[cyclic_eval] THEN
  FOURIER_SUMRW_TAC RING_SUM_MUL_SUMS THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_OF_INT_MUL; RING_POW_ADD] THEN
  FOURIER_RING_TAC `r:A ring`
   [`ring_of_int r ((f:num->int) i):A`; `ring_of_int r ((h:num->int) l):A`;
    `ring_pow r (u:A) i`; `ring_pow r (u:A) l`]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier component cyclic_four M c f = M f(c MOD M) - sum_j f(j) of an *)
(* integer function on the residues: for z of order M,                       *)
(*   sum_{c < M} z^(s c) cyclic_four M c f = M cyclic_eval(z^s) f            *)
(* when M does not divide s, and                                             *)
(*   sum_{0 < t < M} z^(t (M - 1) c) cyclic_eval(z^t) f = cyclic_four M c f  *)
(* (z^((M - 1) c) is z^(-c)).                                                *)
(* ------------------------------------------------------------------------- *)

let cyclic_four = new_definition
 `cyclic_four M c (f:num->int) = &M * f (c MOD M) - isum {j | j < M} f`;;

let CYCLIC_FOUR_MOD = prove
 (`!M c (f:num->int). cyclic_four M (c MOD M) f = cyclic_four M c f`,
  REWRITE_TAC[cyclic_four; MOD_MOD_REFL]);;

let CYCLIC_FOUR_SUM = prove
 (`!(r:A ring) z M s (f:num->int).
        integral_domain r /\ z IN ring_carrier r /\ ring_order r z = M /\
        ~(M = 0) /\ ~(M divides s)
        ==> ring_sum r {c | c < M}
              (\c. ring_mul r (ring_pow r z (s * c))
                              (ring_of_int r (cyclic_four M c f))) =
            ring_mul r (ring_of_num r M)
                       (cyclic_eval r M (ring_pow r z s) f)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {c | c < M}
      (\c. ring_sub r
            (ring_mul r (ring_of_num r M)
               (ring_mul r (ring_of_int r (f c))
                           (ring_pow r (ring_pow r (z:A) s) c)))
            (ring_mul r (ring_of_int r (isum {j | j < M} f))
                        (ring_pow r z (s * c))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[cyclic_four; MOD_LT; RING_OF_INT_SUB; RING_OF_INT_MUL;
                 RING_OF_INT_OF_NUM; RING_POW_POW] THEN
    FOURIER_RING_TAC `r:A ring`
     [`ring_pow r (z:A) (s * c)`; `ring_of_num r M:A`;
      `ring_of_int r ((f:num->int) c):A`;
      `ring_of_int r (isum {j | j < M} (f:num->int)):A`];
    ALL_TAC] THEN
  FOURIER_SUMRW_TAC RING_SUM_SUB THEN
  FOURIER_SUMRW_TAC RING_SUM_LMUL THEN
  FOURIER_SUMRW_TAC RING_SUM_LMUL THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `M:num`; `s:num`]
    RING_SUM_ROOT_OF_UNITY_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[cyclic_eval] THEN
  SIMP_TAC[RING_MUL_RZERO; RING_OF_INT; RING_SUB_RZERO; RING_MUL;
           RING_OF_NUM; RING_SUM]);;

let CYCLIC_NEG_DIVIDES = prove
 (`!M c j. ~(M = 0) /\ j < M
           ==> (M divides ((M - 1) * c + j) <=> j = c MOD M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(M - 1) * c + c = M * c` MP_TAC THENL
   [UNDISCH_TAC `~(M = 0)` THEN SPEC_TAC(`M:num`,`M:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[SUC_SUB1; MULT_CLAUSES];
    ALL_TAC] THEN
  SPEC_TAC(`M - 1`,`m:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `(j == c) (mod M)` THEN CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
    ASM_SIMP_TAC[CONG; MOD_LT]]);;

let CYCLIC_FOUR_INV = prove
 (`!(r:A ring) z M c (f:num->int).
        integral_domain r /\ z IN ring_carrier r /\ ring_order r z = M /\
        ~(M = 0)
        ==> ring_sum r ({t | t < M} DELETE 0)
              (\t. ring_mul r (ring_pow r z (t * ((M - 1) * c)))
                              (cyclic_eval r M (ring_pow r z t) f)) =
            ring_of_int r (cyclic_four M c f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum r {t | t < M}
      (\t. ring_mul r (ring_pow r z (t * ((M - 1) * c)))
                      (cyclic_eval r M (ring_pow r (z:A) t) f)) =
    ring_mul r (ring_of_num r M) (ring_of_int r (f (c MOD M)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[cyclic_eval] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r {t | t < M}
        (\t. ring_sum r {j | j < M}
               (\j. ring_mul r (ring_of_int r (f j))
                      (ring_pow r (z:A) (((M - 1) * c + j) * t))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN FOURIER_CARRIER_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW_POW] THEN
      SUBGOAL_THEN
       `ring_pow r (z:A) (((M - 1) * c + j) * t) =
        ring_mul r (ring_pow r z (t * ((M - 1) * c))) (ring_pow r z (t * j))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN
        SPEC_TAC(`(M - 1) * c`,`e:num`) THEN ARITH_TAC;
        ALL_TAC] THEN
      FOURIER_RING_TAC `r:A ring`
       [`ring_pow r (z:A) (t * ((M - 1) * c))`; `ring_pow r (z:A) (t * j)`;
        `ring_of_int r ((f:num->int) j):A`];
      ALL_TAC] THEN
    FOURIER_SUMRW_TAC RING_SUM_SWAP THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r {j | j < M}
        (\j. if j = c MOD M
             then ring_mul r (ring_of_num r M) (ring_of_int r (f (c MOD M)))
             else ring_0 r:A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FOURIER_SUMRW_TAC RING_SUM_LMUL THEN
      MP_TAC(ISPECL [`r:A ring`; `z:A`; `M:num`; `(M - 1) * c + j`]
        RING_SUM_ROOT_OF_UNITY_POWERS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[CYCLIC_NEG_DIVIDES] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN REWRITE_TAC[RING_OF_INT; RING_OF_NUM];
      REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[MOD_LT_EQ; RING_MUL; RING_OF_INT; RING_OF_NUM]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_DELETE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW; CYCLIC_EVAL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MULT_CLAUSES; RING_POW_0; cyclic_eval; RING_POW_ONE;
              cyclic_four; RING_OF_INT_SUB; RING_OF_INT_MUL;
              RING_OF_INT_OF_NUM] THEN
  SIMP_TAC[RING_OF_INT_ISUM; FINITE_NUMSEG_LT; RING_MUL_RID; RING_MUL_LID;
           RING_OF_INT; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Section 3. The coefficients of the toric series and their templates.      *)
(* modular_toric_xcoeff k u n: the n-th coefficient of x(u) (u/(1 - u)^2 at  *)
(* n = 0); modular_toric_wcoeff: of 1 + 12 x(u); modular_toric_fcoeff: of    *)
(* x(u) + 6 x(u)^2 + 2 a4. For an M-th root of unity u <> 1 of a field, M^2  *)
(* times the first two and M^4 times the third are cyclic_eval k M u of the  *)
(* integer functions modular_toric_xtemplate M n, _wtemplate, _ftemplate.    *)
(* ------------------------------------------------------------------------- *)

let modular_toric_xcoeff = new_definition
 `modular_toric_xcoeff (k:A ring) (u:A) n =
    if n = 0
    then ring_div k u (ring_pow k (ring_sub k (ring_1 k) u) 2)
    else ring_sum k {d | d divides n}
           (\d. ring_mul k (ring_of_num k d)
                  (ring_sub k
                     (ring_add k (ring_pow k u d)
                                 (ring_pow k (ring_inv k u) d))
                     (ring_of_num k 2)))`;;

let modular_toric_wcoeff = new_definition
 `modular_toric_wcoeff (k:A ring) (u:A) n =
    ring_add k (if n = 0 then ring_1 k else ring_0 k)
               (ring_mul k (ring_of_num k 12) (modular_toric_xcoeff k u n))`;;

let modular_toric_fcoeff = new_definition
 `modular_toric_fcoeff (k:A ring) (u:A) n =
    ring_add k
     (ring_add k (modular_toric_xcoeff k u n)
        (ring_mul k (ring_of_num k 6)
           (ring_sum k (0..n)
              (\i. ring_mul k (modular_toric_xcoeff k u i)
                              (modular_toric_xcoeff k u (n - i))))))
     (ring_mul k (ring_of_num k 2)
        (ring_of_int k (modular_tatea4 (\i. if i = 0 then n else 0))))`;;

let MODULAR_TORIC_XCOEFF = prove
 (`!(k:A ring) u n.
        u IN ring_carrier k ==> modular_toric_xcoeff k u n IN ring_carrier k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_toric_xcoeff] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_SUM] THEN FOURIER_CARRIER_TAC);;

let MODULAR_TORIC_WCOEFF = prove
 (`!(k:A ring) u n.
        u IN ring_carrier k ==> modular_toric_wcoeff k u n IN ring_carrier k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_toric_wcoeff] THEN
  MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; MODULAR_TORIC_XCOEFF]]);;

let MODULAR_TORIC_FCOEFF = prove
 (`!(k:A ring) u n.
        u IN ring_carrier k ==> modular_toric_fcoeff k u n IN ring_carrier k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_toric_fcoeff] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM; RING_OF_INT; RING_SUM;
               MODULAR_TORIC_XCOEFF]);;

let modular_toric_xtemplate = new_definition
 `modular_toric_xtemplate M n =
    if n = 0
    then cyclic_conv M (\j. if j = 1 MOD M then &1 else &0)
                       (cyclic_conv M (\j. (&j:int)) (\j. (&j:int)))
    else \j. &M pow 2 *
             isum {d | d divides n}
               (\d. &d * (((if j = d MOD M then &1 else &0) +
                           (if j = ((M - 1) * d) MOD M then &1 else &0)) -
                          &2 * (if j = 0 MOD M then &1 else &0)))`;;

let modular_toric_wtemplate = new_definition
 `modular_toric_wtemplate M n =
    \j. (if n = 0 then &M pow 2 else &0) *
        (if j = 0 MOD M then &1 else &0) +
        &12 * modular_toric_xtemplate M n j`;;

let modular_toric_ftemplate = new_definition
 `modular_toric_ftemplate M n =
    \j. (&M pow 2 * modular_toric_xtemplate M n j +
         &6 * isum (0..n)
                (\i. cyclic_conv M (modular_toric_xtemplate M i)
                                   (modular_toric_xtemplate M (n - i)) j)) +
        (&2 * &M pow 4 * modular_tatea4 (\i. if i = 0 then n else 0)) *
        (if j = 0 MOD M then &1 else &0)`;;

(* The constant term: (1 - u) sum_j j u^j = -M gives                         *)
(* u (sum_j j u^j)^2 = M^2 u/(1 - u)^2.                                      *)
let CYCLIC_EVAL_XTEMPLATE_0 = prove
 (`!(k:A ring) M u.
        field k /\ ~(M = 0) /\ u IN ring_carrier k /\
        ring_pow k u M = ring_1 k /\ ~(u = ring_1 k)
        ==> cyclic_eval k M u (modular_toric_xtemplate M 0) =
            ring_mul k (ring_pow k (ring_of_num k M) 2)
                       (modular_toric_xcoeff k u 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[modular_toric_xtemplate; modular_toric_xcoeff] THEN
  ASM_SIMP_TAC[CYCLIC_EVAL_CONV; CYCLIC_EVAL_DELTA] THEN
  ABBREV_TAC `sj = cyclic_eval k M (u:A) (\j. &j)` THEN
  SUBGOAL_THEN `(sj:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "sj" THEN REWRITE_TAC[CYCLIC_EVAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_sub k (ring_1 k) u) sj)
               (ring_of_num k M) = ring_0 k:A`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `u:A`; `M:num`] RING_SUM_NUM_MUL_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `M:num`]
      RING_SUM_POW_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "sj" THEN REWRITE_TAC[cyclic_eval; RING_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RID; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub k (ring_1 k) u = ring_0 k:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_INV_POW; RING_SUB; RING_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k (ring_1 k) (u:A)`]
    FIELD_MUL_RINV) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1] THEN
  FOURIER_RING_TAC `k:A ring`
   [`ring_inv k (ring_sub k (ring_1 k) (u:A))`; `ring_of_num k M:A`;
    `sj:A`; `u:A`]);;

(* The coefficient n <> 0: u^-1 = u^(M - 1).                                 *)
let CYCLIC_EVAL_XTEMPLATE_N = prove
 (`!(k:A ring) M u n.
        field k /\ ~(M = 0) /\ u IN ring_carrier k /\
        ring_pow k u M = ring_1 k /\ ~(n = 0)
        ==> cyclic_eval k M u (modular_toric_xtemplate M n) =
            ring_mul k (ring_pow k (ring_of_num k M) 2)
                       (modular_toric_xcoeff k u n)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[modular_toric_xtemplate; modular_toric_xcoeff] THEN
  ASM_SIMP_TAC[CYCLIC_EVAL_CMUL; CYCLIC_EVAL_ISUM; FINITE_DIVISORS;
               CYCLIC_EVAL_SUB; CYCLIC_EVAL_ADD; CYCLIC_EVAL_DELTA] THEN
  REWRITE_TAC[RING_OF_INT_POW; RING_OF_INT_OF_NUM; RING_POW_0] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:num` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`; `M:num`] RING_INV_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_POW_POW; RING_MUL_RID; RING_OF_NUM]);;

let CYCLIC_EVAL_XTEMPLATE = prove
 (`!(k:A ring) M u n.
        field k /\ ~(M = 0) /\ u IN ring_carrier k /\
        ring_pow k u M = ring_1 k /\ ~(u = ring_1 k)
        ==> cyclic_eval k M u (modular_toric_xtemplate M n) =
            ring_mul k (ring_pow k (ring_of_num k M) 2)
                       (modular_toric_xcoeff k u n)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CYCLIC_EVAL_XTEMPLATE_0;
    MATCH_MP_TAC CYCLIC_EVAL_XTEMPLATE_N] THEN
  ASM_REWRITE_TAC[]);;

let CYCLIC_EVAL_WTEMPLATE = prove
 (`!(k:A ring) M u n.
        field k /\ ~(M = 0) /\ u IN ring_carrier k /\
        ring_pow k u M = ring_1 k /\ ~(u = ring_1 k)
        ==> cyclic_eval k M u (modular_toric_wtemplate M n) =
            ring_mul k (ring_pow k (ring_of_num k M) 2)
                       (modular_toric_wcoeff k u n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[modular_toric_wtemplate; modular_toric_wcoeff] THEN
  ASM_SIMP_TAC[CYCLIC_EVAL_ADD; CYCLIC_EVAL_CMUL; CYCLIC_EVAL_DELTA; ETA_AX;
               CYCLIC_EVAL_XTEMPLATE] THEN
  REWRITE_TAC[RING_POW_0; RING_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN `modular_toric_xcoeff k (u:A) n IN ring_carrier k` MP_TAC THENL
   [ASM_SIMP_TAC[MODULAR_TORIC_XCOEFF]; ALL_TAC] THEN
  SPEC_TAC(`modular_toric_xcoeff k (u:A) n`,`x:A`) THEN GEN_TAC THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[RING_OF_INT_POW; RING_OF_INT_OF_NUM; RING_OF_INT_0] THEN
  FOURIER_RING_TAC `k:A ring` [`ring_of_num k M:A`; `x:A`]);;

let CYCLIC_EVAL_FTEMPLATE = prove
 (`!(k:A ring) M u n.
        field k /\ ~(M = 0) /\ u IN ring_carrier k /\
        ring_pow k u M = ring_1 k /\ ~(u = ring_1 k)
        ==> cyclic_eval k M u (modular_toric_ftemplate M n) =
            ring_mul k (ring_pow k (ring_of_num k M) 4)
                       (modular_toric_fcoeff k u n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m. modular_toric_xcoeff k (u:A) m IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_TORIC_XCOEFF]; ALL_TAC] THEN
  REWRITE_TAC[modular_toric_ftemplate; modular_toric_fcoeff] THEN
  ASM_SIMP_TAC[CYCLIC_EVAL_ADD; CYCLIC_EVAL_CMUL; CYCLIC_EVAL_ISUM;
               FINITE_NUMSEG; CYCLIC_EVAL_DELTA; ETA_AX; CYCLIC_EVAL_CONV;
               CYCLIC_EVAL_XTEMPLATE] THEN
  REWRITE_TAC[RING_POW_0; RING_OF_INT_MUL; RING_OF_INT_POW;
              RING_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN
   `ring_sum k (0..n)
      (\i. ring_mul k
            (ring_mul k (ring_pow k (ring_of_num k M) 2)
                        (modular_toric_xcoeff k (u:A) i))
            (ring_mul k (ring_pow k (ring_of_num k M) 2)
                        (modular_toric_xcoeff k u (n - i)))) =
    ring_mul k (ring_pow k (ring_of_num k M) 4)
      (ring_sum k (0..n)
         (\i. ring_mul k (modular_toric_xcoeff k u i)
                         (modular_toric_xcoeff k u (n - i))))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN FOURIER_CARRIER_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FOURIER_RING_TAC `k:A ring`
     [`modular_toric_xcoeff k (u:A) i`;
      `modular_toric_xcoeff k (u:A) (n - i)`; `ring_of_num k M:A`];
    ALL_TAC] THEN
  FOURIER_RING_TAC `k:A ring`
   [`ring_sum k (0..n)
       (\i. ring_mul k (modular_toric_xcoeff k (u:A) i)
                       (modular_toric_xcoeff k u (n - i)))`;
    `ring_of_int k (modular_tatea4 (\i. if i = 0 then n else 0)):A`;
    `modular_toric_xcoeff k (u:A) n`; `ring_of_num k M:A`]);;

(* ------------------------------------------------------------------------- *)
(* Section 4. The integer series b_c and d_c: the Fourier components of      *)
(* the templates, coefficient by coefficient; and what their sums against    *)
(* the powers of an element z of order M are.                                *)
(* ------------------------------------------------------------------------- *)

let modular_toric_b = new_definition
 `modular_toric_b M c =
        \m:1->num. cyclic_four M c (modular_toric_wtemplate M (m one))`;;

let modular_toric_d = new_definition
 `modular_toric_d M c =
        \m:1->num. cyclic_four M c (modular_toric_ftemplate M (m one))`;;

let MODULAR_TORIC_B_MOD = prove
 (`!M c. modular_toric_b M (c MOD M) = modular_toric_b M c`,
  REWRITE_TAC[modular_toric_b; CYCLIC_FOUR_MOD]);;

let MODULAR_TORIC_D_MOD = prove
 (`!M c. modular_toric_d M (c MOD M) = modular_toric_d M c`,
  REWRITE_TAC[modular_toric_d; CYCLIC_FOUR_MOD]);;

let MODULAR_TORIC_B_SUM = prove
 (`!(k:A ring) z M s n.
        field k /\ z IN ring_carrier k /\ ring_order k z = M /\
        ~(M = 0) /\ ~(M divides s)
        ==> ring_sum k {c | c < M}
              (\c. ring_mul k (ring_pow k z (s * c))
                     (ring_of_int k (modular_toric_b M c (\v:1. n)))) =
            ring_mul k (ring_pow k (ring_of_num k M) 3)
                       (modular_toric_wcoeff k (ring_pow k z s) n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_toric_b] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `M:num`; `s:num`] RING_ORDER_POW_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CYCLIC_FOUR_SUM; FIELD_IMP_INTEGRAL_DOMAIN;
               CYCLIC_EVAL_WTEMPLATE] THEN
  SUBGOAL_THEN
   `modular_toric_wcoeff k (ring_pow k (z:A) s) n IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[MODULAR_TORIC_WCOEFF]; ALL_TAC] THEN
  SPEC_TAC(`modular_toric_wcoeff k (ring_pow k (z:A) s) n`,`x:A`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  FOURIER_RING_TAC `k:A ring` [`ring_of_num k M:A`; `x:A`]);;

let MODULAR_TORIC_D_SUM = prove
 (`!(k:A ring) z M s n.
        field k /\ z IN ring_carrier k /\ ring_order k z = M /\
        ~(M = 0) /\ ~(M divides s)
        ==> ring_sum k {c | c < M}
              (\c. ring_mul k (ring_pow k z (s * c))
                     (ring_of_int k (modular_toric_d M c (\v:1. n)))) =
            ring_mul k (ring_pow k (ring_of_num k M) 5)
                       (modular_toric_fcoeff k (ring_pow k z s) n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_toric_d] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `M:num`; `s:num`] RING_ORDER_POW_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CYCLIC_FOUR_SUM; FIELD_IMP_INTEGRAL_DOMAIN;
               CYCLIC_EVAL_FTEMPLATE] THEN
  SUBGOAL_THEN
   `modular_toric_fcoeff k (ring_pow k (z:A) s) n IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[MODULAR_TORIC_FCOEFF]; ALL_TAC] THEN
  SPEC_TAC(`modular_toric_fcoeff k (ring_pow k (z:A) s) n`,`x:A`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  FOURIER_RING_TAC `k:A ring` [`ring_of_num k M:A`; `x:A`]);;

(* ------------------------------------------------------------------------- *)
(* Section 5. Over the complex numbers. For zc of order M and a family       *)
(* wf t (0 < t < M) of functions with q-expansions cf t, where kc cf t n is  *)
(* cyclic_eval zc^t of an integer function tf n, the combination             *)
(*   kc sum_{0 < t < M} zc^(t (M - 1) c) wf t                                *)
(* has the integral q-expansion cyclic_four M c (tf n)                       *)
(* (FOURIER_INTEGRAL_QEXP, by CYCLIC_FOUR_INV); and if an element gm of      *)
(* Gamma_0(M) sends wf t to wf (t d), d its lower right entry, it sends the  *)
(* combination for c to the one for c a, a its upper left entry              *)
(* (FOURIER_SLASH).                                                          *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_DIAGONAL_REM = prove
 (`!M gm. ~(M = 0) /\ gm IN congruence_subgroup_0 M
          ==> (num_of_int(gm$1$1 rem &M) * num_of_int(gm$2$2 rem &M)
               == 1) (mod M)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN X_GEN_TAC `M:num` THEN
  DISCH_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT]
  THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&M:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN
  UNDISCH_TAC `(&M:int) divides c` THEN CONV_TAC INTEGER_RULE);;

let FOURIER_INTEGRAL_QEXP = prove
 (`!M zc (wf:num->complex->complex) (cf:num->num->complex)
    (tf:num->num->int) kc c.
        ~(M = 0) /\ ring_order complex_ring zc = M /\
        (!t. qexp1 (wf t)) /\
        (!t n. t < M /\ ~(t = 0) ==> qcoefficient (&1) (wf t) n = cf t n) /\
        (!t n. t < M /\ ~(t = 0)
               ==> cyclic_eval complex_ring M (zc pow t) (tf n) =
                   kc * cf t n)
        ==> is_integral_qexp
             (\z. kc * vsum ({t | t < M} DELETE 0)
                         (\t. zc pow (t * ((M - 1) * c)) * wf t z))
             (\m:1->num. cyclic_four M c (tf (m one)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `nz = {t:num | t < M} DELETE 0` THEN
  SUBGOAL_THEN `FINITE(nz:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "nz" THEN REWRITE_TAC[FINITE_DELETE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:num. t IN nz ==> t < M /\ ~(t = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "nz" THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`wf:num->complex->complex`;
                 `\t:num. zc pow (t * ((M - 1) * c))`; `nz:num->bool`]
        QCOEFF_VSUM_QEXP1) THEN
  MP_TAC(ISPECL [`wf:num->complex->complex`;
                 `\t:num. zc pow (t * ((M - 1) * c))`; `nz:num->bool`]
        QEXP1_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`kc:complex`;
    `\z:complex. vsum nz
        (\t:num. zc pow (t * ((M - 1) * c)) *
                 (wf:num->complex->complex) t z)`] QEXP1_CMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`complex_ring`; `zc:complex`; `M:num`; `c:num`;
                 `(tf:num->num->int) n`] CYCLIC_FOUR_INV) THEN
  ASM_REWRITE_TAC[INTEGRAL_DOMAIN_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
                  COMPLEX_RING_POW; COMPLEX_RING_OF_INT] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP COMPLEX_RING_SUM th]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP VSUM_COMPLEX_LMUL th)]) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(t:num) IN nz`)) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

let FOURIER_SLASH = prove
 (`!M zc w (wf:num->complex->complex) kc c gm z.
        ~(M = 0) /\ ring_order complex_ring zc = M /\
        gm IN congruence_subgroup_0 M /\ z IN upper_halfplane /\
        (!t x. x IN upper_halfplane
               ==> modular_slash (&w) gm (wf t) x =
                   wf (t * num_of_int(gm$2$2 rem &M)) x) /\
        (!t x. x IN upper_halfplane ==> wf (t MOD M) x = wf t x)
        ==> modular_slash (&w) gm (\x. kc * vsum ({t | t < M} DELETE 0)
                                     (\t. zc pow (t * ((M - 1) * c)) * wf t x))
                                         z =
            kc * vsum ({t | t < M} DELETE 0)
                   (\t. zc pow (t * ((M - 1) *
                                (c * num_of_int(gm$1$1 rem &M)))) *
                        wf t z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `gm:mat2`] GAMMA0_DIAGONAL_REM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ag = num_of_int((gm:mat2)$1$1 rem &M)` THEN
  ABBREV_TAC `dg = num_of_int((gm:mat2)$2$2 rem &M)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `coprime(dg:num,M)` ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  ABBREV_TAC `nz = {t:num | t < M} DELETE 0` THEN
  SUBGOAL_THEN `FINITE(nz:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "nz" THEN REWRITE_TAC[FINITE_DELETE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[SLASH_CMUL] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP SLASH_VSUM th]) THEN
  REWRITE_TAC[SLASH_CMUL] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `M:num`; `dg:num`;
    `\t:num. zc pow (t * ((M - 1) * (c * ag))) *
             (wf:num->complex->complex) t z`]
   RING_SUM_MOD_MULT_REINDEX_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP COMPLEX_RING_SUM th]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN BINOP_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `zc:complex`; `t * ((M - 1) * c)`;
                   `(dg * t) MOD M * ((M - 1) * (c * ag))`]
          RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_POW] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`dg * t`; `M:num`] CONG_MOD) THEN
    UNDISCH_TAC `(ag * dg == 1) (mod M)` THEN
    SPEC_TAC(`(dg * t) MOD M`,`q:num`) THEN
    SPEC_TAC(`M - 1`,`m:num`) THEN CONV_TAC NUMBER_RULE;
    ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Weierstrass forms W_t of weight 2 on Gamma_1(M) with zc of order M:   *)
(* W_t depends on t MOD M, an element of Gamma_0(M) sends W_t to W_(t d),    *)
(* and for 0 < t < M the q-expansion of W_t is 1 + 12 x(zc^t).               *)
(* ------------------------------------------------------------------------- *)

let WEIERSTRASS_GAMMA1_FORMS = prove
 (`!M. ~(M = 0)
       ==> ?(wf:num->complex->complex) zc.
              ring_order complex_ring zc = M /\
              (!t. modular_form 2 (congruence_subgroup_1 M) (wf t)) /\
              (!t x. x IN upper_halfplane ==> wf (t MOD M) x = wf t x) /\
              (!t gm x. gm IN congruence_subgroup_0 M /\ x IN upper_halfplane
                        ==> modular_slash (&2) gm (wf t) x =
                            wf (t * num_of_int(gm$2$2 rem &M)) x) /\
              (!t n. t < M /\ ~(t = 0)
                     ==> qcoefficient (&1) (wf t) n =
                         modular_toric_wcoeff complex_ring (zc pow t) n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    EXISTS_GAMMA1_TWO_EQ_WEIERSTRASSP_AND_SLASH_AND_QEXPANSION_COEFF) THEN
  DISCH_THEN(X_CHOOSE_THEN `wf:num->complex->complex` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`wf:num->complex->complex`; `cexp(Cx(&2) * Cx pi * ii / Cx(&M))`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_ORDER_COMPLEX_ROOT_OF_UNITY) THEN
    REWRITE_TAC[CX_MUL; GSYM COMPLEX_MUL_ASSOC];
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MOD_MOD_REFL];
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:num`; `n:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:num`; `n:num`]) THEN
  ASM_SIMP_TAC[MOD_LT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[modular_toric_wcoeff; modular_toric_xcoeff;
              COMPLEX_RING_CLAUSES; COMPLEX_RING_DIV; COMPLEX_RING_POW;
              COMPLEX_RING_SUB; COMPLEX_RING_INV; COMPLEX_RING_OF_NUM] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM; FINITE_DIVISORS] THEN
  REWRITE_TAC[COMPLEX_POW_POW; GSYM COMPLEX_POW_INV; COMPLEX_ADD_LID] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB; FINITE_DIVISORS] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The form (f^2 - E_4)/24 of weight 4 made from a form f of weight 2: its   *)
(* slash action and, when the q-expansion of f is 1 + 12 a, its q-expansion  *)
(* a + 6 a^2 + 2 a4 (E_4 = 1 - 48 a4).                                       *)
(* ------------------------------------------------------------------------- *)

let modular_toric_fform = new_definition
 `modular_toric_fform (f:complex->complex) =
        \z. inv(Cx(&24)) * (f z * f z - eisenstein_e 4 z)`;;

let MODULAR_TORIC_FFORM_MODULAR = prove
 (`!M f. modular_form 2 (congruence_subgroup_1 M) f
         ==> modular_form 4 (congruence_subgroup_1 M) (modular_toric_fform f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_toric_fform] THEN
  MATCH_MP_TAC MODULAR_FORM_CMUL THEN MATCH_MP_TAC MODULAR_FORM_SUB THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`2`; `2`; `congruence_subgroup_1 M`; `f:complex->complex`;
                   `f:complex->complex`] MODULAR_FORM_PRODUCT) THEN
    ASM_REWRITE_TAC[ARITH];
    REWRITE_TAC[MODULAR_FORM_ALT; ETA_AX] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `group_carrier modular_group` THEN
    REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GSYM MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN REWRITE_TAC[ARITH]]);;

let MODULAR_TORIC_FFORM_SLASH = prove
 (`!f gm x. gm IN group_carrier modular_group /\ x IN upper_halfplane
            ==> modular_slash (&4) gm (modular_toric_fform f) x =
                modular_toric_fform (modular_slash (&2) gm f) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_toric_fform] THEN
  REWRITE_TAC[SLASH_CMUL; SLASH_SUB; ETA_AX] THEN
  MP_TAC(ISPECL [`2`; `2`; `gm:mat2`; `f:complex->complex`;
                 `f:complex->complex`] SLASH_PRODUCT) THEN
  REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPEC `4` EISNORM_MODULAR_FORM) THEN
  REWRITE_TAC[ARITH; MODULAR_FORM] THEN
  DISCH_THEN(MP_TAC o SPECL [`gm:mat2`; `x:complex`] o CONJUNCT1 o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let MODULAR_TORIC_FFORM_QCOEFF =
  let delta_first = prove
   (`!n (h:num->complex).
        vsum (0..n) (\i. (if i = 0 then Cx(&1) else Cx(&0)) * h i) = h 0`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum (0..n) (\i. if i = 0 then (h:num->complex) 0 else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0; LE_REFL]])
  and delta_last = prove
   (`!n (h:num->complex).
        vsum (0..n) (\i. h i * (if n - i = 0 then Cx(&1) else Cx(&0))) =
        h n`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum (0..n) (\i. if i = n then (h:num->complex) n else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      SUBGOAL_THEN `n - i = 0 <=> i = n` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0; LE_REFL]])
  and e4_a4 = prove
   (`!n. Cx(if n = 0 then &1 else &240 * &(divisor_sum 3 n)) =
         (if n = 0 then Cx(&1) else Cx(&0)) -
         Cx(&48) *
         Cx(real_of_int(modular_tatea4 (\i. if i = 0 then n else 0)))`,
    GEN_TAC THEN REWRITE_TAC[MODULAR_TATEA4_COEFF] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[EMPTY_GSPEC; ISUM_CLAUSES; INT_NEG_0; int_of_num_th] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[int_neg_th; int_isum; int_mul_th; int_pow_th;
                  int_of_num_th] THEN
      ASM_SIMP_TAC[divisor_sum; REAL_OF_NUM_SUM; FINITE_DIVISORS;
                   GSYM REAL_OF_NUM_POW; SUM_LMUL] THEN
      REWRITE_TAC[GSYM CX_NEG; GSYM CX_MUL; GSYM CX_SUB; CX_INJ] THEN
      SPEC_TAC(`sum {d | d divides n} (\x. &x pow 3)`,`s:real`) THEN
      REAL_ARITH_TAC]) in
  prove
   (`!f (a:num->complex).
        qexp1 f /\
        (!i. qcoefficient (&1) f i =
             (if i = 0 then Cx(&1) else Cx(&0)) + Cx(&12) * a i)
        ==> qexp1 (modular_toric_fform f) /\
            !n. qcoefficient (&1) (modular_toric_fform f) n =
                (a n + Cx(&6) * vsum (0..n) (\i. a i * a (n - i))) +
                Cx(&2) *
                Cx(real_of_int
                    (modular_tatea4 (\i. if i = 0 then n else 0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `qexp1 (eisenstein_e 4)` ASSUME_TAC THENL
     [MP_TAC(SPEC `4` (CONJUNCT2(CONJUNCT2 QEXP1_LEV2))) THEN
      REWRITE_TAC[ARITH] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `f:complex->complex`]
      QEXP1_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
           [`\z:complex. (f:complex->complex) z * f z`; `eisenstein_e 4`]
      QEXP1_SUB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`inv(Cx(&24))`;
      `\z:complex. (f:complex->complex) z * f z - eisenstein_e 4 z`]
     QEXP1_CMUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[modular_toric_fform] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[QCOEFF_E4_SIGMA; e4_a4] THEN
    SUBGOAL_THEN
     `vsum (0..n)
        (\i. ((if i = 0 then Cx(&1) else Cx(&0)) + Cx(&12) * a i) *
             ((if n - i = 0 then Cx(&1) else Cx(&0)) +
              Cx(&12) * a (n - i))) =
      (if n = 0 then Cx(&1) else Cx(&0)) + Cx(&24) * a n +
      Cx(&144) * vsum (0..n) (\i. a i * a (n - i))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `vsum (0..n)
          (\i. (if i = 0 then Cx(&1) else Cx(&0)) *
               ((if n - i = 0 then Cx(&1) else Cx(&0)) +
                Cx(&12) * (a:num->complex) (n - i))) +
        Cx(&12) *
        vsum (0..n) (\i. a i * (if n - i = 0 then Cx(&1) else Cx(&0))) +
        Cx(&144) * vsum (0..n) (\i. a i * a (n - i))` THEN
      CONJ_TAC THENL
       [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; FINITE_NUMSEG] THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        SPEC_TAC(`if n - i = 0 then Cx(&1) else Cx(&0)`,`ub:complex`) THEN
        SPEC_TAC(`if i = 0 then Cx(&1) else Cx(&0)`,`ua:complex`) THEN
        SPEC_TAC(`(a:num->complex) (n - i)`,`y:complex`) THEN
        SPEC_TAC(`(a:num->complex) i`,`x:complex`) THEN
        CONV_TAC COMPLEX_RING;
        REWRITE_TAC[delta_first; delta_last; SUB_0] THEN
        SPEC_TAC(`vsum (0..n) (\i. (a:num->complex) i * a (n - i))`,
                 `s:complex`) THEN
        SPEC_TAC(`if n = 0 then Cx(&1) else Cx(&0)`,`e:complex`) THEN
        SPEC_TAC(`(a:num->complex) n`,`x:complex`) THEN
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    SPEC_TAC(`vsum (0..n) (\i. (a:num->complex) i * a (n - i))`,
             `s:complex`) THEN
    SPEC_TAC(`Cx(real_of_int(modular_tatea4 (\i. if i = 0 then n else 0)))`,
             `y:complex`) THEN
    SPEC_TAC(`(a:num->complex) n`,`x:complex`) THEN
    SPEC_TAC(`if n = 0 then Cx(&1) else Cx(&0)`,`e:complex`) THEN
    CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The families B_c = M^2 sum_t zc^(t (M - 1) c) W_t (weight 2) and          *)
(* D_c = M^4 sum_t zc^(t (M - 1) c) (W_t^2 - E_4)/24 (weight 4) on           *)
(* Gamma_1(M), t over the nonzero residues: integral q-expansions b_c, d_c,  *)
(* the action of Gamma_0(M), and B_c, D_c depend on c mod M only.            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TORIC_FOURIER_FORMS = prove
 (`!M. ~(M = 0)
       ==> ?bf df.
              (!c. modular_form 2 (congruence_subgroup_1 M) (bf c)) /\
              (!c. modular_form 4 (congruence_subgroup_1 M) (df c)) /\
              (!c. is_integral_qexp (bf c) (modular_toric_b M c)) /\
              (!c. is_integral_qexp (df c) (modular_toric_d M c)) /\
              (!c gm z. gm IN congruence_subgroup_0 M /\ z IN upper_halfplane
                        ==> modular_slash (&2) gm (bf c) z =
                            bf (c * num_of_int(gm$1$1 rem &M)) z /\
                            modular_slash (&4) gm (df c) z =
                            df (c * num_of_int(gm$1$1 rem &M)) z) /\
              (!c. bf (c MOD M) = bf c) /\ (!c. df (c MOD M) = df c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WEIERSTRASS_GAMMA1_FORMS) THEN
  DISCH_THEN(X_CHOOSE_THEN `wf:num->complex->complex`
   (X_CHOOSE_THEN `zc:complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!t. qexp1 ((wf:num->complex->complex) t)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`2`; `congruence_subgroup_1 M`] THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. qexp1 (modular_toric_fform ((wf:num->complex->complex) t))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`4`; `congruence_subgroup_1 M`] THEN
    ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION;
                 MODULAR_TORIC_FFORM_MODULAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t < M /\ ~(t = 0)
        ==> (zc pow t) pow M = Cx(&1) /\ ~(zc pow t = Cx(&1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `zc:complex`; `M:num`; `t:num`]
      RING_ORDER_POW_ROOT) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_POW] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t n. t < M /\ ~(t = 0)
           ==> cyclic_eval complex_ring M (zc pow t)
                 (modular_toric_wtemplate M n) =
               Cx(&M) pow 2 *
               modular_toric_wcoeff complex_ring (zc pow t) n) /\
    (!t n. t < M /\ ~(t = 0)
           ==> cyclic_eval complex_ring M (zc pow t)
                 (modular_toric_ftemplate M n) =
               Cx(&M) pow 4 *
               modular_toric_fcoeff complex_ring (zc pow t) n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `M:num`; `zc pow t`; `n:num`]
        CYCLIC_EVAL_WTEMPLATE);
      MP_TAC(ISPECL [`complex_ring`; `M:num`; `zc pow t`; `n:num`]
        CYCLIC_EVAL_FTEMPLATE)] THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
                 COMPLEX_RING_POW; COMPLEX_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t n. t < M /\ ~(t = 0)
          ==> qcoefficient (&1)
              (modular_toric_fform ((wf:num->complex->complex) t))
                     n =
              modular_toric_fcoeff complex_ring (zc pow t) n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(wf:num->complex->complex) t`;
      `modular_toric_xcoeff complex_ring (zc pow t)`]
     MODULAR_TORIC_FFORM_QCOEFF) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[modular_toric_wcoeff; COMPLEX_RING_CLAUSES;
                   COMPLEX_RING_OF_NUM];
      DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2)] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[modular_toric_fcoeff; COMPLEX_RING_CLAUSES;
                COMPLEX_RING_OF_NUM; COMPLEX_RING_OF_INT] THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\c z. Cx(&M) pow 2 *
           vsum ({t | t < M} DELETE 0)
                (\t. zc pow (t * ((M - 1) * c)) *
                     (wf:num->complex->complex) t z)`;
    `\c z. Cx(&M) pow 4 *
           vsum ({t | t < M} DELETE 0)
                (\t. zc pow (t * ((M - 1) * c)) *
                     modular_toric_fform ((wf:num->complex->complex) t) z)`]
  THEN REWRITE_TAC[] THEN
  (let periodic_tac =
     GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
     AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:num` THEN
     DISCH_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
     MP_TAC(ISPECL [`complex_ring`; `zc:complex`; `t * ((M - 1) * c MOD M)`;
                    `t * ((M - 1) * c)`] RING_POW_EQ_GEN) THEN
     ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_POW] THEN
     DISCH_THEN SUBST1_TAC THEN
     MP_TAC(SPECL [`c:num`; `M:num`] CONG_MOD) THEN
     SPEC_TAC(`c MOD M`,`q:num`) THEN SPEC_TAC(`M - 1`,`m:num`) THEN
     CONV_TAC NUMBER_RULE in
   REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MODULAR_FORM_CMUL THEN
    MATCH_MP_TAC MODULAR_FORM_VSUM THEN
    ASM_REWRITE_TAC[FINITE_DELETE; FINITE_NUMSEG_LT];
    GEN_TAC THEN MATCH_MP_TAC MODULAR_FORM_CMUL THEN
    MATCH_MP_TAC MODULAR_FORM_VSUM THEN
    ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG_LT; ETA_AX;
                 MODULAR_TORIC_FFORM_MODULAR];
    GEN_TAC THEN REWRITE_TAC[modular_toric_b] THEN
    MP_TAC(ISPECL
     [`M:num`; `zc:complex`; `wf:num->complex->complex`;
      `\t n. modular_toric_wcoeff complex_ring (zc pow t) n`;
      `modular_toric_wtemplate M`; `Cx(&M) pow 2`; `c:num`]
     FOURIER_INTEGRAL_QEXP) THEN
    ASM_SIMP_TAC[];
    GEN_TAC THEN REWRITE_TAC[modular_toric_d] THEN
    MP_TAC(ISPECL
     [`M:num`; `zc:complex`;
      `\t. modular_toric_fform ((wf:num->complex->complex) t)`;
      `\t n. modular_toric_fcoeff complex_ring (zc pow t) n`;
      `modular_toric_ftemplate M`; `Cx(&M) pow 4`; `c:num`]
     FOURIER_INTEGRAL_QEXP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC; periodic_tac; periodic_tac]) THEN
  MAP_EVERY X_GEN_TAC [`c:num`; `gm:mat2`; `z:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `gm IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`M:num`; `zc:complex`; `2`; `wf:num->complex->complex`;
      `Cx(&M) pow 2`; `c:num`; `gm:mat2`; `z:complex`] FOURIER_SLASH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[])];
    MP_TAC(ISPECL
     [`M:num`; `zc:complex`; `4`;
      `\t. modular_toric_fform ((wf:num->complex->complex) t)`;
      `Cx(&M) pow 4`; `c:num`; `gm:mat2`; `z:complex`] FOURIER_SLASH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULAR_TORIC_FFORM_SLASH] THEN
      ASM_SIMP_TAC[modular_toric_fform];
      DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[])]]);;

(* ------------------------------------------------------------------------- *)
(* Section 6. Over a field k: the toric series as images of power series,    *)
(* and the two identities, coefficient by coefficient.                       *)
(* ------------------------------------------------------------------------- *)

(* A constant times a power series, coefficientwise; the image of an         *)
(* integer series; natural numbers in the Laurent field.                     *)
let COEFF_POWSER_MUL_CONST = prove
 (`!(r:A ring) c (p:(1->num)->A) n.
        c IN ring_carrier r /\ ring_powerseries r p
        ==> coeff n (poly_mul r (poly_const r c) p) =
            ring_mul r c (coeff n p)`,
  SIMP_TAC[POWSER_MUL_CONST; COEFF]);;

let RING_POWERSERIES_RING_OF_INT = prove
 (`!(r:A ring) (q:(1->num)->int).
        ring_powerseries r (\m. ring_of_int r (q m))`,
  REWRITE_TAC[RING_POWERSERIES_COEFF; COEFF; RING_OF_INT]);;

let LAURENT_RING_OF_NUM = prove
 (`!(k:A ring) n.
        field k
        ==> ring_of_num (laurent_field k) n =
            laurent_embed k (poly_const k (ring_of_num k n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM laurent_const] THEN
  CONV_TAC SYM_CONV THEN SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_NUM THEN
  ASM_SIMP_TAC[LAURENT_CONST]);;

let LAURENT_RING_OF_NUM_POW = prove
 (`!(k:A ring) n e.
        field k
        ==> ring_pow (laurent_field k) (ring_of_num (laurent_field k) n) e =
            laurent_const k (ring_pow k (ring_of_num k n) e)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
             MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; RING_OF_NUM]));;

(* The x-coordinate of the toric point is the image of the power series      *)
(* with the coefficients modular_toric_xcoeff.                               *)
let MODULAR_TORICPOINT_FST_XCOEFF = prove
 (`!(k:A ring) u.
        field k /\ u IN ring_carrier k
        ==> FST(modular_toricpoint k 1 u) =
            laurent_embed k (\m:1->num. modular_toric_xcoeff k u (m one))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?s:(1->num)->A.
        s IN ring_carrier(powser_ring k (:1)) /\
        FST(modular_toricpoint k 1 u) = laurent_embed k s`
  (X_CHOOSE_THEN `s:(1->num)->A` STRIP_ASSUME_TAC) THENL
   [REWRITE_TAC[MODULAR_TORICPOINT_FST] THEN
    W(fun (asl,w) ->
        EXISTS_TAC(rand(lhand(rand(snd(dest_exists w)))))) THEN
    REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF] THEN GEN_TAC THEN
    REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_SUM; RING_POW; RING_1; RING_MUL;
                 RING_OF_NUM; RING_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(1->num)->A`; `&n:int`]
    LAURENT_COEFF_EMBED) THEN
  ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COEFF] THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_SIMP_TAC[MODULAR_TORICPOINT_FST_COEFF_ZERO; modular_toric_xcoeff];
    MP_TAC(ISPECL [`k:A ring`; `1`; `u:A`; `n:num`]
      MODULAR_TORICPOINT_FST_COEFF_MUL) THEN
    ASM_REWRITE_TAC[ARITH; MULT_CLAUSES; modular_toric_xcoeff]]);;

(* A constant times the image of a power series ys as a combination of       *)
(* integer series p c with coefficients z^(s c): it suffices that the        *)
(* coefficients agree.                                                       *)
let LAURENT_CONST_MUL_EMBED_EQ_SUM = prove
 (`!(k:A ring) M z s (p:num->(1->num)->int) cn ys.
        field k /\ z IN ring_carrier k /\ cn IN ring_carrier k /\
        ys IN ring_carrier(powser_ring k (:1)) /\
        (!n. ring_sum k {c | c < M}
               (\c. ring_mul k (ring_pow k z (s * c))
                               (ring_of_int k (p c (\v:1. n)))) =
             ring_mul k cn (coeff n ys))
        ==> ring_mul (laurent_field k) (laurent_const k cn)
                                       (laurent_embed k ys) =
            ring_sum (laurent_field k) {c | c < M}
              (\c. ring_mul (laurent_field k)
                     (laurent_const k (ring_pow k z (s * c)))
                     (int_series_c k (p c)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LRF_EMBED) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "mul") (K ALL_TAC))))))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring (k:A ring) (:1),laurent_field k)
                     (laurent_embed k)`
  (LABEL_TAC "hom") THENL
   [ASM_SIMP_TAC[LRF_BASICS; RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries k (ys:(1->num)->A)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_POWERSERIES_COEFF] THEN
    ASM_REWRITE_TAC[GSYM LRW_POWSER1_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. poly_mul k (poly_const k (ring_pow k (z:A) (s * c)))
          (\m:1->num. ring_of_int k ((p:num->(1->num)->int) c m)) IN
        ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 POWSER_CLAUSES); IN_ELIM_THM] THEN
    MATCH_MP_TAC RING_POWERSERIES_MUL THEN
    ASM_SIMP_TAC[RING_POWERSERIES_CONST; RING_POW;
                 RING_POWERSERIES_RING_OF_INT];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `laurent_embed k (poly_mul k (poly_const k (cn:A)) ys)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[laurent_const] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[POWSER_CONST];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `laurent_embed k
     (ring_sum (powser_ring k (:1)) {c | c < M}
        (\c. poly_mul k (poly_const k (ring_pow k (z:A) (s * c)))
               (\m:1->num. ring_of_int k ((p:num->(1->num)->int) c m))))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
    X_GEN_TAC `n:num` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POWSER_SUM o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT] THEN X_GEN_TAC `c:num` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_POWERSERIES_MUL THEN
      ASM_SIMP_TAC[RING_POWERSERIES_CONST; RING_POW;
                   RING_POWERSERIES_RING_OF_INT];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COEFF_POWSER_MUL_CONST; RING_POW;
                 RING_POWERSERIES_RING_OF_INT] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `n:num`) THEN
    REWRITE_TAC[COEFF];
    ALL_TAC] THEN
  USE_THEN "hom" (fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand)
       (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; laurent_const; INT_SERIES_C] THEN
  USE_THEN "mul" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[POWSER_CONST; RING_POW] THEN
  REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]);;

(* The series 1 + 12 x(u) and x(u) + 6 x(u)^2 + 2 a4 as images of power      *)
(* series with the coefficients modular_toric_wcoeff, modular_toric_fcoeff.  *)
let MODULAR_TORIC_WSERIES = prove
 (`!(k:A ring) u.
        field k /\ u IN ring_carrier k
        ==> ?ys. ys IN ring_carrier(powser_ring k (:1)) /\
                 ring_add (laurent_field k) (ring_1 (laurent_field k))
                  (ring_mul (laurent_field k)
                     (ring_of_num (laurent_field k) 12)
                     (FST(modular_toricpoint k 1 u))) =
                 laurent_embed k ys /\
                 !n. coeff n ys = modular_toric_wcoeff k u n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `xs = \m:1->num. modular_toric_xcoeff k (u:A) (m one)` THEN
  SUBGOAL_THEN `!n. coeff n (xs:(1->num)->A) = modular_toric_xcoeff k u n`
  ASSUME_TAC THENL
   [EXPAND_TAC "xs" THEN REWRITE_TAC[COEFF]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries k (xs:(1->num)->A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POWERSERIES_COEFF; MODULAR_TORIC_XCOEFF]; ALL_TAC] THEN
  SUBGOAL_THEN `(xs:(1->num)->A) IN ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LRW_POWSER1_CARRIER; MODULAR_TORIC_XCOEFF]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LRF_EMBED) THEN
  STRIP_ASSUME_TAC(ISPEC `k:A ring` LRF_POWSER_CLOSED) THEN
  SUBGOAL_THEN
   `poly_const k (ring_of_num k 12):(1->num)->A IN
    ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL [REWRITE_TAC[POWSER_CONST; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul k (poly_const k (ring_of_num k 12)) (xs:(1->num)->A) IN
    ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `poly_add k (poly_1 k)
      (poly_mul k (poly_const k (ring_of_num k 12)) (xs:(1->num)->A))` THEN
  ASM_SIMP_TAC[MODULAR_TORICPOINT_FST_XCOEFF; LAURENT_RING_OF_NUM] THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_1; COEFF_POWSER_MUL_CONST;
               RING_OF_NUM; modular_toric_wcoeff]);;

let MODULAR_TORIC_FSERIES = prove
 (`!(k:A ring) u.
        field k /\ u IN ring_carrier k
        ==> ?ys. ys IN ring_carrier(powser_ring k (:1)) /\
                 ring_add (laurent_field k)
                  (ring_add (laurent_field k)
                     (FST(modular_toricpoint k 1 u))
                     (ring_mul (laurent_field k)
                        (ring_of_num (laurent_field k) 6)
                        (ring_pow (laurent_field k)
                           (FST(modular_toricpoint k 1 u)) 2)))
                  (ring_mul (laurent_field k)
                     (ring_of_num (laurent_field k) 2)
                     (laurent_ofint k modular_tatea4)) =
                 laurent_embed k ys /\
                 !n. coeff n ys = modular_toric_fcoeff k u n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `xs = \m:1->num. modular_toric_xcoeff k (u:A) (m one)` THEN
  ABBREV_TAC
   `a4s = \m:1->num.
            ring_of_int (k:A ring)
              (modular_tatea4 (\i. if i = 0 then m one else 0))` THEN
  SUBGOAL_THEN `!n. coeff n (xs:(1->num)->A) = modular_toric_xcoeff k u n`
  ASSUME_TAC THENL
   [EXPAND_TAC "xs" THEN REWRITE_TAC[COEFF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. coeff n (a4s:(1->num)->A) =
        ring_of_int k (modular_tatea4 (\i. if i = 0 then n else 0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "a4s" THEN REWRITE_TAC[COEFF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries k (xs:(1->num)->A) /\
    ring_powerseries k (a4s:(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POWERSERIES_COEFF; MODULAR_TORIC_XCOEFF; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(xs:(1->num)->A) IN ring_carrier(powser_ring k (:1)) /\
    (a4s:(1->num)->A) IN ring_carrier(powser_ring k (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LRW_POWSER1_CARRIER; MODULAR_TORIC_XCOEFF; RING_OF_INT];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LRF_EMBED) THEN
  STRIP_ASSUME_TAC(ISPEC `k:A ring` LRF_POWSER_CLOSED) THEN
  SUBGOAL_THEN
   `poly_const k (ring_of_num k 6):(1->num)->A IN
    ring_carrier(powser_ring k (:1)) /\
    poly_const k (ring_of_num k 2):(1->num)->A IN
    ring_carrier(powser_ring k (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_CONST; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul k (xs:(1->num)->A) xs IN ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul k (poly_const k (ring_of_num k 6))
               (poly_mul k (xs:(1->num)->A) xs) IN
    ring_carrier(powser_ring k (:1)) /\
    poly_mul k (poly_const k (ring_of_num k 2)) (a4s:(1->num)->A) IN
    ring_carrier(powser_ring k (:1))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_add k (xs:(1->num)->A)
      (poly_mul k (poly_const k (ring_of_num k 6)) (poly_mul k xs xs)) IN
    ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `poly_add k
      (poly_add k (xs:(1->num)->A)
         (poly_mul k (poly_const k (ring_of_num k 6)) (poly_mul k xs xs)))
      (poly_mul k (poly_const k (ring_of_num k 2)) (a4s:(1->num)->A))` THEN
  ASM_SIMP_TAC[MODULAR_TORICPOINT_FST_XCOEFF; LAURENT_RING_OF_NUM;
               laurent_ofint; RING_POW_2] THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POWSER_MUL_CONST; RING_OF_NUM;
               RING_POWERSERIES_MUL] THEN
  ASM_SIMP_TAC[COEFF_POLY_MUL; modular_toric_fcoeff]);;

(* The two identities.                                                       *)
let MODULAR_TORIC_FOURIER_IDENTITIES = prove
 (`!(k:A ring) z M s.
        field k /\ z IN ring_carrier k /\ ring_order k z = M /\
        ~(M = 0) /\ ~(M divides s)
        ==> ring_mul (laurent_field k)
              (ring_pow (laurent_field k) (ring_of_num (laurent_field k) M) 3)
              (ring_add (laurent_field k) (ring_1 (laurent_field k))
                 (ring_mul (laurent_field k)
                    (ring_of_num (laurent_field k) 12)
                    (FST(modular_toricpoint k 1 (ring_pow k z s))))) =
            ring_sum (laurent_field k) {c | c < M}
              (\c. ring_mul (laurent_field k)
                     (laurent_const k (ring_pow k z (s * c)))
                     (int_series_c k (modular_toric_b M c))) /\
            ring_mul (laurent_field k)
              (ring_pow (laurent_field k) (ring_of_num (laurent_field k) M) 5)
              (ring_add (laurent_field k)
                 (ring_add (laurent_field k)
                    (FST(modular_toricpoint k 1 (ring_pow k z s)))
                    (ring_mul (laurent_field k)
                       (ring_of_num (laurent_field k) 6)
                       (ring_pow (laurent_field k)
                          (FST(modular_toricpoint k 1 (ring_pow k z s))) 2)))
                 (ring_mul (laurent_field k)
                    (ring_of_num (laurent_field k) 2)
                    (laurent_ofint k modular_tatea4))) =
            ring_sum (laurent_field k) {c | c < M}
              (\c. ring_mul (laurent_field k)
                     (laurent_const k (ring_pow k z (s * c)))
                     (int_series_c k (modular_toric_d M c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAURENT_RING_OF_NUM_POW] THEN
  SUBGOAL_THEN `ring_pow k (z:A) s IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_pow k (z:A) s`]
      MODULAR_TORIC_WSERIES);
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k (z:A) s`]
      MODULAR_TORIC_FSERIES)] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ys:(1->num)->A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LAURENT_CONST_MUL_EMBED_EQ_SUM THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_NUM; MODULAR_TORIC_B_SUM;
               MODULAR_TORIC_D_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_tate_fourier_saved_interface;;
type_invention_error := mg_tate_fourier_saved_tie;;
