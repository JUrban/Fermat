(* ========================================================================= *)
(* Modular forms for Gamma0(2), the level 2 analogue of M = C[E4, E6]. The   *)
(* generators are                                                            *)
(*   F = 2 E_2(2z) - E_2(z) = 1 + 24 q + 24 q^2 + ...   (weight 2)           *)
(*   G = (E_4(z) - E_4(2z))/240 = q + 8 q^2 + ...       (weight 4)           *)
(* (lev2f, lev2g). For even k the products F^((k-4j)/2) G^j,                 *)
(* j = 0, ..., k DIV 4, form a basis of M_k(Gamma0(2)) (LEVEL_TWO_FBASIS),   *)
(* every form has unique coefficients in it (LEVEL_TWO_EXPANSION), and       *)
(* dim M_k(Gamma0(2)) is k DIV 4 + 1 for even k and 0 for odd k              *)
(* (FDIM_LEVEL_TWO). The cusp form H = G (F^2 - 64 G) = q - 8 q^2 + ... of   *)
(* weight 8 (lev2h) gives S_k(Gamma0(2)) = H M_(k-8)(Gamma0(2))              *)
(* (CUSP_FORM_LEVEL_TWO_DIV) and dim S_k(Gamma0(2)) = k DIV 4 - 1 for even k *)
(* (FDIM_CUSP_LEVEL_TWO), and H is a normalized newform of level 2 and       *)
(* weight 8 (NORMNEW_LEV2H).                                                 *)
(*                                                                           *)
(* The basis. Products of q-expansions on Gamma0(N) are Cauchy products, so  *)
(* orders at infinity add (QCOEFF_GAMMA0_MUL_LOW, QCOEFF_GAMMA0_POW_LOW),    *)
(* and F^((k-4j)/2) G^j starts with q^j (QCOEFF_LEV2BASIS). Forms whose      *)
(* expansions start at distinct powers of q are independent                  *)
(* (FINDEP_TRIANGULAR). Since [SL2(Z) : Gamma0(2)] = 3, the coefficients at  *)
(* q^0, ..., q^(k DIV 4) determine a form (LEVEL_TWO_STURM), and an          *)
(* independent set of that size is a basis (FBASIS_FINDEP_FDIMLE). Unlike    *)
(* the level one proof, there is no division by Delta.                       *)
(*                                                                           *)
(* Identities and the Fricke involution. The Sturm bound with two            *)
(* coefficients gives E_4 = F^2 + 192 G and E_6 = F (F^2 - 576 G), and also  *)
(* E_4(2z) = F^2 - 48 G and E_6(2z) = F (F^2 - 72 G) (EISNORM4_LEV2,         *)
(* EISNORM6_LEV2). From 1728 Delta = E_4^3 - E_6^2,                          *)
(*   Delta = G (F^2 - 64 G)^2                                                *)
(* (DELTA_LEV2), so G and F^2 - 64 G have no zeros in the upper half plane   *)
(* (LEV2G_NZ). With E_2(-1/z) = z^2 E_2(z) - 6 i z/pi and                    *)
(* E_4(-1/z) = z^4 E_4(z),                                                   *)
(*   F(-1/(2z)) = -2 z^2 F(z),   G(-1/(2z)) = z^4 (F(z)^2 - 64 G(z))/16      *)
(* (LEV2F_FRICKE, LEV2G_FRICKE).                                             *)
(*                                                                           *)
(* Cusp forms. For p prime, f in M_k(Gamma0(p)) is a cusp form iff the       *)
(* constant terms of f and of f|W_p vanish (CUSP_FORM_GAMMA0_PRIME). An      *)
(* element of SL2(Z) whose lower left entry is prime to p is                 *)
(* gamma (0 -1; 1 j) with gamma in Gamma0(p), and f|(0 -1; 1 j) at z is      *)
(* f|W_p at (z + j)/p (SLASH_FRICKE_TRANSLATE). Since                        *)
(* H(-1/(2z)) = 16 z^8 H(z), that is H|W_2 = H/16 (LEV2H_FRICKE), H is a     *)
(* cusp form (LEV2H_CUSP_FORM). The dimension of S_k(Gamma0(2)) is that of   *)
(* M_k(Gamma0(2)) minus the two cusps (FDIM_MODULAR_FORM_GAMMA0), and the    *)
(* products H F^((k-8-4j)/2) G^j are an independent family of that size      *)
(* (CUSP_LEVEL_TWO_FBASIS).                                                  *)
(*                                                                           *)
(* The newform. The old space of level 2 and weight 8 is 0, since            *)
(* S_8(SL2(Z)) = 0 (OLDSPACE_2_8_ZERO), and S_8(Gamma0(2)) is spanned by H   *)
(* (CUSP_FORM_LEVEL_TWO_8). So H is a Hecke eigenform and a normalized       *)
(* newform (NORMNEW_LEV2H). Hence its coefficients a(n) are multiplicative   *)
(* (LEV2H_MULTIPLICATIVE), a(2^e n) = (-8)^e a(n) (LEV2H_COEFF_POW2),        *)
(* a(p^(r+1)) = a(p) a(p^r) - p^7 a(p^(r-1)) for odd primes p                *)
(* (LEV2H_PRIME_POWER), and Lambda(H, 8 - s) = Lambda(H, s)                  *)
(* (LEV2H_FUNCTIONAL_EQUATION).                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 77 theorems of this file are kept.  *)

needs "FLT/mf_gamma0idx.ml";;
let mf_gamma02_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Products of q-expansions on Gamma0(N): Cauchy products, orders at         *)
(* infinity and leading coefficients.                                        *)
(* ------------------------------------------------------------------------- *)

let QEXP1_GAMMA0 = prove
 (`!k N f. modular_form k (congruence_subgroup_0 N) f ==> qexp1 f`,
  REWRITE_TAC[qexp1] THEN MESON_TAC[MODULAR_FORM_GAMMA0_QEXPANSION]);;

(* ------------------------------------------------------------------------- *)
(* The generators F = 2 E_2(2z) - E_2(z) and G = (E_4(z) - E_4(2z))/240.     *)
(* ------------------------------------------------------------------------- *)

let lev2f = new_definition
 `lev2f z = Cx(&2) * mf_e2(Cx(&2) * z) - mf_e2 z`;;

let lev2g = new_definition
 `lev2g z = (eisenstein_e 4 z - eisenstein_e 4 (Cx(&2) * z)) / Cx(&240)`;;

let LEV2F_E2LEVEL = prove
 (`lev2f = \z. --Cx(&1) * e2level 2 z`,
  REWRITE_TAC[FUN_EQ_THM; lev2f; e2level] THEN CONV_TAC COMPLEX_RING);;

let LEV2F_MODULAR_FORM = prove
 (`modular_form 2 (congruence_subgroup_0 2) lev2f`,
  REWRITE_TAC[LEV2F_E2LEVEL] THEN MATCH_MP_TAC MODULAR_FORM_CMUL THEN
  SIMP_TAC[ETA_AX; E2LEVEL_MODULAR_FORM; ARITH_EQ]);;

let EISNORM_GAMMA0_2 = prove
 (`!k. 4 <= k /\ EVEN k
       ==> modular_form k (congruence_subgroup_0 2) (eisenstein_e k) /\
           modular_form k (congruence_subgroup_0 2)
               (\z. eisenstein_e k (Cx(&2) * z))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `modular_form k (congruence_subgroup_0 1) (eisenstein_e k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GAMMA0_1; EISNORM_MODULAR_FORM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_GAMMA0_MONO THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[DIVIDES_1];
    MP_TAC(SPECL [`k:num`; `1`; `2`; `eisenstein_e k`]
      MODULAR_FORM_LEVEL_RAISE) THEN
    ASM_SIMP_TAC[ARITH_EQ; MULT_CLAUSES]]);;

let LEV2G_ALT = prove
 (`lev2g =
  \z. inv(Cx(&240)) * (eisenstein_e 4 z - eisenstein_e 4 (Cx(&2) * z))`,
  REWRITE_TAC[FUN_EQ_THM; lev2g; complex_div; COMPLEX_MUL_SYM]);;

let LEV2G_MODULAR_FORM = prove
 (`modular_form 4 (congruence_subgroup_0 2) lev2g`,
  REWRITE_TAC[LEV2G_ALT] THEN MATCH_MP_TAC MODULAR_FORM_CMUL THEN
  MATCH_MP_TAC MODULAR_FORM_SUB THEN
  SIMP_TAC[ETA_AX; EISNORM_GAMMA0_2; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion calculus for sums and products of functions with qexp1.   *)
(* ------------------------------------------------------------------------- *)

let QEXP1_ADD = prove
 (`!f g. qexp1 f /\ qexp1 g
         ==> qexp1 (\z. f z + g z) /\
             qcoefficient (&1) (\z. f z + g z) =
             \n. qcoefficient (&1) f n + qcoefficient (&1) g n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `g:complex->complex`; `Cx(&1)`;
                `Cx(&1)`] QCOEFF_QEXP1_LINEAR) THEN
  MP_TAC(SPECL [`f:complex->complex`; `g:complex->complex`; `Cx(&1)`;
                `Cx(&1)`] QEXP1_LINEAR) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN MESON_TAC[]);;

let QEXP1_SUB = prove
 (`!f g. qexp1 f /\ qexp1 g
         ==> qexp1 (\z. f z - g z) /\
             qcoefficient (&1) (\z. f z - g z) =
             \n. qcoefficient (&1) f n - qcoefficient (&1) g n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[QCOEFF_QEXP1_SUB] THEN
  MP_TAC(SPECL [`f:complex->complex`; `g:complex->complex`; `Cx(&1)`;
                `--Cx(&1)`] QEXP1_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let QEXP1_MUL = prove
 (`!f g. qexp1 f /\ qexp1 g
         ==> qexp1 (\z. f z * g z) /\
             qcoefficient (&1) (\z. f z * g z) =
             \n. vsum(0..n)
                 (\i. qcoefficient (&1) f i * qcoefficient (&1) g (n - i))`,
  REWRITE_TAC[qexp1] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `f:complex->complex`; `g:complex->complex`;
                `qcoefficient (&1) f`; `qcoefficient (&1) g`] QCOEFF_MUL) THEN
  MP_TAC(SPECL [`&1`; `f:complex->complex`; `g:complex->complex`;
                `qcoefficient (&1) f`; `qcoefficient (&1) g`] QEXPANSION_MUL)
                THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let QEXP1_LEV2 = prove
 (`qexp1 lev2f /\ qexp1 lev2g /\
   (!k. 4 <= k /\ EVEN k
        ==> qexp1 (eisenstein_e k) /\
            qexp1 (\z. eisenstein_e k (Cx(&2) * z)))`,
  MESON_TAC[QEXP1_GAMMA0; LEV2F_MODULAR_FORM; LEV2G_MODULAR_FORM;
            EISNORM_GAMMA0_2]);;

(* ------------------------------------------------------------------------- *)
(* Consequences for the coefficients and the L-function of H.                *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_gamma02_saved_interface;;
