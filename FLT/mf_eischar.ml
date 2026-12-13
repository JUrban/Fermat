(* ========================================================================= *)
(* Eisenstein series with characters. Let psi be a Dirichlet character mod   *)
(* u, xi a primitive character mod v, u, v >= 1, N = u v, k >= 3 and         *)
(* psi(-1) xi(-1) = (-1)^k, stated as psi(u - 1) xi(v - 1) = (-1)^k. The     *)
(* lattice sum                                                               *)
(*   G(z) = sum_{(m,n) in Z^2} psi(m) cnj xi(n) (v m z + n)^-k               *)
(* is eislat k v (\d. psi (num_of_int (d rem &u)))                           *)
(*               (\d. cnj (xi (num_of_int (d rem &v)))), and                 *)
(* eischar k u v psi xi is G divided by 2 C_k v^-k g(cnj xi), where          *)
(* C_k = (-2 pi i)^k/(k-1)! and g is the Gauss sum. It is a modular form of  *)
(* weight k for Gamma0(N) with character psi xi (EISCHAR_MODULAR_FORM). Its  *)
(* q-expansion is e0 + sum_{n>=1} sigma(n) q^n with                          *)
(* sigma(n) = sum_{d | n} psi(n/d) xi(d) d^(k-1) (dsigmachar;                *)
(* EISCHAR_QEXPANSION, EISCHAR_QCOEFF), so a(1) = 1 (EISCHARCOEFF_1), and    *)
(* e0 = 0 unless u = 1. It is an eigenform of heckew (psi xi) p k for every  *)
(* prime p, with eigenvalue psi(p) + xi(p) p^(k-1) (EISCHAR_HECKE); for p    *)
(* dividing N this is U_p. This is the series E_k of Diamond-Shurman 4.5 for *)
(* the pair (psi, xi), built as the lattice sum of Miyake 7.1 instead of     *)
(* through Gamma(N).                                                         *)
(*                                                                           *)
(* Bounds. For k >= 3 the finite sums of |p z + q|^-k are bounded uniformly  *)
(* on Im z >= 1 (EIS_UNIFORM_BOUND): shift z by the nearest integer and use  *)
(* EIS_TERM_BOUND. For A in SL2(Z), G|A is the same kind of sum over the     *)
(* image of (m,n) -> (v m a + n c, v m b + n d) (SLASH_EISLAT). This map is  *)
(* injective, so every G|A is bounded at infinity (EISLAT_SLASH_BOUNDED).    *)
(*                                                                           *)
(* The Gamma0(N) law. For A in Gamma0(N) the inverse of                      *)
(* (m,n) -> (m a + n c/v, v m b + n d) is a bijection of Z^2 that carries    *)
(* G|A to psi(d) xi(d) G, since u divides c/v and a d == 1 (mod v)           *)
(* (EISLAT_GAMMA0, ZCHAR_CNJ_INVERSE, ZCHAR_PRODUCT).                        *)
(*                                                                           *)
(* Rows. Splitting Z into residues mod v (USUM_INT_RESIDUES), the Lipschitz  *)
(* formula at m z + r/v and the Gauss sum of the primitive character give,   *)
(* for m >= 1,                                                               *)
(*   sum_n cnj xi(n) (v m z + n)^-k                                          *)
(*       = C_k v^-k g(cnj xi) sum_{l>=1} xi(l) l^(k-1) q^(m l)               *)
(* (EISLAT_ROW, EISLAT_ROW_GAUSS). The row at -m is cnj xi(-1) (-1)^k times  *)
(* this one (EISLAT_ROW_NEG). Regrouping by m l with characters              *)
(* (LAMBERT_SERIES_CHAR) gives the q-expansion of G (EISLAT_QEXPANSION).     *)
(*                                                                           *)
(* Hecke operators. For a prime p and n >= 1,                                *)
(*   sigma(p n) + [p | n] psi(p) xi(p) p^(k-1) sigma(n/p)                    *)
(*       = (psi(p) + xi(p) p^(k-1)) sigma(n)                                 *)
(* (DSIGMACHAR_HECKE), by splitting the divisors of p n according to whether *)
(* p divides them. The constant term is 0 unless psi(0) <> 0, which forces   *)
(* u = 1 and psi = 1 (DIRICHLET_CHARACTER_0_NONZERO).                        *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 38 theorems of this file are kept.  *)

needs "FLT/mf_heckesmall.ml";;
let mf_eischar_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* A uniform bound for lattice sums on Im z >= 1.                            *)
(* ------------------------------------------------------------------------- *)

let INT_ROUND_REAL = prove
 (`!x. ?s:int. abs(x - real_of_int s) <= &1 / &2`,
  GEN_TAC THEN MP_TAC(SPEC `x + &1 / &2` FLOOR) THEN
  REWRITE_TAC[int_rep] THEN STRIP_TAC THEN
  EXISTS_TAC `int_of_real(floor(x + &1 / &2))` THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let USUMMABLE_NORM_LE = prove
 (`!s f:A->real^N g:A->real^N c.
        family_summable s g /\ (!x. x IN s ==> norm(f x) <= c * norm(g x))
        ==> family_summable s f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`) ASSUME_TAC) THEN
  EXISTS_TAC `abs c * B` THEN X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum u (\x. abs c * norm((g:A->real^N) x))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `c * norm((g:A->real^N) x)` THEN CONJ_TAC THENL
     [ASM SET_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      REAL_ARITH_TAC];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_ABS_POS]]);;

let EIS_UNIFORM_BOUND = prove
 (`!k. 3 <= k
       ==> ?B. !z t. &1 <= Im z /\ FINITE t
                     ==> sum t (\x. norm(inv((Cx(real_of_int(FST x)) * z +
                                             Cx(real_of_int(SND x))) pow k)))
                         <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:int#int. Cx(inv(max (abs(real_of_int(FST x)))
                            (abs(real_of_int(SND x))) pow k))`;
    `&1`; `k:num`] USUMMABLE_SHELL_BOUND) THEN
  SUBGOAL_THEN
   `!x:int#int. &0 <= inv(max (abs(real_of_int(FST x)))
                              (abs(real_of_int(SND x))) pow k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_MUL_LID; REAL_LE_REFL;
               REAL_ARITH `!x. &0 <= x ==> abs x = x`] THEN
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; SUBSET_UNIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `B0:real`) THEN
  EXISTS_TAC `(&7 / &2) pow k * B0` THEN
  MAP_EVERY X_GEN_TAC [`z:complex`; `t:int#int->bool`] THEN STRIP_TAC THEN
  MP_TAC(SPEC `Re z` INT_ROUND_REAL) THEN
  DISCH_THEN(X_CHOOSE_TAC `s:int`) THEN
  ABBREV_TAC `w = z - Cx(real_of_int s)` THEN
  SUBGOAL_THEN `&1 <= Im w /\ abs(Re w) <= &1 / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_REWRITE_TAC[IM_SUB; RE_SUB; IM_CX; RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= eisK w /\ eisK w <= &7 / &2` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `w:complex` EISK_GE_2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[eisK] THEN
    SUBGOAL_THEN `Re w pow 2 <= &1 / &4 /\ &1 <= Im w pow 2`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &2) pow 2` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
          CONV_TAC REAL_RAT_REDUCE_CONV];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 pow 2` THEN
        CONJ_TAC THENL
         [CONV_TAC REAL_RAT_REDUCE_CONV;
          MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&1 + &2 * Re w pow 2) / Im w pow 2 <= &3 / &2` MP_TAC THENL
     [SUBGOAL_THEN `&0 < Im w pow 2` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum t (\x. norm(inv((Cx(real_of_int(FST x)) * z +
                         Cx(real_of_int(SND x))) pow k))) =
    sum (IMAGE (\x:int#int. FST x,SND x + FST x * s) t)
        (\x. norm(inv((Cx(real_of_int(FST x)) * w +
                       Cx(real_of_int(SND x))) pow k)))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`p1:int`; `q1:int`; `p2:int`; `q2:int`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `q1 + p1 * s:int = q2 + p2 * s` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN DISCH_TAC THEN
    EXPAND_TAC "w" THEN
    REWRITE_TAC[int_add_th; int_mul_th; CX_ADD; CX_MUL] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum (IMAGE (\x:int#int. FST x,SND x + FST x * s) t)
        (\x. (&7 / &2) pow k *
             norm(Cx(inv(max (abs(real_of_int(FST x)))
                             (abs(real_of_int(SND x))) pow k))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_INV; REAL_ABS_POW; REAL_ARITH
      `abs(max (abs(a:real)) (abs b)) = max (abs a) (abs b)`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `eisK w pow k * inv(max (abs(real_of_int p)) (abs(real_of_int q)) pow k)`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC EIS_TERM_BOUND THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE2] THEN
      MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
      REAL_ARITH_TAC];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE]]]);;

(* ------------------------------------------------------------------------- *)
(* The lattice sum with coefficients and its slashes.                        *)
(* ------------------------------------------------------------------------- *)

let NORM_MUL_LE_1_1 = prove
 (`!a b x:complex.
        norm a <= &1 /\ norm b <= &1 ==> norm(a * b * x) <= norm x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1 * norm(x:complex)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_REFL]);;

let eislat = new_definition
 `eislat k v (a:int->complex) (b:int->complex) z =
    family_sum (:int#int)
         (\x. a(FST x) * b(SND x) *
              inv((Cx(&v * real_of_int(FST x)) * z +
                   Cx(real_of_int(SND x))) pow k))`;;

let EISLAT_USUMMABLE = prove
 (`!k v a b z.
        3 <= k /\ ~(v = 0) /\ (!m. norm(a m) <= &1) /\
        (!n. norm(b n) <= &1) /\ z IN upper_halfplane
        ==> family_summable (:int#int)
              (\x. a(FST x) * b(SND x) *
                   inv((Cx(&v * real_of_int(FST x)) * z +
                        Cx(real_of_int(SND x))) pow k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC USUMMABLE_NORM_LE THEN
  EXISTS_TAC
   `(\x. inv((Cx(real_of_int(FST x)) * z + Cx(real_of_int(SND x))) pow k)) o
    (\x:int#int. (&v * FST x:int),SND x)` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_MUL_LID] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\x:int#int. (&v * FST x:int),SND x`; `(:int#int)`;
      `\x:int#int. inv((Cx(real_of_int(FST x)) * z +
                        Cx(real_of_int(SND x))) pow k)`]
     FAMILY_SUMMABLE_REINDEX) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; IN_UNIV; INT_EQ_MUL_LCANCEL;
                  INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `(:int#int)` THEN
    ASM_SIMP_TAC[EISENSTEIN_USUMMABLE; SUBSET_UNIV];
    REWRITE_TAC[IN_UNIV; o_THM; FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th] THEN
    MATCH_MP_TAC NORM_MUL_LE_1_1 THEN ASM_REWRITE_TAC[]]);;

let SLASH_EISLAT_TERM = prove
 (`!k J Y W A B:complex.
        ~(J = Cx(&0)) /\ J * Y = W
        ==> inv(J pow k) * (A * B * inv(Y pow k)) = A * B * inv(W pow k)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_INV_MUL] THEN CONV_TAC COMPLEX_RING);;

let SLASH_EISLAT = prove
 (`!k v a b p q r s z.
        3 <= k /\ ~(v = 0) /\ (!m. norm(a m) <= &1) /\
        (!n. norm(b n) <= &1) /\
            ring_mat2 p q r s IN group_carrier modular_group /\
                z IN upper_halfplane
        ==> modular_slash (&k) (ring_mat2 p q r s) (eislat k v a b) z =
            family_sum (:int#int)
              (\x. a(FST x) * b(SND x) *
                   inv((Cx(real_of_int(&v * FST x * p + SND x * r)) * z +
                        Cx(real_of_int(&v * FST x * q + SND x * s))) pow k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `fractional_linear (ring_mat2 p q r s) z IN upper_halfplane /\
    ~(automorphy_factor (ring_mat2 p q r s) z = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[IN_SL2Z_DET] THEN
      INT_ARITH_TAC;
      MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO_MODULAR THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH_NUM; eislat] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MP_TAC(SPECL [`k:num`; `v:num`; `a:int->complex`; `b:int->complex`;
                `fractional_linear (ring_mat2 p q r s) z`] EISLAT_USUMMABLE)
                THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP USUMS_USUM) THEN
  DISCH_THEN(MP_TAC o SPEC `inv(automorphy_factor (ring_mat2 p q r s) z pow k)`
             o
             MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[IN_UNIV; FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN
  MATCH_MP_TAC SLASH_EISLAT_TERM THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(automorphy_factor (ring_mat2 p q r s) z = Cx(&0))` THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2; int_add_th;
              int_mul_th; int_of_num_th;
              CX_ADD; CX_MUL] THEN
  CONV_TAC COMPLEX_FIELD);;

let EISLAT_SLASH_BOUNDED = prove
 (`!k v a b A.
        3 <= k /\ ~(v = 0) /\ (!m. norm(a m) <= &1) /\
        (!n. norm(b n) <= &1) /\ A IN group_carrier modular_group
        ==> bounded_at_infinity (modular_slash (&k) A (eislat k v a b))`,
  REWRITE_TAC[FORALL_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`k:num`; `v:num`; `a:int->complex`; `b:int->complex`;
    `p:int`; `q:int`; `r:int`; `s:int`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `B:real` o MATCH_MP EIS_UNIFORM_BOUND) THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `&1`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SLASH_EISLAT] THEN
  SUBGOAL_THEN
   `!x y:int#int.
        (&v * FST x * p + SND x * r,&v * FST x * q + SND x * s) =
        (&v * FST y * p + SND y * r,&v * FST y * q + SND y * s)
        ==> x = y`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`m1:int`; `n1:int`; `m2:int`; `n2:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&v * m1:int = &v * m2 /\ n1:int = n2` MP_TAC THENL
     [UNDISCH_TAC `ring_mat2 p q r s IN group_carrier modular_group` THEN
      REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN
      DISCH_TAC THEN CONJ_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`p * s - q * r:int = &1`;
        `&v * m1 * p + n1 * r = &v * m2 * p + n2 * r:int`;
        `&v * m1 * q + n1 * s = &v * m2 * q + n2 * s:int`] THEN
      CONV_TAC INT_RING;
      ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> sum t (\x. norm(a(FST x) * b(SND x) *
                       inv((Cx(real_of_int(&v * FST x * p + SND x * r)) * z +
                            Cx(real_of_int(&v * FST x * q + SND x * s)))
                           pow k))) <= B`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:int#int->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum (IMAGE (\x:int#int. &v * FST x * p + SND x * r,
                              &v * FST x * q + SND x * s) t)
          (\y. norm(inv((Cx(real_of_int(FST y)) * z +
                         Cx(real_of_int(SND y))) pow k)))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[o_THM; FST; SND] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NORM_MUL_LE_1_1 THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  MATCH_MP_TAC USUM_NORM_LE THEN ASM_SIMP_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  EXISTS_TAC `B:real` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Gamma0(u v) law of the lattice sum with characters.                   *)
(* ------------------------------------------------------------------------- *)

let ZCHAR_CNJ_INVERSE = prove
 (`!v xi a d.
        ~(v = 0) /\ dirichlet_character v xi /\ (a * d == &1) (mod &v)
        ==> cnj(xi (num_of_int (a rem &v))) = xi (num_of_int (d rem &v))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `xi (num_of_int (a rem &v)) * xi (num_of_int (d rem &v)) =
      Cx(&1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(xi:num->complex) 1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`v:num`; `xi:num->complex`; `num_of_int(a rem &v)`]
    DIRICHLET_CHARACTER_MUL_CNJ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `xi (num_of_int (a rem &v)) * xi (num_of_int (d rem &v)) =
        Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; CX_INJ] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`xi (num_of_int (a rem &v)) * xi (num_of_int (d rem &v)) = Cx(&1)`;
    `cnj(xi (num_of_int (a rem &v))) * xi (num_of_int (a rem &v)) = Cx(&1)`]
    THEN
  CONV_TAC COMPLEX_RING);;

let ZCHAR_PRODUCT = prove
 (`!u v chr xi x.
        ~(u = 0) /\ ~(v = 0) /\
        dirichlet_character u chr /\ dirichlet_character v xi
        ==> chr (num_of_int (x rem &(u * v))) *
            xi (num_of_int (x rem &(u * v))) =
            chr (num_of_int (x rem &u)) * xi (num_of_int (x rem &v))`,
  REPEAT STRIP_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `(x == &(num_of_int(x rem &(u * v)))) (mod &u) /\
    (x == &(num_of_int(x rem &(u * v)))) (mod &v)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&(num_of_int(x rem &(u * v))) = x rem &(u * v)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0];
      MP_TAC(SPECL [`x:int`; `&(u * v):int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0; GSYM INT_OF_NUM_MUL] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN CONV_TAC INTEGER_RULE];
    MP_TAC(SPECL [`u:num`; `chr:num->complex`; `x:int`;
                  `num_of_int(x rem &(u * v))`]
                  DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
    MP_TAC(SPECL [`v:num`; `xi:num->complex`; `x:int`;
                  `num_of_int(x rem &(u * v))`]
                  DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC]);;

let USUM_BIJECTION_EQ = prove
 (`!h:A->A f:A->real^N g.
        (!y. ?x. h x = y) /\ (!x y. h x = h y ==> x = y) /\
        (!x. f(h x) = g x)
        ==> family_sum (:A) f = family_sum (:A) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->A`; `(:A)`; `f:A->real^N`] FAMILY_SUM_REINDEX) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  SUBGOAL_THEN `IMAGE (h:A->A) (:A) = (:A)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Rows of the lattice sum: residues mod v, Lipschitz and Gauss sums.        *)
(* ------------------------------------------------------------------------- *)

let EISLAT_ROW_USUMMABLE = prove
 (`!k b c z.
        3 <= k /\ z IN upper_halfplane /\ (!n. norm(b n) <= &1)
        ==> family_summable (:int)
              (\n. b n * inv((Cx(real_of_int c) * z +
                              Cx(real_of_int n)) pow k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC USUMMABLE_NORM_LE THEN
  EXISTS_TAC `\n. inv((Cx(real_of_int c) * z + Cx(real_of_int n)) pow k)` THEN
  EXISTS_TAC `&1` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(:int)`; `(:int)`;
      `\x:int#int. inv((Cx(real_of_int(FST x)) * z + Cx(real_of_int(SND x)))
                       pow k)`; `c:int`] FAMILY_SUMMABLE_ROW) THEN
    ASM_SIMP_TAC[CROSS_UNIV; IN_UNIV; EISENSTEIN_USUMMABLE];
    REWRITE_TAC[IN_UNIV; COMPLEX_NORM_MUL] THEN GEN_TAC THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]]);;

let USUMMABLE_COMPLEX_LMUL = prove
 (`!s f:A->complex c. family_summable s f ==> family_summable s (\x. c * f x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC USUMMABLE_NORM_LE THEN
  MAP_EVERY EXISTS_TAC [`f:A->complex`; `norm(c:complex)`] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Lambert regrouping with characters, and the q-expansion of the lattice    *)
(* sum.                                                                      *)
(* ------------------------------------------------------------------------- *)

let dsigmachar = new_definition
 `dsigmachar (chr:num->complex) (xi:num->complex) j n =
    vsum {d | d divides n} (\d. chr(n DIV d) * xi d * Cx(&d) pow j)`;;

let LAMBERT_FIBRE_CHAR = prove
 (`!chr xi j q N.
        ~(N = 0)
        ==> family_sum
            {x:num#num | x IN from 1 CROSS from 1 /\ FST x * SND x = N}
                 (\x. chr(FST x) * xi(SND x) * Cx(&(SND x)) pow j *
                      q pow (FST x * SND x)) =
            dsigmachar chr xi j N * q pow N`,
  REPEAT STRIP_TAC THEN SIMP_TAC[FAMILY_SUM_FINITE; FINITE_LAMBERT_FIBRE] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {x:num#num | x IN from 1 CROSS from 1 /\ FST x * SND x = N}
         (\x. (chr(N DIV SND x) * xi(SND x) * Cx(&(SND x)) pow j) *
              q pow N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `N DIV b = a` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
    SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_LAMBERT_FIBRE] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[dsigmachar] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP LAMBERT_FIBRE_IMAGE th)]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_LAMBERT_FIBRE] THEN MESON_TAC[LAMBERT_FIBRE_INJ];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]]);;

let LAMBERT_SERIES_CHAR = prove
 (`!chr xi j q.
        (!n. norm(chr n) <= &1) /\ (!n. norm(xi n) <= &1) /\ norm q < &1
        ==> ?L. ((\N. dsigmachar chr xi j N * q pow N) sums L) (from 1) /\
                ((\n. chr n *
                      infsum (from 1)
                        (\m. xi m * Cx(&m) pow j * (q pow n) pow m))
                 sums L) (from 1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `ww = \x:num#num. chr(FST x) * xi(SND x) * Cx(&(SND x)) pow j *
                    q pow (FST x * SND x)` THEN
  SUBGOAL_THEN `family_summable (from 1 CROSS from 1) (ww:num#num->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ww" THEN MATCH_MP_TAC USUMMABLE_NORM_LE THEN
    EXISTS_TAC `\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x)` THEN
    EXISTS_TAC `&1` THEN ASM_SIMP_TAC[LAMBERT_USUMMABLE; REAL_MUL_LID] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NORM_MUL_LE_1_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `family_sum (from 1 CROSS from 1) (ww:num#num->complex)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\x:num#num. FST x * SND x`; `from 1 CROSS from 1`; `from 1`;
      `ww:num#num->complex`] FAMILY_SUMS_PARTITION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `b:num` THEN
      ASM_SIMP_TAC[NUM_LE_MULT_L];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `N:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    EXPAND_TAC "ww" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC LAMBERT_FIBRE_CHAR THEN ASM_ARITH_TAC;
    MP_TAC(ISPECL [`from 1`; `from 1`; `ww:num#num->complex`] FAMILY_SUMS_FST)
    THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    EXPAND_TAC "ww" THEN REWRITE_TAC[FST; SND; COMPLEX_POW_POW] THEN
    SUBGOAL_THEN
     `family_summable (from 1) (\m. xi m * Cx(&m) pow j * q pow (n * m))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC USUMMABLE_NORM_LE THEN
      EXISTS_TAC `\m. Cx(&m) pow j * q pow (n * m)` THEN
      EXISTS_TAC `&1` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`from 1`; `from 1`;
         `\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x)`; `n:num`]
         FAMILY_SUMMABLE_ROW) THEN
        ASM_SIMP_TAC[LAMBERT_USUMMABLE; IN_FROM];
        REWRITE_TAC[COMPLEX_NORM_MUL] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE]];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `(chr:num->complex) n *
      family_sum (from 1) (\m. xi m * Cx(&m) pow j * q pow (n * m))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
      MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
      MATCH_MP_TAC USUMS_USUM THEN ASM_REWRITE_TAC[];
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
      MATCH_MP_TAC USUM_SERIES THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Hecke eigenvalues.                                                        *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_eischar_saved_interface;;
