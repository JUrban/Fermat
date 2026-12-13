(* ========================================================================= *)
(* Integer polynomial functions at roots of unity. An                        *)
(* elementary substitute for the Galois theory of Q(zeta_d): if f is an      *)
(* integer polynomial function (intpolyfun f: f w = sum_(k in s) c_k w^k, s  *)
(* finite, the c_k integers) with f(zeta^(v t)) = f(zeta^t) for all t and    *)
(* all v prime to d, zeta = e^(2 pi i / d), then f(zeta) is an integer       *)
(* (INTPOLYFUN_ROOT_UNITY_INVARIANT_INTEGER).                                *)
(*                                                                           *)
(*   intpolyfun, INTPOLYFUN_EQ, INTPOLYFUN_MONOMIAL, INTPOLYFUN_CONST,       *)
(*   INTPOLYFUN_POW, INTPOLYFUN_ADD, INTPOLYFUN_NEG, INTPOLYFUN_SUB,         *)
(*   INTPOLYFUN_VSUM, INTPOLYFUN_MUL_MONOMIAL, INTPOLYFUN_MUL and            *)
(*   INTPOLYFUN_CPRODUCT.                                                    *)
(*                                                                           *)
(*   ROOT_UNITY_ZETA_POW, ROOT_UNITY_ZETA_POW_EQ, ROOT_UNITY_ZETA_POW_D,     *)
(*   COMPLEX_POW_ROOT_UNITY_MOD, VSUM_POW_ROOT_UNITY_RESIDUES,               *)
(*   ROOT_UNITY_SUM_ZETA, ROOT_UNITY_DFT and COPRIME_MULT_MOD_PERMUTES.      *)
(*                                                                           *)
(*   DIVIDES_NONZERO_COFACTOR, FINITE_COPRIME_RESIDUES, COPRIME_UNIT_LIFT,   *)
(*   ROOT_UNITY_ZETA_POW_DIVISOR, VSUM_GCD_GROUP, VSUM_CX_INTEGER_EXISTS,    *)
(*   ROOT_UNITY_PRIMITIVE_SUM_INTEGER and                                    *)
(*   INTPOLYFUN_ROOT_UNITY_INVARIANT_INTEGER.                                *)
(*                                                                           *)
(* Proofs. With cbar_e the sum of the c_k over k == e (mod d),               *)
(* f(zeta^t) = sum_(e<d) cbar_e zeta^(t e), and discrete Fourier inversion   *)
(* (ROOT_UNITY_SUM) gives d cbar_e = sum_(t<d) f(zeta^t) zeta^(t e (d - 1)); *)
(* reindexing by t -> v t gives cbar_((v e) mod d) = cbar_e. Every residue e *)
(* is g e' with g = gcd(e, d) and e' prime to d/g, and g e' == v g (mod d)   *)
(* for some v prime to d (CONG_AVOID_PRIMES), so f(zeta) is the sum over the *)
(* divisors g of d of cbar_g times the sum of the primitive (d/g)-th roots   *)
(* of unity, an integer by induction from sum_(e<m) zeta_m^e = [m = 1].      *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 27 theorems of this file are kept.  *)

needs "FLT/mf_dedpsi.ml";;
let mf_rootunityint_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Integer polynomial functions: intpolyfun f says that f w = sum_(k in s)   *)
(* c_k w^k for a finite set s of exponents and integer coefficients c_k.     *)
(* Monomials, constants and powers.                                          *)
(* ------------------------------------------------------------------------- *)

let intpolyfun = new_definition
 `intpolyfun (f:complex->complex) <=>
    ?c s. FINITE s /\ (!k. integer(c k)) /\
          !w. f w = vsum s (\k. Cx(c k) * w pow k)`;;

let INTPOLYFUN_EQ = prove
 (`!f g. intpolyfun f /\ (!w. f w = g w) ==> intpolyfun g`,
  REWRITE_TAC[intpolyfun] THEN MESON_TAC[]);;

let INTPOLYFUN_MONOMIAL = prove
 (`!c k. integer c ==> intpolyfun (\w. Cx c * w pow k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[intpolyfun] THEN
  MAP_EVERY EXISTS_TAC
   [`\i:num. if i = k then (c:real) else &0`; `{k:num}`] THEN
  ASM_REWRITE_TAC[FINITE_SING; VSUM_SING] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGER_CLOSED]);;

let INTPOLYFUN_CONST = prove
 (`!c. integer c ==> intpolyfun (\w. Cx c)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTPOLYFUN_EQ THEN
  EXISTS_TAC `\w. Cx c * w pow 0` THEN
  ASM_SIMP_TAC[INTPOLYFUN_MONOMIAL; complex_pow; COMPLEX_MUL_RID]);;

let INTPOLYFUN_POW = prove
 (`!k. intpolyfun (\w. w pow k)`,
  GEN_TAC THEN MATCH_MP_TAC INTPOLYFUN_EQ THEN
  EXISTS_TAC `\w. Cx(&1) * w pow k` THEN
  SIMP_TAC[INTPOLYFUN_MONOMIAL; INTEGER_CLOSED; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Closure under sums (over the union of the exponent sets), negation,       *)
(* differences and finite sums; products (a monomial times g first, then a   *)
(* finite sum of those) and finite products.                                 *)
(* ------------------------------------------------------------------------- *)

let INTPOLYFUN_ADD = prove
 (`!f g. intpolyfun f /\ intpolyfun g ==> intpolyfun (\w. f w + g w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[intpolyfun] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c:num->real` (X_CHOOSE_THEN `s:num->bool`
      STRIP_ASSUME_TAC))
    (X_CHOOSE_THEN `d:num->real` (X_CHOOSE_THEN `t:num->bool`
      STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`\k. (if k IN s then (c:num->real) k else &0) +
         (if k IN t then (d:num->real) k else &0)`;
    `(s:num->bool) UNION t`] THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC INTEGER_ADD THEN
    CONJ_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[CX_ADD; COMPLEX_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[VSUM_ADD; FINITE_UNION] THEN BINOP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `vsum s (\k. Cx(if k IN s then (c:num->real) k else &0) * w pow k)`;
    TRANS_TAC EQ_TRANS
     `vsum t (\k. Cx(if k IN t then (d:num->real) k else &0) * w pow k)`] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[];
     CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
     REWRITE_TAC[SUBSET_UNION] THEN
     SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]]));;

let INTPOLYFUN_NEG = prove
 (`!f. intpolyfun f ==> intpolyfun (\w. --(f w))`,
  GEN_TAC THEN REWRITE_TAC[intpolyfun] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` (X_CHOOSE_THEN `s:num->bool`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`\k. --((c:num->real) k)`; `s:num->bool`] THEN
  ASM_SIMP_TAC[INTEGER_NEG] THEN
  ASM_SIMP_TAC[CX_NEG; COMPLEX_MUL_LNEG; VSUM_NEG]);;

let INTPOLYFUN_SUB = prove
 (`!f g. intpolyfun f /\ intpolyfun g ==> intpolyfun (\w. f w - g w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `\w. --((g:complex->complex) w)`]
    INTPOLYFUN_ADD) THEN
  ASM_SIMP_TAC[INTPOLYFUN_NEG; ETA_AX]);;

let INTPOLYFUN_VSUM = prove
 (`!(f:A->complex->complex) k.
        FINITE k /\ (!i. i IN k ==> intpolyfun (f i))
        ==> intpolyfun (\w. vsum k (\i. f i w))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_VEC_0] THEN
    MATCH_MP_TAC INTPOLYFUN_CONST THEN REWRITE_TAC[INTEGER_CLOSED];
    MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(f:A->complex->complex) x`;
                   `\w. vsum s (\i. (f:A->complex->complex) i w)`]
      INTPOLYFUN_ADD) THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let INTPOLYFUN_MUL_MONOMIAL = prove
 (`!c i g. integer c /\ intpolyfun g
           ==> intpolyfun (\w. Cx c * w pow i * g w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[intpolyfun] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `d:num->real` (X_CHOOSE_THEN `t:num->bool`
      STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`\k. c * (d:num->real)(k - i)`; `IMAGE (\j. i + j) (t:num->bool)`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; INTEGER_MUL] THEN GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[o_THM; ADD_SUB2; CX_MUL; COMPLEX_POW_ADD] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC]);;

let INTPOLYFUN_MUL = prove
 (`!f g. intpolyfun f /\ intpolyfun g ==> intpolyfun (\w. f w * g w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[intpolyfun])
    ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` (X_CHOOSE_THEN `s:num->bool`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC INTPOLYFUN_EQ THEN
  EXISTS_TAC `\w. vsum s (\i. Cx((c:num->real) i) * w pow i *
                              (g:complex->complex) w)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\i w. Cx((c:num->real) i) * w pow i * (g:complex->complex) w`;
      `s:num->bool`] INTPOLYFUN_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INTPOLYFUN_MUL_MONOMIAL];
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Powers of zeta = e^(2 pi i / d): zeta^m = e^(2 pi i m / d),               *)
(* zeta^a = zeta^b iff a == b (mod d), zeta^d = 1; for z^d = 1 a polynomial  *)
(* in z collects into the residue classes of the exponents mod d.            *)
(* ------------------------------------------------------------------------- *)

let ROOT_UNITY_ZETA_POW = prove
 (`!d m. cexp(Cx(&2) * Cx pi * ii / Cx(&d)) pow m =
         cexp(Cx(&2) * Cx pi * ii * Cx(&m) / Cx(&d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let ROOT_UNITY_ZETA_POW_EQ = prove
 (`!d a b. ~(d = 0)
           ==> (cexp(Cx(&2) * Cx pi * ii / Cx(&d)) pow a =
                cexp(Cx(&2) * Cx pi * ii / Cx(&d)) pow b <=>
                (a == b) (mod d))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ROOT_UNITY_ZETA_POW; GSYM CX_DIV] THEN
  ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ]);;

let ROOT_UNITY_ZETA_POW_D = prove
 (`!d. ~(d = 0) ==> cexp(Cx(&2) * Cx pi * ii / Cx(&d)) pow d = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ROOT_UNITY_ZETA_POW] THEN
  ASM_SIMP_TAC[CEXP_2PI_RATIONAL_EQ_1; DIVIDES_REFL]);;

let COMPLEX_POW_ROOT_UNITY_MOD = prove
 (`!z d k. ~(d = 0) /\ z pow d = Cx(&1) ==> z pow (k MOD d) = z pow k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:num` o MATCH_MP DIVISION) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [CONJUNCT1 th]) THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW; COMPLEX_POW_ONE; COMPLEX_MUL_LID]);;

let VSUM_POW_ROOT_UNITY_RESIDUES = prove
 (`!d (c:num->real) s z.
        ~(d = 0) /\ FINITE s /\ z pow d = Cx(&1)
        ==> vsum s (\k. Cx(c k) * z pow k) =
            vsum {e | e < d}
             (\e. Cx(sum {k | k IN s /\ k MOD d = e} c) * z pow e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\k. k MOD d`; `\k. Cx((c:num->real) k) * (z:complex) pow k`;
                 `s:num->bool`; `{e:num | e < d}`] VSUM_GROUP) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; MOD_LT_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_CX; GSYM VSUM_COMPLEX_RMUL; FINITE_RESTRICT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[COMPLEX_POW_ROOT_UNITY_MOD]);;

(* ------------------------------------------------------------------------- *)
(* Discrete Fourier inversion: sum_(t<d) (sum_(k<d)                          *)
(* a_k zeta^(t k)) zeta^(t e (d - 1)) = d a_e (ROOT_UNITY_SUM);              *)
(* multiplication by v prime to d permutes the residues mod d.               *)
(* ------------------------------------------------------------------------- *)

let ROOT_UNITY_SUM_ZETA = prove
 (`!d m. ~(d = 0)
         ==> vsum {t | t < d}
               (\t. cexp(Cx(&2) * Cx pi * ii / Cx(&d)) pow (t * m)) =
             if d divides m then Cx(&d) else Cx(&0)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN REWRITE_TAC[ROOT_UNITY_ZETA_POW] THEN
  ASM_SIMP_TAC[ROOT_UNITY_SUM]);;

let ROOT_UNITY_DFT = prove
 (`!d (a:num->complex) e.
        ~(d = 0) /\ e < d
        ==> vsum {t | t < d}
             (\t. vsum {k | k < d}
                   (\k. a k * cexp(Cx(&2) * Cx pi * ii / Cx(&d)) pow (t * k)) *
                  cexp(Cx(&2) * Cx pi * ii / Cx(&d)) pow (t * e * (d - 1))) =
            Cx(&d) * a e`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; GSYM COMPLEX_POW_ADD;
              GSYM LEFT_ADD_DISTRIB] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  ASM_SIMP_TAC[ROOT_UNITY_SUM_ZETA] THEN
  SUBGOAL_THEN `e * (d - 1) + e = e * d` ASSUME_TAC THENL
   [MP_TAC(ARITH_RULE `~(d = 0) ==> d = SUC(d - 1)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {k:num | k < d}
     (\k. if k = e then Cx(&d) * (a:num->complex) e else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (NUMBER_RULE
     `e * x + e = e * d
      ==> (d divides (k:num) + e * x <=> (k == e) (mod d))`) th]) THEN
    SUBGOAL_THEN `((k:num) == e) (mod d) <=> k = e` SUBST1_TAC THENL
     [EQ_TAC THENL [ASM_MESON_TAC[CONG_IMP_EQ]; SIMP_TAC[CONG_REFL]];
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0; COMPLEX_MUL_SYM]];
    ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM]]);;

let COPRIME_MULT_MOD_PERMUTES = prove
 (`!d v. ~(d = 0) /\ coprime(v,d)
         ==> IMAGE (\t. (v * t) MOD d) {t | t < d} = {t | t < d} /\
             (!x y. x < d /\ y < d /\ (v * x) MOD d = (v * y) MOD d
                    ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `coprime(v,d) /\ (v * x == v * y) (mod d) ==> (x == y:num) (mod d)`) THEN
    ASM_REWRITE_TAC[CONG];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`{t:num | t < d}`; `\t. (v * t) MOD d`]
      SURJECTIVE_IFF_INJECTIVE) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN DISCH_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[MOD_LT_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Grouping the residues e < d by g = gcd(e,d), e = g e' with e' prime to    *)
(* d/g; each such g e' is v g mod d for some v prime to d                    *)
(* (CONG_AVOID_PRIMES). The sums of the primitive m-th roots of unity are    *)
(* integers, by induction from sum_(e<m) zeta^e = [m = 1].                   *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_NONZERO_COFACTOR = prove
 (`!d g. ~(d = 0) /\ g divides d
         ==> ~(g = 0) /\ ~(d DIV g = 0) /\ g * d DIV g = d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)) THEN
  REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DIV_MULT]);;

let FINITE_COPRIME_RESIDUES = prove
 (`!m. FINITE {e:num | e < m /\ coprime(e,m)}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{e:num | e < m}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);;

let COPRIME_UNIT_LIFT = prove
 (`!d g e. ~(d = 0) /\ g divides d /\ coprime(e,d DIV g)
           ==> ?v. coprime(v,d) /\ (v * g == g * e) (mod d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `g:num`] DIVIDES_NONZERO_COFACTOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `m = d DIV g` THEN
  MP_TAC(ISPEC `{p | prime p /\ p divides d /\ ~(p divides m)}`
    CONG_AVOID_PRIMES) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p divides d}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num`; `e:num`]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:num` THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COPRIME_PRIME_EQ] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(p:num) divides m` THENL
     [SUBGOAL_THEN `(p:num) divides e` ASSUME_TAC THENL
       [ASM_MESON_TAC[NUMBER_RULE
         `(v == e) (mod m) /\ p divides m /\ p divides v
          ==> (p:num) divides e`];
        ASM_MESON_TAC[PRIME_1; NUMBER_RULE
         `coprime(e,m) /\ p divides e /\ p divides m ==> (p:num) = 1`]];
      ASM_MESON_TAC[]];
    SUBST1_TAC(SYM(ASSUME `g * m = d:num`)) THEN
    UNDISCH_TAC `(v == e:num) (mod m)` THEN CONV_TAC NUMBER_RULE]);;

let ROOT_UNITY_ZETA_POW_DIVISOR = prove
 (`!d g e. ~(d = 0) /\ g divides d
           ==> cexp(Cx(&2) * Cx pi * ii / Cx(&d)) pow (g * e) =
               cexp(Cx(&2) * Cx pi * ii / Cx(&(d DIV g))) pow e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `g:num`] DIVIDES_NONZERO_COFACTOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `m = d DIV g` THEN
  SUBST1_TAC(SYM(ASSUME `g * m = d:num`)) THEN
  REWRITE_TAC[ROOT_UNITY_ZETA_POW] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
  UNDISCH_TAC `~(g = 0)` THEN UNDISCH_TAC `~(m = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD);;

let VSUM_GCD_GROUP = prove
 (`!d (f:num->complex).
        ~(d = 0)
        ==> vsum {e | e < d} f =
            vsum {g | g divides d}
             (\g. vsum {e | e < d DIV g /\ coprime(e,d DIV g)}
                       (\e. f(g * e)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\e:num. gcd(e,d)`; `f:num->complex`; `{e:num | e < d}`;
                 `{g:num | g divides d}`] VSUM_GROUP) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REWRITE_TAC[GCD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:num`; `g:num`] DIVIDES_NONZERO_COFACTOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `m = d DIV g` THEN
  SUBGOAL_THEN
   `{x:num | x < d /\ gcd(x,d) = g} =
    IMAGE (\e. g * e) {e:num | e < m /\ coprime(e,m)}`
  SUBST1_TAC THENL
   [SUBST1_TAC(SYM(ASSUME `g * m = d:num`)) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(g:num) divides x` MP_TAC THENL
       [ASM_MESON_TAC[GCD]; REWRITE_TAC[divides]] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:num` THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `g * e < g * m:num` THEN
      UNDISCH_TAC `gcd(g * e,g * m) = g:num` THEN
      REWRITE_TAC[GCD_LMUL; LT_MULT_LCANCEL; COPRIME_GCD] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `g = g * 1`] THEN
      REWRITE_TAC[EQ_MULT_LCANCEL] THEN ASM_MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `e:num`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC[GCD_LMUL; LT_MULT_LCANCEL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[COPRIME_GCD]) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhs o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_COPRIME_RESIDUES; EQ_MULT_LCANCEL] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

let VSUM_CX_INTEGER_EXISTS = prove
 (`!(f:A->complex) s.
        FINITE s /\ (!x. x IN s ==> ?r. integer r /\ f x = Cx r)
        ==> ?r. integer r /\ vsum s f = Cx r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_TAC `r:A->real`) THEN
  EXISTS_TAC `sum s (r:A->real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGER_SUM THEN ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM VSUM_CX] THEN MATCH_MP_TAC VSUM_EQ THEN
    ASM_SIMP_TAC[]]);;

let ROOT_UNITY_PRIMITIVE_SUM_INTEGER = prove
 (`!m. ~(m = 0)
       ==> ?r. integer r /\
               vsum {e | e < m /\ coprime(e,m)}
                    (\e. cexp(Cx(&2) * Cx pi * ii / Cx(&m)) pow e) = Cx r`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:num`; `\e. cexp(Cx(&2) * Cx pi * ii / Cx(&m)) pow e`]
    VSUM_GCD_GROUP) THEN
  MP_TAC(SPECL [`m:num`; `1`] ROOT_UNITY_SUM_ZETA) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ONE] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `vsum {g | g divides m}
     (\g. vsum {e | e < m DIV g /\ coprime(e,m DIV g)}
            (\e. cexp(Cx(&2) * Cx pi * ii / Cx(&m)) pow (g * e))) =
    vsum {g | g divides m}
     (\g. vsum {e | e < m DIV g /\ coprime(e,m DIV g)}
            (\e. cexp(Cx(&2) * Cx pi * ii / Cx(&(m DIV g))) pow e))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ROOT_UNITY_ZETA_POW_DIVISOR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\g. vsum {e | e < m DIV g /\ coprime(e,m DIV g)}
            (\e. cexp(Cx(&2) * Cx pi * ii / Cx(&(m DIV g))) pow e)`;
    `{g:num | g divides m}`; `1`] VSUM_DELETE) THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM; DIVIDES_1; DIV_1] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_RING
    `a:complex = b - c ==> b = a + c`)) THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `?r. integer r /\
        vsum ({g | g divides m} DELETE 1)
         (\g. vsum {e | e < m DIV g /\ coprime(e,m DIV g)}
                (\e. cexp(Cx(&2) * Cx pi * ii / Cx(&(m DIV g))) pow e)) =
        Cx r`
  (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC VSUM_CX_INTEGER_EXISTS THEN
    ASM_SIMP_TAC[FINITE_DELETE; FINITE_DIVISORS; IN_DELETE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `g:num`] DIVIDES_NONZERO_COFACTOR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `1 * m DIV g < g * m DIV g` MP_TAC THENL
     [REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[MULT_CLAUSES]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `(if m = 1 then &1 else &0) - (r:real)` THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[CX_SUB] THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP
   (COMPLEX_RING `a:complex = b + c ==> c = a - b`)));;

(* ------------------------------------------------------------------------- *)
(* The elementary substitute for Galois invariance: if an integer polynomial *)
(* function f satisfies f(zeta^(v t)) = f(zeta^t) for all t and all v prime  *)
(* to d, then f(zeta) is an integer. The residue class sums cbar_e of the    *)
(* coefficients satisfy cbar_(v e) = cbar_e (Fourier inversion and the       *)
(* permutation t -> v t), so f(zeta) is the sum over g dividing d of cbar_g  *)
(* times a sum of primitive (d/g)-th roots of unity.                         *)
(* ------------------------------------------------------------------------- *)

let INTPOLYFUN_ROOT_UNITY_INVARIANT_INTEGER = prove
 (`!f d. intpolyfun f /\ ~(d = 0) /\
         (!v t. coprime(v,d)
                ==> f(cexp(Cx(&2) * Cx pi * ii / Cx(&d)) pow (v * t)) =
                    f(cexp(Cx(&2) * Cx pi * ii / Cx(&d)) pow t))
         ==> ?r. integer r /\ f(cexp(Cx(&2) * Cx pi * ii / Cx(&d))) = Cx r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "inv"))) THEN
  REWRITE_TAC[intpolyfun] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` (X_CHOOSE_THEN `s:num->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "f"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ROOT_UNITY_ZETA_POW_D) THEN
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii / Cx(&d))` THEN
  ABBREV_TAC `cb = \e. sum {k | k IN s /\ k MOD d = e} (c:num->real)` THEN
  SUBGOAL_THEN `!e. integer((cb:num->real) e)` ASSUME_TAC THENL
   [EXPAND_TAC "cb" THEN GEN_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGER_SUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. f((z:complex) pow t) =
        vsum {e | e < d} (\e. Cx((cb:num->real) e) * z pow (t * e))`
  (LABEL_TAC "res") THENL
   [GEN_TAC THEN REMOVE_THEN "f" (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "cb" THEN REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
    MATCH_MP_TAC VSUM_POW_ROOT_UNITY_RESIDUES THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW; COMPLEX_POW_ONE];
    REMOVE_THEN "f" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!e. e < d
        ==> vsum {t | t < d}
             (\t. f((z:complex) pow t) * z pow (t * e * (d - 1))) =
            Cx(&d) * Cx((cb:num->real) e)`
  (LABEL_TAC "dft") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`d:num`; `\k. Cx((cb:num->real) k)`; `e:num`]
      ROOT_UNITY_DFT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v e. coprime(v,d) /\ e < d ==> (cb:num->real)((v * e) MOD d) = cb e`
  (LABEL_TAC "cbinv") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(v * e) MOD d < d` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
    REWRITE_TAC[GSYM CX_INJ] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `!a x y. ~(a = Cx(&0)) /\ a * x = a * y ==> x = y`) THEN
    EXISTS_TAC `Cx(&d)` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    USE_THEN "dft" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(v * e) MOD d < d`));
                  GSYM(MATCH_MP th (ASSUME `(e:num) < d`))]) THEN
    MP_TAC(SPECL [`d:num`; `v:num`] COPRIME_MULT_MOD_PERMUTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [GSYM th])
      ASSUME_TAC) THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:num` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN BINOP_TAC THENL
     [SUBGOAL_THEN `(z:complex) pow ((v * t) MOD d) = z pow (v * t)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC COMPLEX_POW_ROOT_UNITY_MOD THEN ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN USE_THEN "inv" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(SPEC `d:num` ROOT_UNITY_ZETA_POW_EQ) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC(NUMBER_RULE
       `(a == v * e) (mod d) /\ (b == v * t) (mod d)
        ==> (t * a * x == b * e * x:num) (mod d)`) THEN
      REWRITE_TAC[CONG_LMOD; CONG_REFL]];
    ALL_TAC] THEN
  REMOVE_THEN "res" (MP_TAC o SPEC `1`) THEN
  REWRITE_TAC[COMPLEX_POW_1; MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`d:num`; `\e. Cx((cb:num->real) e) * (z:complex) pow e`]
    VSUM_GCD_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_CX_INTEGER_EXISTS THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM] THEN
  X_GEN_TAC `g:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:num`; `g:num`] DIVIDES_NONZERO_COFACTOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `d DIV g` ROOT_UNITY_PRIMITIVE_SUM_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "R"))) THEN
  EXISTS_TAC `(cb:num->real)(g MOD d) * r` THEN
  ASM_SIMP_TAC[INTEGER_MUL; CX_MUL] THEN
  REMOVE_THEN "R" (SUBST1_TAC o SYM) THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_COPRIME_RESIDUES] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN
    MP_TAC(SPECL [`d:num`; `g:num`; `e:num`] COPRIME_UNIT_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(v * g MOD d) MOD d = g * e` (SUBST1_TAC o SYM) THENL
     [TRANS_TAC EQ_TRANS `(g * e) MOD d` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM CONG] THEN
        MATCH_MP_TAC(NUMBER_RULE
         `(a == g) (mod d) /\ (v * g == g * e) (mod d)
          ==> (v * a == g * e:num) (mod d)`) THEN
        ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL];
        MATCH_MP_TAC MOD_LT THEN
        GEN_REWRITE_TAC RAND_CONV [SYM(ASSUME `g * d DIV g = d`)] THEN
        REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_REWRITE_TAC[]];
      USE_THEN "cbinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ]];
    EXPAND_TAC "z" THEN MATCH_MP_TAC ROOT_UNITY_ZETA_POW_DIVISOR THEN
    ASM_REWRITE_TAC[]]);;
the_interface := mf_rootunityint_saved_interface;;
