(* ========================================================================= *)
(* Duality between weight-2 cusp forms for Gamma0(N) (N nonzero) and the     *)
(* C-span of the Hecke algebra gamma0_hecke_algebrak N 2 {} acting on them,  *)
(* with a_1(h) = qcoefficient (&1) h 1 the first q-coefficient: the span has *)
(* a basis drawn from the algebra whose card is fdim of the cusp forms, and  *)
(* every C-linear functional on the span is L |-> a_1(L f) for a cusp form   *)
(* f. Route: an independent subset of the algebra of maximal card; its card  *)
(* is at most fdim by the transposes F_t = vsum B (\b. a_1(t b) * b) for a   *)
(* basis B, and at least fdim by the a_1 pairing (mf_heckeqone.ml) and the   *)
(* vanishing theorem (mf_heckespanzero.ml).                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/complex_ring.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_leancore.ml";;
needs "FLT/mf_gamma02.ml";;
needs "FLT/mf_heckealgkring.ml";;
needs "FLT/mf_gamma0.ml";;
needs "FLT/mf_heckeqone.ml";;
needs "FLT/mf_heckespanzero.ml";;

(* ------------------------------------------------------------------------- *)
(* Helper: an element t of the weight-2 Hecke algebra commutes on the upper  *)
(* half plane with a finite C-combination of cusp forms.                     *)
(* ------------------------------------------------------------------------- *)

let QH_HECKE_VSUM_UHP = prove
 (`!N t (B:(complex->complex)->bool) x g z.
     t IN ring_carrier(gamma0_hecke_algebrak N 2 {}) /\ FINITE B /\
     (!b. b IN B ==> cusp_form 2 (congruence_subgroup_0 N) b) /\
         cusp_form 2 (congruence_subgroup_0 N) g /\
     (!w. w IN upper_halfplane ==> g w = vsum B (\b. x b * b w)) /\
         z IN upper_halfplane
     ==> t g z = vsum B (\b. x b * t b z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `2:num`; `{}:num->bool`;
                 `t:(complex->complex)->complex->complex`]
         IN_GAMMA0_HECKE_ALGEBRAK) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= (2:num)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GAMMA0_HECKE_ALGEBRA_OPSK_HECKEOPSK) THEN
  ASM_REWRITE_TAC[heckerestk] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `vsum (B:(complex->complex)->bool)
                    (\b. x b * s b (z:complex))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:complex->complex` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `(s:(complex->complex)->complex->complex)
                (\w. vsum (B:(complex->complex)->bool)
                       (\b. x b * b w)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MATCH_MP HECKEOPSK_UHP_EQ
      (ASSUME `heckeopsk N 2 s`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `FINITE (B:(complex->complex)->bool)` THEN
  SPEC_TAC(`B:(complex->complex)->bool`,`B:(complex->complex)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN SIMP_TAC[VSUM_CLAUSES] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`Cx(&0)`; `\w:complex. Cx(&0)`; `z:complex`]
      (MATCH_MP HECKEOPSK_CMUL
        (ASSUME `heckeopsk N 2 s`))) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    MAP_EVERY X_GEN_TAC
     [`a:complex->complex`; `C:(complex->complex)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`(x:(complex->complex)->complex) a`; `Cx(&1)`;
                  `a:complex->complex`;
                  `\w. vsum (C:(complex->complex)->bool) (\b. x b * b w)`;
                  `z:complex`]
      (MATCH_MP HECKEOPSK_LINEAR
        (ASSUME `heckeopsk N 2 s`))) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Helper: the same for the first q-coefficient of t g.                      *)
(* ------------------------------------------------------------------------- *)

let QH_QONE_HECKE_VSUM = prove
 (`!N t (B:(complex->complex)->bool) x g.
     t IN ring_carrier(gamma0_hecke_algebrak N 2 {}) /\ FINITE B /\
     (!b. b IN B ==> cusp_form 2 (congruence_subgroup_0 N) b) /\
         cusp_form 2 (congruence_subgroup_0 N) g /\
     (!w. w IN upper_halfplane ==> g w = vsum B (\b. x b * b w))
     ==> qcoefficient (&1) (t g) 1 =
         vsum B (\b. x b * qcoefficient (&1) (t b) 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!h. cusp_form 2 (congruence_subgroup_0 N) h
        ==> qexp1 ((t:(complex->complex)->complex->complex) h)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`2:num`; `congruence_subgroup_0 N`] THEN
    ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
    MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRAK_CUSP THEN
    EXISTS_TAC `{}:num->bool` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:(complex->complex)->complex->complex`;
                 `x:(complex->complex)->complex`;
                 `B:(complex->complex)->bool`] QCOEFF_VSUM_QEXP1) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `1`) THEN BETA_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`N:num`; `t:(complex->complex)->complex->complex`;
                 `B:(complex->complex)->bool`;
                 `x:(complex->complex)->complex`;
                 `g:complex->complex`; `z:complex`] QH_HECKE_VSUM_UHP) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Helper: for a basis B of the cusp forms, a C-relation on the upper half   *)
(* plane of the transposes F_t = vsum B (\b. a_1(t b) * b) of the elements t *)
(* of s gives the same relation of the numbers a_1(t g) for every cusp form  *)
(* g.                                                                        *)
(* ------------------------------------------------------------------------- *)

let QH_TRANSPOSE_ZERO = prove
 (`!N (B:(complex->complex)->bool) s c.
     fbasis {f | cusp_form 2 (congruence_subgroup_0 N) f} B /\ FINITE s /\
     s SUBSET ring_carrier(gamma0_hecke_algebrak N 2 {}) /\
     (!z. z IN upper_halfplane
          ==> vsum s (\t. c t * vsum B (\b. qcoefficient (&1) (t b) 1 * b z)) =
              Cx(&0))
     ==> !g. cusp_form 2 (congruence_subgroup_0 N) g
             ==> vsum s (\t. c t * qcoefficient (&1) (t g) 1) = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fbasis; SUBSET; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (B:(complex->complex)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[findep]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:complex->complex.
      b IN B
      ==> vsum (s:((complex->complex)->complex->complex)->bool)
               (\t. (c:((complex->complex)->complex->complex)->complex) t *
                    qcoefficient (&1) (t b) 1) = Cx(&0)`
  (LABEL_TAC "K") THENL
   [MP_TAC(ASSUME `findep (B:(complex->complex)->bool)`) THEN
    REWRITE_TAC[findep] THEN
    DISCH_THEN(MP_TAC o SPEC
      `\b:complex->complex.
         vsum (s:((complex->complex)->complex->complex)->bool)
              (\t. (c:((complex->complex)->complex->complex)->complex) t *
                   qcoefficient (&1) (t b) 1)` o
      CONJUNCT2) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_COMPLEX_LMUL] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?x:(complex->complex)->complex.
      !w. w IN upper_halfplane
          ==> (g:complex->complex) w =
              vsum (B:(complex->complex)->bool) (\b. x b * b w)`
  (X_CHOOSE_TAC `x:(complex->complex)->complex`) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum (s:((complex->complex)->complex->complex)->bool)
         (\t. (c:((complex->complex)->complex->complex)->complex) t *
              vsum (B:(complex->complex)->bool)
               (\b. (x:(complex->complex)->complex) b *
                    qcoefficient (&1) (t b) 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `t:(complex->complex)->complex->complex` THEN
    DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC QH_QONE_HECKE_VSUM THEN EXISTS_TAC `N:num` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `b:complex->complex` THEN DISCH_TAC THEN BETA_TAC THEN
  REMOVE_THEN "K" (MP_TAC o SPEC `b:complex->complex`) THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[COMPLEX_RING
   `(c:complex) * (x:complex) * (q:complex) = x * c * q`] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; COMPLEX_MUL_RZERO; COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* Helper: a_1 of a C-combination of elements of the Hecke algebra applied   *)
(* to a cusp form.                                                           *)
(* ------------------------------------------------------------------------- *)

let QH_QONE_COMB = prove
 (`!N (s:((complex->complex)->complex->complex)->bool) c
     (f:complex->complex) (h:complex->complex).
     FINITE s /\ s SUBSET ring_carrier(gamma0_hecke_algebrak N 2 {}) /\
     cusp_form 2 (congruence_subgroup_0 N) f /\
     (!z. z IN upper_halfplane ==> h z = vsum s (\t. c t * t f z))
     ==> qcoefficient (&1) h 1 = vsum s (\t. c t * qcoefficient (&1) (t f) 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:(complex->complex)->complex->complex.
      t IN s ==> t IN ring_carrier(gamma0_hecke_algebrak N 2 {})`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:(complex->complex)->complex->complex.
      t IN s ==> qexp1 (t (f:complex->complex))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`2:num`; `congruence_subgroup_0 N`] THEN
    ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
    MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRAK_CUSP THEN
    EXISTS_TAC `{}:num->bool` THEN ASM_SIMP_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `qcoefficient (&1)
     (\z. vsum (s:((complex->complex)->complex->complex)->bool)
               (\t. (c:((complex->complex)->complex->complex)->complex) t *
                    t (f:complex->complex) z)) 1` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`\t:(complex->complex)->complex->complex. t (f:complex->complex)`;
      `c:((complex->complex)->complex->complex)->complex`;
      `s:((complex->complex)->complex->complex)->bool`]
     QCOEFF_VSUM_QEXP1) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Helper: a C-relation of the transposes F_t gives the same relation of the *)
(* operators t on cusp forms on the upper half plane (by the vanishing       *)
(* theorem of mf_heckespanzero.ml).                                          *)
(* ------------------------------------------------------------------------- *)

let QH_TRANSPOSE_COMB_ZERO = prove
 (`!N (B:(complex->complex)->bool) s c.
     fbasis {f | cusp_form 2 (congruence_subgroup_0 N) f} B /\ FINITE s /\
     s SUBSET ring_carrier(gamma0_hecke_algebrak N 2 {}) /\
     (!z. z IN upper_halfplane
          ==> vsum s (\t. c t * vsum B (\b. qcoefficient (&1) (t b) 1 * b z)) =
              Cx(&0))
     ==> !f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
               ==> vsum s (\t. c t * t f z) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP QH_TRANSPOSE_ZERO th) THEN
                       STRIP_ASSUME_TAC th) THEN
  MP_TAC(ISPECL
   [`N:num`;
    `\(f:complex->complex) (z:complex).
       vsum (s:((complex->complex)->complex->complex)->bool)
            (\t. (c:((complex->complex)->complex->complex)->complex) t *
                 t f z)`]
   CUSP_FORM_EQ_ZERO_OF_MEM_SPAN_HECKE_ALGEBRA_OF_FORALL_QCOEFF_ONE_EQ_ZERO)
     THEN
  BETA_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`s:((complex->complex)->complex->complex)->bool`;
        `c:((complex->complex)->complex->complex)->complex`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`N:num`; `s:((complex->complex)->complex->complex)->bool`;
        `c:((complex->complex)->complex->complex)->complex`;
        `f:complex->complex`;
        `\z:complex.
           vsum (s:((complex->complex)->complex->complex)->bool)
                (\t. (c:((complex->complex)->complex->complex)->complex) t *
                     t (f:complex->complex) z)`]
       QH_QONE_COMB) THEN
      ASM_SIMP_TAC[]];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Helper: a C-combination of a basis of the cusp forms is a cusp form.      *)
(* ------------------------------------------------------------------------- *)

let QH_FBASIS_COMB_CUSP = prove
 (`!N (B:(complex->complex)->bool) (a:(complex->complex)->complex).
     fbasis {f | cusp_form 2 (congruence_subgroup_0 N) f} B
     ==> cusp_form 2 (congruence_subgroup_0 N) (\z. vsum B (\b. a b * b z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fbasis; SUBSET; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`;
    `\b:complex->complex. b`; `a:(complex->complex)->complex`;
    `B:(complex->complex)->bool`] FSPACE_VSUM) THEN
  REWRITE_TAC[FSPACE_CUSP_GAMMA0; IN_ELIM_THM] THEN BETA_TAC THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[findep]);;

(* ------------------------------------------------------------------------- *)
(* Helper: a cusp form g with a_1(t g) = 0 for every t in the Hecke algebra  *)
(* vanishes on the upper half plane (by the theorem of mf_heckeqone.ml).     *)
(* ------------------------------------------------------------------------- *)

let QH_QONE_ALL_ZERO = prove
 (`!N (g:complex->complex).
     cusp_form 2 (congruence_subgroup_0 N) g /\
     (!t:(complex->complex)->complex->complex.
        t IN ring_carrier(gamma0_hecke_algebrak N 2 {})
        ==> qcoefficient (&1) (t g) 1 = Cx(&0))
     ==> !z. z IN upper_halfplane ==> g z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC QCOEFF_ZERO_QEXP1 THEN CONJ_TAC THENL
   [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`2:num`; `congruence_subgroup_0 N`] THEN
    ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION;
                 CUSP_FORM_IMP_MODULAR_FORM];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_MESON_TAC[CUSP_FORM_GAMMA0_QCOEFF_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `2:num`; `n:num`]
    CUSP_FORM_EXISTS_MEM_HECKE_ALGEBRA_QCOEFF_ONE_EQ_QCOEFF_OF_ONE_LE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(complex->complex)->complex->complex`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The finrank of the C-span of gamma0_hecke_algebrak N 2 {} acting on cusp  *)
(* forms is written as the card of a basis drawn from the algebra: a finite  *)
(* subset s of the algebra whose elements are C-linearly independent as      *)
(* operators on cusp forms on the upper half plane, with CARD s = fdim of    *)
(* the cusp forms, such that every finite C-combination of elements of the   *)
(* algebra agrees on cusp forms on the upper half plane with a C-combination *)
(* of the elements of s. Local lets: cards of independent subsets (bounded   *)
(* by the transposes F_t), a maximal independent subset, generation of the   *)
(* span by it, and the lower bound CARD s >= fdim by the a_1 pairing.        *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_FINRANK_SPAN_HECKE_ALGEBRA_EQ_FINRANK =
  let QH_IND_CARD_LE = prove
   (`!N (B:(complex->complex)->bool)
       (s:((complex->complex)->complex->complex)->bool).
       fbasis {f | cusp_form 2 (congruence_subgroup_0 N) f} B /\ FINITE s /\
       s SUBSET ring_carrier(gamma0_hecke_algebrak N 2 {}) /\
       (!c.
        (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
                   ==> vsum s (\t. c t * t f z) = Cx(&0))
            ==> !t. t IN s ==> c t = Cx(&0))
       ==> CARD s <= CARD B`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`CARD (B:(complex->complex)->bool)`;
      `{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`;
      `\(t:(complex->complex)->complex->complex) (z:complex).
         vsum (B:(complex->complex)->bool)
             (\b. qcoefficient (&1) (t b) 1 * b z)`;
      `s:((complex->complex)->complex->complex)->bool`] FDIMLE_LIN_DEP) THEN
    ASM_SIMP_TAC[FSPACE_CUSP_GAMMA0; FBASIS_FDIMLE; IN_ELIM_THM;
                 QH_FBASIS_COMB_CUSP] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `c:((complex->complex)->complex->complex)->complex`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (ASSUME_TAC o BETA_RULE))) THEN
    MP_TAC(ISPECL [`N:num`; `B:(complex->complex)->bool`;
                   `s:((complex->complex)->complex->complex)->bool`;
                   `c:((complex->complex)->complex->complex)->complex`]
           QH_TRANSPOSE_COMB_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]) in
  let QH_IND_INSERT = prove
   (`!N (s:((complex->complex)->complex->complex)->bool) t0.
       FINITE s /\
       (!c.
        (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
                   ==> vsum s (\t. c t * t f z) = Cx(&0))
            ==> !t. t IN s ==> c t = Cx(&0)) /\
       ~(t0 IN s) /\
       ~(!c.
         (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
                    ==> vsum (t0 INSERT s) (\t. c t * t f z) = Cx(&0))
             ==> !t. t IN t0 INSERT s ==> c t = Cx(&0))
       ==> ?e. !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
           z IN upper_halfplane
                     ==> t0 f z = vsum s (\t. e t * t f z)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "I")
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    SIMP_TAC[VSUM_CLAUSES;
             ASSUME `FINITE (s:((complex->complex)->complex->complex)->bool)`;
             ASSUME `~((t0:(complex->complex)->complex->complex) IN s)`;
             IN_INSERT; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `c:((complex->complex)->complex->complex)->complex`
      (CONJUNCTS_THEN2 (LABEL_TAC "Z") MP_TAC)) THEN
    ASM_CASES_TAC
     `(c:((complex->complex)->complex->complex)->complex) t0 = Cx(&0)` THENL
     [MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
      X_GEN_TAC `t:(complex->complex)->complex->complex` THEN
      ASM_CASES_TAC `t:(complex->complex)->complex->complex = t0` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "I" (MP_TAC o SPEC
        `c:((complex->complex)->complex->complex)->complex`) THEN
      ANTS_TAC THENL
       [MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
        STRIP_TAC THEN
        REMOVE_THEN "Z" (MP_TAC o SPECL [`f:complex->complex`; `z:complex`])
          THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(K ALL_TAC) THEN
    EXISTS_TAC
     `\t:(complex->complex)->complex->complex.
        --((c:((complex->complex)->complex->complex)->complex) t / c t0)` THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `--(inv((c:((complex->complex)->complex->complex)->complex) t0)) *
      vsum (s:((complex->complex)->complex->complex)->bool)
           (\t. c t * t (f:complex->complex) (z:complex))` THEN
    CONJ_TAC THENL
     [REMOVE_THEN "Z" (MP_TAC o SPECL [`f:complex->complex`; `z:complex`]) THEN
      ASM_SMT_TAC[COMPLEX_FIELD
       `!a x v:complex. ~(a = Cx(&0)) ==> a * x + v = Cx(&0)
                        ==> x = --(inv a) * v`];
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL;
        ASSUME `FINITE (s:((complex->complex)->complex->complex)->bool)`] THEN
      MATCH_MP_TAC VSUM_EQ THEN
      REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[complex_div] THEN
      CONV_TAC COMPLEX_RING]) in
  let QH_HECKE_MAXIND = prove
   (`!N (B:(complex->complex)->bool).
       fbasis {f | cusp_form 2 (congruence_subgroup_0 N) f} B
       ==> ?s:((complex->complex)->complex->complex)->bool.
             FINITE s /\ s SUBSET ring_carrier(gamma0_hecke_algebrak N 2 {}) /\
             (!c.
              (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
               z IN upper_halfplane
                         ==> vsum s (\t. c t * t f z) = Cx(&0))
                  ==> !t. t IN s ==> c t = Cx(&0)) /\
             (!t0. t0 IN ring_carrier(gamma0_hecke_algebrak N 2 {})
                   ==> ?e. !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                       z IN upper_halfplane
                                 ==> t0 f z = vsum s (\t. e t * t f z))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC
     `\n. ?s:((complex->complex)->complex->complex)->bool.
            FINITE s /\ s SUBSET ring_carrier(gamma0_hecke_algebrak N 2 {}) /\
            (!c.
             (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
              z IN upper_halfplane
                         ==> vsum s (\t. c t * t f z) = Cx(&0))
                  ==> !t. t IN s ==> c t = Cx(&0)) /\ CARD s = n` num_MAX) THEN
    BETA_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`0:num`;
         `{}:((complex->complex)->complex->complex)->bool`] THEN
        REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY; CARD_CLAUSES];
        EXISTS_TAC `CARD (B:(complex->complex)->bool)` THEN X_GEN_TAC `n:num`
          THEN
        DISCH_THEN(X_CHOOSE_THEN
          `s:((complex->complex)->complex->complex)->bool` STRIP_ASSUME_TAC)
            THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC QH_IND_CARD_LE THEN
        EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `s:((complex->complex)->complex->complex)->bool`
        STRIP_ASSUME_TAC) (LABEL_TAC "MAX"))) THEN
    EXISTS_TAC `s:((complex->complex)->complex->complex)->bool`
      THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t0:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(t0:(complex->complex)->complex->complex) IN s` THENL
     [EXISTS_TAC `\t:(complex->complex)->complex->complex. if t = t0 then Cx(&1)
       else Cx(&0)` THEN
      MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC
        THEN
      TRANS_TAC EQ_TRANS
       `vsum (s:((complex->complex)->complex->complex)->bool)
             (\t. if t = t0 then (t0:(complex->complex)->complex->complex)
               (f:complex->complex) (z:complex)
                  else vec 0)` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[VSUM_DELTA];
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC
          `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
        BETA_TAC THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
      ALL_TAC] THEN
    MATCH_MP_TAC QH_IND_INSERT THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "MAX" (MP_TAC o SPEC `SUC m`) THEN
    REWRITE_TAC[ARITH_RULE `~(SUC m <= m)`] THEN
    EXISTS_TAC `(t0:(complex->complex)->complex->complex) INSERT s` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN
    SIMP_TAC[CARD_CLAUSES; ASSUME `FINITE
      (s:((complex->complex)->complex->complex)->bool)`;
             ASSUME `~((t0:(complex->complex)->complex->complex) IN s)`;
               ASSUME `CARD (s:((complex->complex)->complex->complex)->bool) =
                 m`]) in
  let QH_SPAN_OF_GEN = prove
   (`!N (s:((complex->complex)->complex->complex)->bool).
       FINITE s /\
       (!t0. t0 IN ring_carrier(gamma0_hecke_algebrak N 2 {})
             ==> ?e. !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                 z IN upper_halfplane
                           ==> t0 f z = vsum s (\t. e t * t f z))
       ==> !L:(complex->complex)->complex->complex.
             (?r a. FINITE r /\ r SUBSET ring_carrier(gamma0_hecke_algebrak N 2
               {}) /\
                    (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                     z IN upper_halfplane
                           ==> L f z = vsum r (\t. a t * t f z)))
             ==> ?e. !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                 z IN upper_halfplane
                           ==> L f z = vsum s (\t. e t * t f z)`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `e:((complex->complex)->complex->complex)->((complex->complex)->complex->
          complex)->complex` (LABEL_TAC "E")) THEN
    X_GEN_TAC `L:(complex->complex)->complex->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `r:((complex->complex)->complex->complex)->bool`
      (X_CHOOSE_THEN `a:((complex->complex)->complex->complex)->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "LR"))))) THEN
    EXISTS_TAC `\u:(complex->complex)->complex->complex. vsum
      (r:((complex->complex)->complex->complex)->bool) (\t.
        (a:((complex->complex)->complex->complex)->complex) t * e t u)` THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (r:((complex->complex)->complex->complex)->bool)
       (\t. (a:((complex->complex)->complex->complex)->complex) t *
            vsum (s:((complex->complex)->complex->complex)->bool)
             (\u.
               (e:((complex->complex)->complex->complex)->((complex->complex)->
                   complex->complex)->complex) t u * u (f:complex->complex)
                     (z:complex)))` THEN
    CONJ_TAC THENL
     [REMOVE_THEN "LR" (MP_TAC o SPECL [`f:complex->complex`; `z:complex`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC
        `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_TERM_TAC THEN
      USE_THEN "E" (MP_TAC o SPEC `t:(complex->complex)->complex->complex`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`f:complex->complex`; `z:complex`]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL;
             ASSUME `FINITE (r:((complex->complex)->complex->complex)->bool)`;
               ASSUME `FINITE (s:((complex->complex)->complex->complex)->bool)`]
                 THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
    REWRITE_TAC[ASSUME `FINITE
      (r:((complex->complex)->complex->complex)->bool)`;
        ASSUME `FINITE (s:((complex->complex)->complex->complex)->bool)`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC]) in
  let QH_QONE_HECKE_LINEAR = prove
   (`!N (B:(complex->complex)->bool) (t:(complex->complex)->complex->complex)
     (f:complex->complex) g p q.
       fbasis {f | cusp_form 2 (congruence_subgroup_0 N) f} B /\ t IN
         ring_carrier(gamma0_hecke_algebrak N 2 {}) /\
       cusp_form 2 (congruence_subgroup_0 N) f /\
           cusp_form 2 (congruence_subgroup_0 N) g
       ==> qcoefficient (&1) (t (\z. p * f z + q * g z)) 1 =
           p * qcoefficient (&1) (t f) 1 + q * qcoefficient (&1) (t g) 1`,
    REPEAT GEN_TAC THEN REWRITE_TAC[fbasis; SUBSET; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `FINITE (B:(complex->complex)->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[findep]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?x:(complex->complex)->complex. !w. w IN upper_halfplane
         ==> (f:complex->complex) w =
                              vsum (B:(complex->complex)->bool)
                                  (\b. x b * b w)`
    (X_CHOOSE_TAC `x:(complex->complex)->complex`) THENL [ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?y:(complex->complex)->complex. !w. w IN upper_halfplane
         ==> (g:complex->complex) w =
                              vsum (B:(complex->complex)->bool)
                                  (\b. y b * b w)`
    (X_CHOOSE_TAC `y:(complex->complex)->complex`) THENL [ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cusp_form 2 (congruence_subgroup_0 N)
        (\z. (p:complex) * (f:complex->complex) z + (q:complex) * g z)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`N:num`; `2:num`] FSPACE_CUSP_GAMMA0) THEN
      REWRITE_TAC[fspace; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`f:complex->complex`; `g:complex->complex`;
                                 `p:complex`; `q:complex`] o
                 CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `t:(complex->complex)->complex->complex`;
      `B:(complex->complex)->bool`;
                   `\b:complex->complex. (p:complex) *
                     (x:(complex->complex)->complex) b + (q:complex) *
                       (y:(complex->complex)->complex) b`;
                   `\z:complex. (p:complex) * (f:complex->complex) z +
                     (q:complex) * g z`]
           QH_QONE_HECKE_VSUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      CONV_TAC COMPLEX_RING;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `t:(complex->complex)->complex->complex`;
      `B:(complex->complex)->bool`; `x:(complex->complex)->complex`;
                   `f:complex->complex`] QH_QONE_HECKE_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`N:num`; `t:(complex->complex)->complex->complex`;
      `B:(complex->complex)->bool`; `y:(complex->complex)->complex`;
                   `g:complex->complex`] QH_QONE_HECKE_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    BETA_TAC THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    CONV_TAC COMPLEX_RING) in
  let QH_HECKE_GEN_CARD_GE = prove
   (`!N (B:(complex->complex)->bool)
     (s:((complex->complex)->complex->complex)->bool).
       fbasis {f | cusp_form 2 (congruence_subgroup_0 N) f} B /\ FINITE s /\
           s SUBSET
         ring_carrier(gamma0_hecke_algebrak N 2 {}) /\
       (!t0. t0 IN ring_carrier(gamma0_hecke_algebrak N 2 {})
             ==> ?e. !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                 z IN upper_halfplane
                           ==> t0 f z = vsum s (\t. e t * t f z))
       ==> CARD B <= CARD s`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FINDEP_CARD_LE THEN
    EXISTS_TAC `{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`
    THEN
    REWRITE_TAC[FSPACE_CUSP_GAMMA0] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[fbasis]] THEN
    MP_TAC(ISPECL [`s:((complex->complex)->complex->complex)->bool`;
      `CARD (s:((complex->complex)->complex->complex)->bool)`] HAS_SIZE_INDEX)
        THEN
    ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `idx:num->(complex->complex)->complex->complex`
      STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[fdimle; IN_ELIM_THM] THEN
    EXISTS_TAC
     `\(g:complex->complex) (n:num).
        if n <
            CARD (s:((complex->complex)->complex->complex)->bool) then
                qcoefficient
          (&1) ((idx:num->(complex->complex)->complex->complex) n g) 1
        else Cx(&0)` THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f:complex->complex`; `g:complex->complex`;
                           `a:complex`; `b:complex`] THEN
      STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
      BETA_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID] THEN
      MATCH_MP_TAC QH_QONE_HECKE_LINEAR THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `B:(complex->complex)->bool`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    X_GEN_TAC `g:complex->complex` THEN BETA_TAC THEN SIMP_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC QH_QONE_ALL_ZERO THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:(complex->complex)->complex->complex`
      THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?e:((complex->complex)->complex->complex)->complex.
        !f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
              ==> (t:(complex->complex)->complex->complex) f z = vsum
                (s:((complex->complex)->complex->complex)->bool) (\u. e u * u f
                  z)`
    (X_CHOOSE_TAC `e:((complex->complex)->complex->complex)->complex`)
      THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `s:((complex->complex)->complex->complex)->bool`;
      `e:((complex->complex)->complex->complex)->complex`;
                   `g:complex->complex`;
                     `(t:(complex->complex)->complex->complex) g`] QH_QONE_COMB)
                       THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `u:(complex->complex)->complex->complex` THEN DISCH_TAC
      THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    SUBGOAL_THEN `?m. m < CARD (s:((complex->complex)->complex->complex)->bool)
      /\ (idx:num->(complex->complex)->complex->complex) m = u`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `qcoefficient (&1)
        ((idx:num->((complex->complex)->complex->complex))
      m (g:complex->complex)) 1 = Cx(&0)`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[COMPLEX_MUL_RZERO]]) in
  prove
   (`!N. ~(N = 0)
         ==> ?s:((complex->complex)->complex->complex)->bool.
               FINITE s /\ s SUBSET ring_carrier(gamma0_hecke_algebrak N 2 {})
                 /\
               CARD s = fdim {f | cusp_form 2 (congruence_subgroup_0 N) f} /\
               (!c.
                (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                 z IN upper_halfplane
                           ==> vsum s (\t. c t * t f z) = Cx(&0))
                    ==> !t. t IN s ==> c t = Cx(&0)) /\
               (!L:(complex->complex)->complex->complex.
                  (?r a. FINITE r /\
                   r SUBSET ring_carrier(gamma0_hecke_algebrak
                    N 2 {}) /\
                         (!g z. cusp_form 2 (congruence_subgroup_0 N) g /\
                          z IN upper_halfplane
                                ==> L g z = vsum r (\t. a t * t g z)))
                  ==> ?c. !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                      z IN upper_halfplane
                                ==> L f z = vsum s (\t. c t * t f z))`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `2:num`] GAMMA0_CUSP_FORMS_FINITE_DIM) THEN
    ASM_REWRITE_TAC[fspace_finite_dim] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:(complex->complex)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`N:num`; `B:(complex->complex)->bool`] QH_HECKE_MAXIND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:((complex->complex)->complex->complex)->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:((complex->complex)->complex->complex)->bool`
      THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
             [`{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`;
                     `B:(complex->complex)->bool`] FDIM_BASIS) THEN
      ASM_REWRITE_TAC[FSPACE_CUSP_GAMMA0] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC QH_IND_CARD_LE THEN EXISTS_TAC `N:num` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC QH_HECKE_GEN_CARD_GE THEN EXISTS_TAC `N:num` THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC QH_SPAN_OF_GEN THEN ASM_REWRITE_TAC[]]);;
