(* ========================================================================= *)
(* Adelic heights on GL_2 over a number field.                               *)
(* For a number field k with ring of integers r, a 2x2 matrix m over the     *)
(* adele ring adele_ring k has the height                                    *)
(*                                                                           *)
(*   adelic_height k m = product over the complex embeddings s of            *)
(*                       arch_local_height (m at s) *                        *)
(*                       product over the nonzero primes P of r of           *)
(*                       adic_local_height r P (m at P),                     *)
(*                                                                           *)
(* where arch_local_height m = |det m| / (|m21|^2 + |m22|^2) and             *)
(* adic_local_height r P m = |det m|_P / max(|m21|_P,|m22|_P)^2, with the    *)
(* P-adic absolute value adic_completion_abs r P x = N(P)^(-v_P(x)) on the   *)
(* fraction field of the P-adic completion. adelic_maximal_compact k is the  *)
(* set of matrices of level zero at every prime (adelic_level_zero) whose    *)
(* components at the complex embeddings are row isometries. The statements   *)
(* are the basic lemmas: H(diag(t,1)) = |t| (ADELIC_HEIGHT_DIAG_ONE),        *)
(* H(diag(a,1) h) = |a| H(h) (ADELIC_HEIGHT_DIAG_ONE_MUL), invariance of H   *)
(* under global points of GL_2(k) with lower left entry zero and under the   *)
(* Borel subgroup (ADELIC_HEIGHT_GLOBAL_POINTS_MUL_LOWER_ZERO,               *)
(* ADELIC_HEIGHT_GLOBAL_POINTS_MUL_BOREL), right invariance under the        *)
(* maximal compact subgroup (ADELIC_HEIGHT_MUL_MAXIMAL_COMPACT), and         *)
(* invariance under unipotent and central scalar factors                     *)
(* (ADELIC_HEIGHT_UNIPOTENT_CENTRAL_MUL). The two generic lemmas             *)
(* ULTRAMETRIC_MAT2_RMUL_DET_ROW and ULTRAMETRIC_MAT2_DET_UNIT hold for any  *)
(* ring with an ultrametric absolute value. H is continuous for the units    *)
(* topology of GL_2 over the adeles (CONTINUOUS_ADELIC_HEIGHT): the level    *)
(* zero subgroup at the unit ideal is open                                   *)
(* (ADELIC_LEVEL_ZERO_CARRIER_ENTRIES, OPEN_IN_ADELIC_LEVEL_ZERO_CARRIER),   *)
(* so the finite part of H is locally constant                               *)
(* (CONTINUOUS_ADELIC_HEIGHT_FINITE_PART), and the archimedean part is a     *)
(* finite product of continuous quotients                                    *)
(* (CONTINUOUS_ADELIC_HEIGHT_ARCH_PART).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 52 of the 54 theorems of this file are kept.  *)

needs "FLT/ideles.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/adelic_strong_approx.ml";;

(* ------------------------------------------------------------------------- *)
(* The P-adic absolute value, the local heights, the adelic height and the   *)
(* maximal compact subgroup.                                                 *)
(* ------------------------------------------------------------------------- *)

let adic_completion_abs = new_definition
 `adic_completion_abs (r:A ring) (P:A->bool) x =
        if x = ring_0(fraction_ring(adic_completion_ring r P)) then &0
        else &(ideal_norm r P) zpow
             --(dedekind_valuation
                 (adic_completion_ring r P,
                  fraction_ring(adic_completion_ring r P))
                 (ring_fractionate (adic_completion_ring r P)
                   {a | ring_regular (adic_completion_ring r P) a})
                 (ideal_generated (adic_completion_ring r P)
                   (IMAGE (adic_completion_ring_map r P) P))
                 x)`;;

let arch_local_height = new_definition
 `arch_local_height (m:complex^2^2) =
        norm(ring_matrix_det complex_ring m) /
        (norm(m$2$1) pow 2 + norm(m$2$2) pow 2)`;;

let adic_local_height = new_definition
 `adic_local_height (r:A ring) (P:A->bool)
                    (m:((num->A->bool)#(num->A->bool)->bool)^2^2) =
        adic_completion_abs r P
         (ring_matrix_det (fraction_ring(adic_completion_ring r P)) m) /
        (max (adic_completion_abs r P (m$2$1))
             (adic_completion_abs r P (m$2$2))) pow 2`;;

let adelic_height = new_definition
 `adelic_height (k:A ring)
    (m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
        product (complex_embeddings k)
                (\s. arch_local_height (lambda i j. FST(m$i$j) s)) *
        product {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0(ring_of_integers k)})}
                (\P. adic_local_height (ring_of_integers k) P
                       (lambda i j. SND(m$i$j) P))`;;

let adelic_maximal_compact = new_definition
 `adelic_maximal_compact (k:A ring) =
        {g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
         g IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
         !s. s IN complex_embeddings k
             ==> complex_row_isometry (lambda i j. FST(g$i$j) s)}`;;

(* ------------------------------------------------------------------------- *)
(* H(diag(t,1)) = |t| for an idele t.                                        *)
(* ------------------------------------------------------------------------- *)

let MATRIX_LAMBDA_FST_MAT2 = prove
 (`!(m:((S->D)#E)^2^2) (s:S).
        (lambda i j. FST(m$i$j) s):D^2^2 =
        ring_mat2 (FST(m$1$1) s) (FST(m$1$2) s)
                  (FST(m$2$1) s) (FST(m$2$2) s)`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
           RING_MAT2_COMPONENT]);;

let MATRIX_LAMBDA_SND_MAT2 = prove
 (`!(m:(E#(S->D))^2^2) (s:S).
        (lambda i j. SND(m$i$j) s):D^2^2 =
        ring_mat2 (SND(m$1$1) s) (SND(m$1$2) s)
                  (SND(m$2$1) s) (SND(m$2$2) s)`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
           RING_MAT2_COMPONENT]);;

let ARCH_LOCAL_HEIGHT_MAT2 = prove
 (`!a b c d:complex.
        arch_local_height(ring_mat2 a b c d) =
        norm(a * d - b * c) / (norm c pow 2 + norm d pow 2)`,
  SIMP_TAC[arch_local_height; RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES;
           IN_UNIV; COMPLEX_RING_SUB; RING_MAT2_COMPONENT]);;

let ADIC_LOCAL_HEIGHT_MAT2 = prove
 (`!(r:A ring) P a b c d.
        a IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        b IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        c IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        d IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> adic_local_height r P (ring_mat2 a b c d) =
            adic_completion_abs r P
             (ring_sub (fraction_ring(adic_completion_ring r P))
               (ring_mul (fraction_ring(adic_completion_ring r P)) a d)
               (ring_mul (fraction_ring(adic_completion_ring r P)) b c)) /
            (max (adic_completion_abs r P c)
                 (adic_completion_abs r P d)) pow 2`,
  SIMP_TAC[adic_local_height; RING_MATRIX_DET_MAT2; RING_MAT2_COMPONENT]);;

let ADIC_COMPLETION_ABS_0 = prove
 (`!(r:A ring) P.
        adic_completion_abs r P
         (ring_0(fraction_ring(adic_completion_ring r P))) = &0`,
  REWRITE_TAC[adic_completion_abs]);;

let ADIC_COMPLETION_ABS_NONZERO = prove
 (`!(r:A ring) P x.
        ~(x = ring_0(fraction_ring(adic_completion_ring r P)))
        ==> adic_completion_abs r P x =
            &(ideal_norm r P) zpow
            --(dedekind_valuation
                (adic_completion_ring r P,
                 fraction_ring(adic_completion_ring r P))
                (ring_fractionate (adic_completion_ring r P)
                  {a | ring_regular (adic_completion_ring r P) a})
                (ideal_generated (adic_completion_ring r P)
                  (IMAGE (adic_completion_ring_map r P) P))
                x)`,
  SIMP_TAC[adic_completion_abs]);;

let ADIC_COMPLETION_ABS_FINITE_ADELE = prove
 (`!(r:A ring) P a.
        ~(a P = ring_0(fraction_ring(adic_completion_ring r P)))
        ==> adic_completion_abs r P (a P) =
            &(ideal_norm r P) zpow --(finite_adele_valuation r P a)`,
  SIMP_TAC[adic_completion_abs; finite_adele_valuation]);;

let ADIC_COMPLETION_ABS_1 = prove
 (`!(r:A ring) P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> adic_completion_abs r P
             (ring_1(fraction_ring(adic_completion_ring r P))) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_1(fraction_ring(adic_completion_ring r (P:A->bool))) =
      ring_0(fraction_ring(adic_completion_ring r P)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[field]; ALL_TAC] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ABS_NONZERO; DEDEKIND_VALUATION_1] THEN
  REWRITE_TAC[INT_NEG_0; REAL_ZPOW_0]);;

let ADIC_COMPLETION_ABS_MUL = prove
 (`!(r:A ring) P x y.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ~(ideal_norm r P = 0) /\
        x IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        y IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> adic_completion_abs r P
             (ring_mul (fraction_ring(adic_completion_ring r P)) x y) =
            adic_completion_abs r P x * adic_completion_abs r P y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  ASM_CASES_TAC
   `x = ring_0(fraction_ring(adic_completion_ring r (P:A->bool)))` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; ADIC_COMPLETION_ABS_0; REAL_MUL_LZERO] THEN
  ASM_CASES_TAC
   `y = ring_0(fraction_ring(adic_completion_ring r (P:A->bool)))` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; ADIC_COMPLETION_ABS_0; REAL_MUL_RZERO] THEN
  SUBGOAL_THEN
   `~(ring_mul (fraction_ring(adic_completion_ring r (P:A->bool))) x y =
      ring_0(fraction_ring(adic_completion_ring r P)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ABS_NONZERO; DEDEKIND_VALUATION_MUL] THEN
  REWRITE_TAC[INT_NEG_ADD] THEN MATCH_MP_TAC REAL_ZPOW_ADD THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ]);;

let FINITE_IDELE_NORM_ALL_PRIMES = prove
 (`!(r:A ring) a.
        product {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (\P. &(ideal_norm r P) zpow --(finite_adele_valuation r P a)) =
        finite_idele_norm r a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_idele_norm] THEN
  MATCH_MP_TAC PRODUCT_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN
  ASM_CASES_TAC
   `finite_adele_valuation (r:A ring) P
     (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) = &0` THEN
  ASM_REWRITE_TAC[INT_NEG_0; REAL_ZPOW_0] THEN CONV_TAC TAUT);;

let FINITE_ADELE_DIAG_ONE_LOCAL = prove
 (`!(r:A ring) a P.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a /\
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> adic_local_height r P
             (ring_mat2 (a P) (ring_0(finite_adele_ring r) P)
                        (ring_0(finite_adele_ring r) P)
                        (ring_1(finite_adele_ring r) P)) =
            &(ideal_norm r P) zpow --(finite_adele_valuation r P a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
    ring_carrier(fraction_ring(adic_completion_ring r P)) /\
    ~(a P = ring_0(fraction_ring(adic_completion_ring r P)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IDELE_COMPONENT_NONZERO] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[ADIC_LOCAL_HEIGHT_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_SUB_RZERO; ADIC_COMPLETION_ABS_0;
               ADIC_COMPLETION_ABS_1] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ABS_FINITE_ADELE] THEN
  REWRITE_TAC[REAL_ARITH `max (&0:real) (&1) = &1`; REAL_POW_ONE; REAL_DIV_1]);;

let FINITE_ADELE_DIAG_ONE_HEIGHT = prove
 (`!(r:A ring) a.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a
        ==> product {P | prime_ideal r P /\ ~(P = {ring_0 r})}
             (\P. adic_local_height r P
                   (ring_mat2 (a P) (ring_0(finite_adele_ring r) P)
                              (ring_0(finite_adele_ring r) P)
                              (ring_1(finite_adele_ring r) P))) =
            finite_idele_norm r a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FINITE_IDELE_NORM_ALL_PRIMES] THEN
  MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FINITE_ADELE_DIAG_ONE_LOCAL]);;

let ADELIC_HEIGHT_DIAG_ONE = prove
 (`!(k:A ring) (t:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        number_field k /\ ring_unit (adele_ring k) t
        ==> adelic_height k
             (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                        (ring_1(adele_ring k))) =
            idele_norm k t`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(A->complex)->complex`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; PROD_RING] THEN
  STRIP_TAC THEN
  REWRITE_TAC[adelic_height; idele_norm; MATRIX_LAMBDA_FST_MAT2;
              MATRIX_LAMBDA_SND_MAT2; RING_MAT2_COMPONENT; FST; SND] THEN
  BINOP_TAC THENL
   [REWRITE_TAC[infinite_idele_norm; ARCH_LOCAL_HEIGHT_MAT2] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `s:A->complex` THEN
    DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN
     `ring_0(infinite_adele_ring k) (s:A->complex) = Cx(&0) /\
      ring_1(infinite_adele_ring (k:A ring)) s = Cx(&1)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION_DEFINED]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
                COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    REWRITE_TAC[REAL_ARITH `(&0:real) pow 2 + &1 pow 2 = &1`; REAL_DIV_1];
    MATCH_MP_TAC FINITE_ADELE_DIAG_ONE_HEIGHT THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* H(diag(a,1) h) = |a| H(h).                                                *)
(* ------------------------------------------------------------------------- *)

let ADELE_RING_FST_COMPONENTS = prove
 (`!(k:A ring)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) y s.
        s IN complex_embeddings k
        ==> FST(ring_0 (adele_ring k)) s = Cx(&0) /\
            FST(ring_1 (adele_ring k)) s = Cx(&1) /\
            FST(ring_neg (adele_ring k) x) s = --(FST x s) /\
            FST(ring_add (adele_ring k) x y) s = FST x s + FST y s /\
            FST(ring_sub (adele_ring k) x y) s = FST x s - FST y s /\
            FST(ring_mul (adele_ring k) x y) s = FST x s * FST y s`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN REWRITE_TAC[adele_ring; PROD_RING; ring_sub] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION_DEFINED] THEN
  CONV_TAC COMPLEX_RING);;

let ADELE_RING_SND_COMPONENTS = prove
 (`!(k:A ring)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) y P.
        prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0(ring_of_integers k)})
        ==> SND(ring_0 (adele_ring k)) P =
            ring_0
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
            SND(ring_1 (adele_ring k)) P =
            ring_1
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
            SND(ring_neg (adele_ring k) x) P =
            ring_neg
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (SND x P) /\
            SND(ring_add (adele_ring k) x y) P =
            ring_add
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (SND x P) (SND y P) /\
            SND(ring_sub (adele_ring k) x y) P =
            ring_sub
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (SND x P) (SND y P) /\
            SND(ring_mul (adele_ring k) x y) P =
            ring_mul
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (SND x P) (SND y P)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REWRITE_TAC[adele_ring; PROD_RING; ring_sub] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION_DEFINED; IN_ELIM_THM]);;

let ADIC_COMPLETION_ABS_POS = prove
 (`!(r:A ring) P x. &0 <= adic_completion_abs r P x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adic_completion_abs] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
  MATCH_MP_TAC REAL_ZPOW_LE THEN REWRITE_TAC[REAL_POS]);;

let ADIC_COMPLETION_ABS_NEG = prove
 (`!(r:A ring) P x.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> adic_completion_abs r P
             (ring_neg (fraction_ring(adic_completion_ring r P)) x) =
            adic_completion_abs r P x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[field_of_fractions; ring_monomorphism] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[adic_completion_abs; RING_NEG_EQ_0; DEDEKIND_VALUATION_NEG]);;

let ADIC_COMPLETION_ABS_SUB_LE =
  let zpow_max = prove
   (`!(N:real) (vx:int) vy vs.
          &1 <= N /\ (vx <= vs \/ vy <= vs)
          ==> N zpow --vs <= max (N zpow --vx) (N zpow --vy)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= b \/ a <= c ==> a <= max b c`) THENL
     [DISJ1_TAC; DISJ2_TAC] THEN
    MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_REWRITE_TAC[INT_LE_NEG2]) in
  prove
   (`!(r:A ring) P x y.
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~(ideal_norm r P = 0) /\
          x IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          y IN ring_carrier(fraction_ring(adic_completion_ring r P))
          ==> adic_completion_abs r P
               (ring_sub (fraction_ring(adic_completion_ring r P)) x y) <=
              max (adic_completion_abs r P x) (adic_completion_abs r P y)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_monomorphism] o
      GEN_REWRITE_RULE I [field_of_fractions]) THEN
    ASM_CASES_TAC
     `x = ring_0(fraction_ring(adic_completion_ring r (P:A->bool)))` THENL
     [ASM_SIMP_TAC[RING_SUB_LZERO; ADIC_COMPLETION_ABS_NEG;
                   ADIC_COMPLETION_ABS_0] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC
     `y = ring_0(fraction_ring(adic_completion_ring r (P:A->bool)))` THENL
     [ASM_SIMP_TAC[RING_SUB_RZERO; ADIC_COMPLETION_ABS_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC
     `ring_sub (fraction_ring(adic_completion_ring r (P:A->bool))) x y =
      ring_0(fraction_ring(adic_completion_ring r P))` THENL
     [ASM_REWRITE_TAC[ADIC_COMPLETION_ABS_0] THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
                     `x:(num->A->bool)#(num->A->bool)->bool`]
                         ADIC_COMPLETION_ABS_POS) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_NONZERO] THEN
    MATCH_MP_TAC zpow_max THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (r:A ring) (P:A->bool)`;
      `fraction_ring(adic_completion_ring (r:A ring) (P:A->bool))`;
      `ring_fractionate (adic_completion_ring (r:A ring) (P:A->bool))
        {z | ring_regular (adic_completion_ring r P) z}`;
      `ideal_generated (adic_completion_ring (r:A ring) (P:A->bool))
        (IMAGE (adic_completion_ring_map r P) P)`;
      `x:(num->A->bool)#(num->A->bool)->bool`;
      `ring_neg (fraction_ring(adic_completion_ring (r:A ring) (P:A->bool)))
        (y:(num->A->bool)#(num->A->bool)->bool)`]
     DEDEKIND_VALUATION_ADD) THEN
    ASM_SIMP_TAC[RING_NEG; GSYM ring_sub; DEDEKIND_VALUATION_NEG; INT_MIN_LE]);;

let ADIC_COMPLETION_ABS_FINITE_ADELE_LE_1 =
  let zpow_le_1 = prove
   (`!(N:real) (v:int). &1 <= N /\ &0 <= v ==> N zpow --v <= &1`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(N:real) zpow &0` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 <= (v:int)` THEN INT_ARITH_TAC;
      REWRITE_TAC[REAL_ZPOW_0; REAL_LE_REFL]]) in
  prove
   (`!(r:A ring) P (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~(ideal_norm r P = 0) /\ a IN ring_carrier(finite_adele_ring r) /\
          a P IN IMAGE (ring_fractionate (adic_completion_ring r P)
                         {z | ring_regular (adic_completion_ring r P) z})
                       (ring_carrier(adic_completion_ring r P))
          ==> adic_completion_abs r P (a P) <= &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
                   `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_VALUATION_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
      ring_0(fraction_ring(adic_completion_ring r P))` THENL
     [ASM_REWRITE_TAC[ADIC_COMPLETION_ABS_0] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[ADIC_COMPLETION_ABS_FINITE_ADELE] THEN DISCH_TAC THEN
      MATCH_MP_TAC zpow_le_1 THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`]]);;

let ADIC_LOCAL_HEIGHT_MAT2_EQ_1 =
  let max_eq_1 = prove
   (`!a b c d:real.
          &0 <= a /\ a <= &1 /\ &0 <= b /\ b <= &1 /\
          &0 <= c /\ c <= &1 /\ &0 <= d /\ d <= &1 /\
          &1 <= max (a * d) (b * c)
          ==> max c d = &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:real`; `&1:real`; `d:real`] REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`b:real`; `&1:real`; `c:real`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC) in
  prove
   (`!(r:A ring) P a b c d.
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~(ideal_norm r P = 0) /\
          a IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          b IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          c IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          d IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          adic_completion_abs r P a <= &1 /\ adic_completion_abs r P b <= &1 /\
          adic_completion_abs r P c <= &1 /\ adic_completion_abs r P d <= &1 /\
          adic_completion_abs r P
           (ring_sub (fraction_ring(adic_completion_ring r P))
             (ring_mul (fraction_ring(adic_completion_ring r P)) a d)
             (ring_mul (fraction_ring(adic_completion_ring r P)) b c)) = &1
          ==> adic_local_height r P (ring_mat2 a b c d) = &1`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADIC_LOCAL_HEIGHT_MAT2] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `P:A->bool`;
      `ring_mul (fraction_ring(adic_completion_ring (r:A ring) P)) a d`;
      `ring_mul (fraction_ring(adic_completion_ring (r:A ring) P)) b c`]
     ADIC_COMPLETION_ABS_SUB_LE) THEN
    ASM_SIMP_TAC[RING_MUL; ADIC_COMPLETION_ABS_MUL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `max (adic_completion_abs (r:A ring) P c) (adic_completion_abs r P d) =
      &1`
    SUBST1_TAC THENL
     [MATCH_MP_TAC max_eq_1 THEN
      MAP_EVERY EXISTS_TAC
       [`adic_completion_abs (r:A ring) P a`;
        `adic_completion_abs (r:A ring) P b`] THEN
      ASM_REWRITE_TAC[ADIC_COMPLETION_ABS_POS];
      REWRITE_TAC[REAL_POW_ONE; REAL_DIV_1]]);;

let ADELE_RING_UNIT_SND = prove
 (`!(k:A ring)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        ring_unit (adele_ring k) x
        ==> ring_unit (finite_adele_ring(ring_of_integers k)) (SND x)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
  SIMP_TAC[FST; SND]);;

let ADELE_RING_CARRIER_SND = prove
 (`!(k:A ring)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        x IN ring_carrier(adele_ring k)
        ==> SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
  SIMP_TAC[FST; SND]);;

let NUMBER_FIELD_PRIME_IDEAL_NORM_NZ = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0(ring_of_integers k)})
        ==> ~(ideal_norm (ring_of_integers k) P = 0)`,
  REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN ARITH_TAC);;

let IDELE_SND_COMPONENT_NONZERO = prove
 (`!(k:A ring)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P.
        number_field k /\ ring_unit (adele_ring k) x /\
        prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0(ring_of_integers k)})
        ==> ~(SND x P =
              ring_0(fraction_ring
                      (adic_completion_ring (ring_of_integers k) P)))`,
  REWRITE_TAC[RING_OF_INTEGERS] THEN MESON_TAC[IDELE_COMPONENT_NONZERO]);;

let ADIC_LOCAL_HEIGHT_MAT2_LMUL = prove
 (`!(r:A ring) P t x y z w.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ~(ideal_norm r P = 0) /\
        t IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        x IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        y IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        z IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        w IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> adic_local_height r P
             (ring_mat2
               (ring_mul (fraction_ring(adic_completion_ring r P)) t x)
               (ring_mul (fraction_ring(adic_completion_ring r P)) t y)
               z w) =
            adic_completion_abs r P t *
            adic_local_height r P (ring_mat2 x y z w)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADIC_LOCAL_HEIGHT_MAT2; RING_MUL] THEN
  ASM_SIMP_TAC[RING_RULE
   `ring_sub (r:B ring) (ring_mul r (ring_mul r t x) w)
                        (ring_mul r (ring_mul r t y) z) =
    ring_mul r t (ring_sub r (ring_mul r x w) (ring_mul r y z))`] THEN
  SUBGOAL_THEN
   `ring_sub (fraction_ring(adic_completion_ring r P))
     (ring_mul (fraction_ring(adic_completion_ring r P)) x w)
     (ring_mul (fraction_ring(adic_completion_ring r (P:A->bool))) y z) IN
    ring_carrier(fraction_ring(adic_completion_ring r P))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ABS_MUL] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

let FINITE_ADELE_LOCAL_HEIGHT_FINITE = prove
 (`!(r:A ring) a b c d u.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> ~(ideal_norm r P = 0)) /\
        a IN ring_carrier(finite_adele_ring r) /\
        b IN ring_carrier(finite_adele_ring r) /\
        c IN ring_carrier(finite_adele_ring r) /\
        d IN ring_carrier(finite_adele_ring r) /\
        ring_unit (finite_adele_ring r) u /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> ring_sub (fraction_ring(adic_completion_ring r P))
                  (ring_mul (fraction_ring(adic_completion_ring r P))
                    (a P) (d P))
                  (ring_mul (fraction_ring(adic_completion_ring r P))
                    (b P) (c P)) =
                 u P)
        ==> FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                        ~(adic_local_height r P
                           (ring_mat2 (a P) (b P) (c P) (d P)) = &1)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_ADELE_VALUATION_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> MP_TAC(CONJUNCT2(REWRITE_RULE
      [FINITE_ADELE_RING; IN_ELIM_THM] (ASSUME t))))
   [`(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
     ring_carrier(finite_adele_ring r)`;
    `(b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
     ring_carrier(finite_adele_ring r)`;
    `(c:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
     ring_carrier(finite_adele_ring r)`;
    `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
     ring_carrier(finite_adele_ring r)`] THEN
  REWRITE_TAC[IMP_IMP; GSYM FINITE_UNION] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; GSYM DISJ_ASSOC] THEN
  X_GEN_TAC `P:A->bool` THEN
  ASM_CASES_TAC `prime_ideal (r:A ring) P` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `P = {ring_0(r:A ring)}` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(p1 /\ p2 /\ p3 /\ p4 /\ p5 ==> q)
    ==> ~q ==> ~p1 \/ ~p2 \/ ~p3 \/ ~p4 \/ ~p5`) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(ideal_norm (r:A ring) P = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ADIC_LOCAL_HEIGHT_MAT2_EQ_1 THEN
  ASM_SIMP_TAC[FINITE_ADELE_COMPONENT_IN_CARRIER;
               ADIC_COMPLETION_ABS_FINITE_ADELE_LE_1] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ABS_FINITE_ADELE;
               FINITE_IDELE_COMPONENT_NONZERO; INT_NEG_0; REAL_ZPOW_0]);;

let ADELIC_HEIGHT_ADIC_LOCAL_FINITE = prove
 (`!(k:A ring)
    (h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\
        h IN group_carrier(general_linear_group(adele_ring k))
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0(ring_of_integers k)}) /\
                        ~(adic_local_height (ring_of_integers k) P
                           (lambda i j. SND(h$i$j) P) = &1)}`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
              MATRIX_LAMBDA_SND_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`q11:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `q12:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `q21:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `q22:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN MATCH_MP_TAC FINITE_ADELE_LOCAL_HEIGHT_FINITE THEN
  EXISTS_TAC
   `SND(ring_sub (adele_ring k)
         (ring_mul (adele_ring k) q11 q22)
         (ring_mul (adele_ring (k:A ring)) q12 q21))` THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; NUMBER_FIELD_PRIME_IDEAL_NORM_NZ;
               ADELE_RING_CARRIER_SND;
               ADELE_RING_UNIT_SND; ADELE_RING_SND_COMPONENTS; ETA_AX]);;

let ADELE_RING_SND_IN_CARRIER = prove
 (`!(k:A ring)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P.
        x IN ring_carrier(adele_ring k) /\
        prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0(ring_of_integers k)})
        ==> SND x P IN
            ring_carrier(fraction_ring
                          (adic_completion_ring (ring_of_integers k) P))`,
 (REPEAT STRIP_TAC) THEN
 (MATCH_MP_TAC FINITE_ADELE_COMPONENT_IN_CARRIER) THEN
 (ASM_REWRITE_TAC[ETA_AX]) THEN
 (MATCH_MP_TAC ADELE_RING_CARRIER_SND) THEN
 (ASM_REWRITE_TAC[]));;

let ADELIC_HEIGHT_DIAG_ONE_MUL =
  let mul4 = prove
   (`!(x1:real) (x2:real) (y1:real) (y2:real) (a1:real) (b1:real).
          x1 = a1 * x2 /\ y1 = b1 * y2
          ==> x1 * y1 = (a1 * b1) * (x2 * y2)`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_AC]) in
  let cx_lmul = COMPLEX_RING
   `!(x:complex) (p:complex) (q:complex) (y:complex) (z:complex).
          (x * p) * q - (x * y) * z = x * (p * q - y * z)` in
  prove
   (`!(k:A ring) (a:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
       (h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          number_field k /\ ring_unit (adele_ring k) a /\
          h IN group_carrier(general_linear_group(adele_ring k))
          ==> adelic_height k
               (ring_matrix_mul (adele_ring k)
                 (ring_mat2 a (ring_0(adele_ring k)) (ring_0(adele_ring k))
                            (ring_1(adele_ring k))) h) =
              (idele_norm k a:real) * adelic_height k h`,
   (GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`q11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q12:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q21:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q22:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    STRIP_TAC) THEN
   (SUBGOAL_THEN `(a:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
                  ring_carrier(adele_ring k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC]) THEN
   (ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL;
                 RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LZERO;
                 RING_ADD_RZERO]) THEN
   (REWRITE_TAC[adelic_height; MATRIX_LAMBDA_FST_MAT2; MATRIX_LAMBDA_SND_MAT2;
                RING_MAT2_COMPONENT; idele_norm]) THEN
   (MATCH_MP_TAC mul4 THEN CONJ_TAC THENL
     [REWRITE_TAC[infinite_idele_norm] THEN
      ASM_SIMP_TAC[GSYM PRODUCT_MUL; FINITE_COMPLEX_EMBEDDINGS] THEN
      MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `s:A->complex` THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[ADELE_RING_FST_COMPONENTS; ARCH_LOCAL_HEIGHT_MAT2] THEN
      REWRITE_TAC[cx_lmul; COMPLEX_NORM_MUL; real_div; REAL_MUL_ASSOC];
      ALL_TAC]) THEN
   (REWRITE_TAC[GSYM FINITE_IDELE_NORM_ALL_PRIMES] THEN
    W(fun (asl,w) ->
      let pf,pg = dest_binop `( * ):real->real->real` (rand w) in
      MP_TAC(ISPECL [rand pf; rand pg; rand(rator pf)] PRODUCT_MUL_GEN)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`ring_of_integers(k:A ring)`;
          `SND(a:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
          FINITE_ADELE_VALUATION_FINITE) THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; ADELE_RING_UNIT_SND] THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
        REWRITE_TAC[TAUT `(p /\ q) /\ ~r ==> p /\ q /\ ~s <=>
                          p /\ q /\ s ==> r`] THEN
        SIMP_TAC[INT_NEG_0; REAL_ZPOW_0];
        MP_TAC(ISPECL [`k:A ring`;
          `ring_mat2 (q11:((A->complex)->complex)#
                          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                     q12 q21 q22`] ADELIC_HEIGHT_ADIC_LOCAL_FINITE) THEN
        ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; MATRIX_LAMBDA_SND_MAT2;
                        RING_MAT2_COMPONENT; GSYM CONJ_ASSOC] THEN
        DISCH_THEN ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM)]) THEN
   (MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
   (MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t;
                                       `P:A->bool`] ADELE_RING_SND_IN_CARRIER))
     [`a:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q12:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q21:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q22:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `P:A->bool`] NUMBER_FIELD_PRIME_IDEAL_NORM_NZ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
   (ASM_SIMP_TAC[ADELE_RING_SND_COMPONENTS; ADIC_LOCAL_HEIGHT_MAT2_LMUL;
                 DEDEKIND_RING_OF_INTEGERS] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC ADIC_COMPLETION_ABS_FINITE_ADELE THEN
    ASM_SIMP_TAC[IDELE_SND_COMPONENT_NONZERO]));;

let ADELE_RING_UNIT_FST = prove
 (`!(k:A ring)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        ring_unit (adele_ring k) x
        ==> ring_unit (infinite_adele_ring k) (FST x)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
  SIMP_TAC[FST; SND]);;

let IDELE_FST_COMPONENT_NONZERO = prove
 (`!(k:A ring)
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) s.
        ring_unit (adele_ring k) x /\ s IN complex_embeddings k
        ==> ~(FST x s = Cx(&0))`,
  MESON_TAC[ADELE_RING_UNIT_FST; RING_UNIT_INFINITE_ADELE_RING]);;

(* ------------------------------------------------------------------------- *)
(* At a real embedding s, if a, b, z are ideles with finite parts 1, a and b *)
(* agree off s, b(s) = 1, a(s) = e * u (e = +/-1, u > 0), z = 1 off s and    *)
(* z(s) =                                                                    *)
(* sqrt u, then diag(a,1) = diag(b,1) * L * z, where L is the lift at s of   *)
(* the real matrix diag(e sqrt u, 1 / sqrt u) (the identity off s), and the  *)
(* archimedean matrix of diag(b,1) at s is the identity.                     *)
(* ------------------------------------------------------------------------- *)

let ADIC_LOCAL_HEIGHT_MAT2_UPPER_SCALAR =
  let max_lmul = prove
   (`!n c d:real. &0 < n ==> max (n * c) (n * d) = n * max c d`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[real_max] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN COND_CASES_TAC THEN REWRITE_TAC[]) in
  let ratio_adic = prove
   (`!n x m:real. ~(n = &0) ==> ((n * n) * x) / (n * m) pow 2 = x / m pow 2`,
    REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD) in
  prove
   (`!(r:A ring) P t y a b c d.
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~(ideal_norm r P = 0) /\
          t IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          y IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          a IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          b IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          c IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          d IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          ~(t = ring_0(fraction_ring(adic_completion_ring r P)))
          ==> adic_local_height r P
               (ring_mat2
                 (ring_add (fraction_ring(adic_completion_ring r P))
                   (ring_mul (fraction_ring(adic_completion_ring r P)) t a)
                   (ring_mul (fraction_ring(adic_completion_ring r P)) y c))
                 (ring_add (fraction_ring(adic_completion_ring r P))
                   (ring_mul (fraction_ring(adic_completion_ring r P)) t b)
                   (ring_mul (fraction_ring(adic_completion_ring r P)) y d))
                 (ring_mul (fraction_ring(adic_completion_ring r P)) t c)
                 (ring_mul (fraction_ring(adic_completion_ring r P)) t d)) =
              adic_local_height r P (ring_mat2 a b c d)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ADIC_LOCAL_HEIGHT_MAT2; RING_MUL; RING_ADD] THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_sub (r:B ring)
       (ring_mul r (ring_add r (ring_mul r t a) (ring_mul r y c))
                   (ring_mul r t d))
       (ring_mul r (ring_add r (ring_mul r t b) (ring_mul r y d))
                   (ring_mul r t c)) =
      ring_mul r (ring_mul r t t) (ring_sub r (ring_mul r a d) (ring_mul r b
                                                                c))`]
    THEN
    SUBGOAL_THEN
     `ring_sub (fraction_ring(adic_completion_ring r P))
       (ring_mul (fraction_ring(adic_completion_ring r P)) a d)
       (ring_mul (fraction_ring(adic_completion_ring (r:A ring) P)) b c) IN
      ring_carrier(fraction_ring(adic_completion_ring r P))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_MUL; RING_MUL] THEN
    SUBGOAL_THEN `&0 < adic_completion_abs (r:A ring) P t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ADIC_COMPLETION_ABS_NONZERO] THEN
      MATCH_MP_TAC REAL_ZPOW_LT THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[max_lmul] THEN MATCH_MP_TAC ratio_adic THEN
    ASM_REAL_ARITH_TAC);;

let ADELIC_HEIGHT_UPPER_SCALAR_MUL =
  let div_cancel = prove
   (`!m x e:real. ~(m = &0) ==> (m * x) / (m * e) = x / e`,
    REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD) in
  let ratio_arch = prove
   (`!n x c d:real.
          ~(n = &0)
          ==> ((n * n) * x) / ((n * c) pow 2 + (n * d) pow 2) =
              x / (c pow 2 + d pow 2)`,
   (REPEAT STRIP_TAC) THEN
   (REWRITE_TAC[REAL_POW_MUL; GSYM REAL_ADD_LDISTRIB; REAL_POW_2]) THEN
   (MATCH_MP_TAC div_cancel) THEN
   (ASM_REWRITE_TAC[REAL_ENTIRE])) in
  let arch_upper = prove
   (`!z y a b c d:complex.
          ~(z = Cx(&0))
          ==> norm((z * a + y * c) * (z * d) - (z * b + y * d) * (z * c)) /
              (norm(z * c) pow 2 + norm(z * d) pow 2) =
              norm(a * d - b * c) / (norm c pow 2 + norm d pow 2)`,
   (REPEAT STRIP_TAC) THEN
   (SUBGOAL_THEN
     `((z:complex) * (a:complex) + (y:complex) * (c:complex)) *
      (z * (d:complex)) - (z * (b:complex) + y * d) * (z * c) =
      (z * z) * (a * d - b * c)` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC]) THEN
   (REWRITE_TAC[COMPLEX_NORM_MUL]) THEN
   (MATCH_MP_TAC ratio_arch) THEN
   (ASM_REWRITE_TAC[COMPLEX_NORM_ZERO])) in
  prove
   (`!(k:A ring)
      (z:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (y:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          number_field k /\ ring_unit (adele_ring k) z /\
          y IN ring_carrier(adele_ring k) /\ ring_matrix (adele_ring k) h
          ==> adelic_height k
               (ring_matrix_mul (adele_ring k)
                 (ring_mat2 z y (ring_0(adele_ring k)) z) h) =
              adelic_height k h`,
   (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`q11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q12:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q21:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q22:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    STRIP_TAC) THEN
   (SUBGOAL_THEN `(z:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
                  ring_carrier(adele_ring k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC]) THEN
   (ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL;
                 RING_MUL_LZERO; RING_ADD_LZERO]) THEN
   (REWRITE_TAC[adelic_height; MATRIX_LAMBDA_FST_MAT2; MATRIX_LAMBDA_SND_MAT2;
                RING_MAT2_COMPONENT]) THEN
   (BINOP_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `s:A->complex` THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[ADELE_RING_FST_COMPONENTS; ARCH_LOCAL_HEIGHT_MAT2] THEN
      MATCH_MP_TAC arch_upper THEN ASM_MESON_TAC[IDELE_FST_COMPONENT_NONZERO];
      ALL_TAC]) THEN
   (MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
   (MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t;
                                       `P:A->bool`] ADELE_RING_SND_IN_CARRIER))
     [`z:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `y:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q12:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q21:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `q22:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `P:A->bool`] NUMBER_FIELD_PRIME_IDEAL_NORM_NZ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
   (ASM_SIMP_TAC[ADELE_RING_SND_COMPONENTS; RING_MUL; RING_ADD] THEN
    MATCH_MP_TAC ADIC_LOCAL_HEIGHT_MAT2_UPPER_SCALAR THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; IDELE_SND_COMPONENT_NONZERO]));;

let ADELIC_HEIGHT_GLOBAL_POINTS_MUL_LOWER_ZERO = prove
 (`!(k:A ring) (c:A^2^2)
     (h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\
        c IN group_carrier(general_linear_group k) /\ c$2$1 = ring_0 k /\
        h IN group_carrier(general_linear_group(adele_ring k))
        ==> adelic_height k
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k) c) h) =
            adelic_height k h`,
 (GEN_TAC THEN ONCE_REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`c11:A`; `c12:A`; `c21:A`; `c22:A`] THEN
  X_GEN_TAC `h:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  STRIP_TAC) THEN
 (UNDISCH_THEN `c21:A = ring_0 k` SUBST_ALL_TAC) THEN
 (SUBGOAL_THEN `ring_unit k (c11:A) /\ ring_unit k (c22:A)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit k (ring_sub k (ring_mul k (c11:A) c22)
                                         (ring_mul k c12 (ring_0 k)))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL_EQ];
    ALL_TAC]) THEN
 (SUBGOAL_THEN `ring_mul k (ring_inv k c22) (c11:A) IN ring_carrier k /\
                ring_unit k (ring_mul k (ring_inv k c22) (c11:A))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV; RING_UNIT_MUL; RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_ADELE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k
                      ==> adele_map k x IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0)) THEN
 (SUBGOAL_THEN
   `ring_mul (adele_ring k) (adele_map k c22)
      (adele_map k (ring_mul k (ring_inv k c22) c11)) =
    adele_map k (c11:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `adele_ring(k:A ring)`; `adele_map(k:A ring)`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`c22:A`; `ring_mul k (ring_inv k c22) (c11:A)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_RINV; RING_MUL_LID];
    ALL_TAC]) THEN
 (SUBGOAL_THEN
   `ring_matrix_map (adele_map k) (ring_mat2 (c11:A) c12 (ring_0 k) c22) =
    ring_matrix_mul (adele_ring k)
     (ring_mat2 (adele_map k c22) (adele_map k c12)
                (ring_0(adele_ring k)) (adele_map k c22))
     (ring_mat2 (adele_map k (ring_mul k (ring_inv k c22) c11))
                (ring_0(adele_ring k)) (ring_0(adele_ring k))
                (ring_1(adele_ring k)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL;
                 RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID;
                 RING_ADD_RZERO; RING_ADD_LZERO; RING_MAT2_EQ];
    ALL_TAC]) THEN
 (SUBGOAL_THEN `ring_matrix (adele_ring k)
                 (h:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(h:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
                 group_carrier(general_linear_group(adele_ring k))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let m = lhand(rand(lhand w)) in
    MP_TAC(ISPECL [`adele_ring(k:A ring)`; lhand m; rand m;
                   rand(rand(lhand w))] RING_MATRIX_MUL_ASSOC)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM)) THEN
 (W(fun (asl,w) ->
    let m = rand(rand(lhand w)) in
    MP_TAC(ISPECL [`k:A ring`; `adele_map k (c22:A)`; `adele_map k (c12:A)`;
                   m] ADELIC_HEIGHT_UPPER_SCALAR_MUL)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP; RING_MATRIX_MUL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC) THEN
 (W(fun (asl,w) ->
    MP_TAC(ISPECL [`k:A ring`;
      `adele_map k (ring_mul k (ring_inv k c22) (c11:A))`; rand(rand w)]
      ADELIC_HEIGHT_DIAG_ONE_MUL)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC) THEN
 (MP_TAC(ISPECL [`k:A ring`; `ring_mul k (ring_inv k c22) (c11:A)`]
    IDELE_NORM_ADELE_MAP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_LID]));;

let ADELIC_HEIGHT_GLOBAL_POINTS_MUL_BOREL = prove
 (`!(k:A ring) (c:A^2^2)
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\
        c IN {x | x IN group_carrier(general_linear_group k) /\
                  x$2$1 = ring_0 k} /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> adelic_height k
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k) c) g) =
            adelic_height k g`,
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ADELIC_HEIGHT_GLOBAL_POINTS_MUL_LOWER_ZERO THEN
  ASM_REWRITE_TAC[]);;

let ARCH_LOCAL_HEIGHT_MAT2_ISOMETRY_RMUL = prove
 (`!a b c d p q u v:complex.
        complex_row_isometry (ring_mat2 p q u v)
        ==> norm((a * p + b * u) * (c * q + d * v) -
                 (a * q + b * v) * (c * p + d * u)) /
            (norm(c * p + d * u) pow 2 + norm(c * q + d * v) pow 2) =
            norm(a * d - b * c) / (norm c pow 2 + norm d pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `((a:complex) * (p:complex) + (b:complex) * (u:complex)) *
    ((c:complex) * (q:complex) + (d:complex) * (v:complex)) -
    (a * q + b * v) * (c * p + d * u) =
    (a * d - b * c) * (p * v - q * u)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_RID]);;

let ADIC_COMPLETION_ABS_ADD_LE = prove
 (`!(r:A ring) P x y.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ~(ideal_norm r P = 0) /\
        x IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        y IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> adic_completion_abs r P
             (ring_add (fraction_ring(adic_completion_ring r P)) x y) <=
            max (adic_completion_abs r P x) (adic_completion_abs r P y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
    `x:(num->A->bool)#(num->A->bool)->bool`;
    `ring_neg (fraction_ring(adic_completion_ring (r:A ring) P))
              (y:(num->A->bool)#(num->A->bool)->bool)`]
                  ADIC_COMPLETION_ABS_SUB_LE) THEN
  ASM_SIMP_TAC[RING_NEG; ADIC_COMPLETION_ABS_NEG; ring_sub; RING_NEG_NEG]);;

let ULTRAMETRIC_MAT2_RMUL_DET_ROW =
  let maxle = REAL_ARITH `(x:real) <= c /\ y <= d ==> max x y <= max c d` in
  let maxle2 = REAL_ARITH `(x:real) <= d /\ y <= c ==> max x y <= max c d` in
  prove
   (`!(R:B ring) (f:B->real) a b c d p q u v.
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                 ==> f(ring_mul R x y) = f x * f y) /\
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                 ==> f(ring_add R x y) <= max (f x) (f y)) /\
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                 ==> f(ring_sub R x y) <= max (f x) (f y)) /\
          (!x. &0 <= f x) /\
          a IN ring_carrier R /\ b IN ring_carrier R /\
          c IN ring_carrier R /\ d IN ring_carrier R /\
          p IN ring_carrier R /\ q IN ring_carrier R /\
          u IN ring_carrier R /\ v IN ring_carrier R /\
          f p <= &1 /\ f q <= &1 /\ f u <= &1 /\ f v <= &1 /\
          f(ring_sub R (ring_mul R p v) (ring_mul R q u)) = &1
          ==> f(ring_sub R
                 (ring_mul R (ring_add R (ring_mul R a p) (ring_mul R b u))
                             (ring_add R (ring_mul R c q) (ring_mul R d v)))
                 (ring_mul R (ring_add R (ring_mul R a q) (ring_mul R b v))
                             (ring_add R (ring_mul R c p) (ring_mul R d u)))) =
              f(ring_sub R (ring_mul R a d) (ring_mul R b c)) /\
              max (f(ring_add R (ring_mul R c p) (ring_mul R d u)))
                  (f(ring_add R (ring_mul R c q) (ring_mul R d v))) =
              max (f c) (f d)`,
   (REPEAT GEN_TAC THEN STRIP_TAC) THEN
   (SUBGOAL_THEN
     `ring_sub R (ring_mul R a d) (ring_mul R b c) IN ring_carrier R /\
      ring_sub R (ring_mul R p v) (ring_mul R q u) IN ring_carrier (R:B ring) /\
      ring_add R (ring_mul R c p) (ring_mul R d u) IN ring_carrier R /\
      ring_add R (ring_mul R c q) (ring_mul R d v) IN ring_carrier R`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL];
                            ALL_TAC]) THEN
   (SUBGOAL_THEN
     `!x y. x IN ring_carrier R /\ y IN ring_carrier (R:B ring) /\ f y <= &1
            ==> f(ring_mul R x y) <= (f:B->real) x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
   ((* -- det *)
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_MUL_RID; RING_RULE
       `ring_sub (R:B ring)
         (ring_mul R (ring_add R (ring_mul R a p) (ring_mul R b u))
                     (ring_add R (ring_mul R c q) (ring_mul R d v)))
         (ring_mul R (ring_add R (ring_mul R a q) (ring_mul R b v))
                     (ring_add R (ring_mul R c p) (ring_mul R d u))) =
        ring_mul R (ring_sub R (ring_mul R a d) (ring_mul R b c))
                   (ring_sub R (ring_mul R p v) (ring_mul R q u))`];
      ALL_TAC]) THEN
   ((* -- four bounds, then max *)
    SUBGOAL_THEN
     `f(ring_add R (ring_mul R c p) (ring_mul R d u)) <= max (f c) (f d) /\
      f(ring_add R (ring_mul R c q) (ring_mul R d v)) <= max (f c) (f (d:B)) /\
      (f:B->real) c <=
      max (f(ring_add R (ring_mul R c p) (ring_mul R d u)))
          (f(ring_add R (ring_mul R c q) (ring_mul R d v))) /\
      f d <=
      max (f(ring_add R (ring_mul R c p) (ring_mul R d u)))
          (f(ring_add (R:B ring) (ring_mul R c q) (ring_mul R d v)))`
    MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC]) THEN
   ((* -- M1 *)
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `max (f(ring_mul (R:B ring) c p)) ((f:B->real)(ring_mul R d
                                                                u))`
      THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC maxle THEN ASM_SIMP_TAC[]];
      ALL_TAC]) THEN
   ((* -- M2 *)
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `max (f(ring_mul (R:B ring) c q)) ((f:B->real)(ring_mul R d
                                                                v))`
      THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC maxle THEN ASM_SIMP_TAC[]];
      ALL_TAC]) THEN
   ((* -- M3 *)
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `(f:B->real)(ring_sub (R:B ring)
          (ring_mul R (ring_add R (ring_mul R c p) (ring_mul R d u)) v)
          (ring_mul R (ring_add R (ring_mul R c q) (ring_mul R d v)) u))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_MUL_RID; REAL_LE_REFL; RING_RULE
         `ring_sub (R:B ring)
           (ring_mul R (ring_add R (ring_mul R c p) (ring_mul R d u)) v)
           (ring_mul R (ring_add R (ring_mul R c q) (ring_mul R d v)) u) =
          ring_mul R c (ring_sub R (ring_mul R p v) (ring_mul R q u))`];
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         `max (f(ring_mul (R:B ring)
                  (ring_add R (ring_mul R c p) (ring_mul R d u)) v))
              ((f:B->real)(ring_mul R
                  (ring_add R (ring_mul R c q) (ring_mul R d v)) u))` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_MUL];
          MATCH_MP_TAC maxle THEN ASM_SIMP_TAC[]]];
      ALL_TAC]) THEN
   ((* -- M4 *)
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `(f:B->real)(ring_sub (R:B ring)
        (ring_mul R (ring_add R (ring_mul R c q) (ring_mul R d v)) p)
        (ring_mul R (ring_add R (ring_mul R c p) (ring_mul R d u)) q))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_MUL_RID; REAL_LE_REFL; RING_RULE
       `ring_sub (R:B ring)
         (ring_mul R (ring_add R (ring_mul R c q) (ring_mul R d v)) p)
         (ring_mul R (ring_add R (ring_mul R c p) (ring_mul R d u)) q) =
        ring_mul R d (ring_sub R (ring_mul R p v) (ring_mul R q u))`];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `max (f(ring_mul (R:B ring)
                (ring_add R (ring_mul R c q) (ring_mul R d v)) p))
            ((f:B->real)(ring_mul R
                (ring_add R (ring_mul R c p) (ring_mul R d u)) q))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC maxle2 THEN ASM_SIMP_TAC[]]]));;

let ADIC_LOCAL_HEIGHT_MAT2_INTEGRAL_RMUL =
  let lin_in = prove
   (`!(R:B ring) x y z w.
          x IN ring_carrier R /\ y IN ring_carrier R /\
          z IN ring_carrier R /\ w IN ring_carrier R
          ==> ring_add R (ring_mul R x y) (ring_mul R z w) IN ring_carrier R`,
    SIMP_TAC[RING_ADD; RING_MUL]) in
  prove
   (`!(r:A ring) P a b c d p q u v.
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~(ideal_norm r P = 0) /\
          a IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          b IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          c IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          d IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          p IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          q IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          u IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          v IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          adic_completion_abs r P p <= &1 /\ adic_completion_abs r P q <= &1 /\
          adic_completion_abs r P u <= &1 /\ adic_completion_abs r P v <= &1 /\
          adic_completion_abs r P
           (ring_sub (fraction_ring(adic_completion_ring r P))
             (ring_mul (fraction_ring(adic_completion_ring r P)) p v)
             (ring_mul (fraction_ring(adic_completion_ring r P)) q u)) = &1
          ==> adic_local_height r P
               (ring_mat2
                 (ring_add (fraction_ring(adic_completion_ring r P))
                   (ring_mul (fraction_ring(adic_completion_ring r P)) a p)
                   (ring_mul (fraction_ring(adic_completion_ring r P)) b u))
                 (ring_add (fraction_ring(adic_completion_ring r P))
                   (ring_mul (fraction_ring(adic_completion_ring r P)) a q)
                   (ring_mul (fraction_ring(adic_completion_ring r P)) b v))
                 (ring_add (fraction_ring(adic_completion_ring r P))
                   (ring_mul (fraction_ring(adic_completion_ring r P)) c p)
                   (ring_mul (fraction_ring(adic_completion_ring r P)) d u))
                 (ring_add (fraction_ring(adic_completion_ring r P))
                   (ring_mul (fraction_ring(adic_completion_ring r P)) c q)
                   (ring_mul (fraction_ring(adic_completion_ring r P)) d v))) =
              adic_local_height r P (ring_mat2 a b c d)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL ([`fraction_ring(adic_completion_ring (r:A ring) P)`;
                    `adic_completion_abs (r:A ring) P`] @
                   [`a:(num->A->bool)#(num->A->bool)->bool`;
                    `b:(num->A->bool)#(num->A->bool)->bool`;
                    `c:(num->A->bool)#(num->A->bool)->bool`;
                    `d:(num->A->bool)#(num->A->bool)->bool`;
                    `p:(num->A->bool)#(num->A->bool)->bool`;
                    `q:(num->A->bool)#(num->A->bool)->bool`;
                    `u:(num->A->bool)#(num->A->bool)->bool`;
                    `v:(num->A->bool)#(num->A->bool)->bool`])
                        ULTRAMETRIC_MAT2_RMUL_DET_ROW) THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_ABS_MUL; ADIC_COMPLETION_ABS_ADD_LE;
                 ADIC_COMPLETION_ABS_SUB_LE;
                 ADIC_COMPLETION_ABS_POS] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[ADIC_LOCAL_HEIGHT_MAT2; lin_in]);;

let MATRIX_LAMBDA_SND_RING_MAT2 = prove
 (`!(a:E#D) b c d.
        (lambda i j. SND((ring_mat2 a b c d)$i$j)):D^2^2 =
        ring_mat2 (SND a) (SND b) (SND c) (SND d)`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
           RING_MAT2_COMPONENT]);;

let ADIC_COMPLETION_ABS_INTEGRAL_LE_1 = prove
 (`!(r:A ring) P x.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ~(ideal_norm r P = 0) /\ x IN ring_carrier(finite_adele_ring r) /\
        x IN integral_finite_adeles r
        ==> adic_completion_abs r P (x P) <= &1`,
  REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
    `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
        ADIC_COMPLETION_ABS_FINITE_ADELE_LE_1) THEN
  ASM_SIMP_TAC[]);;

let FINITE_ADELE_RING_EVAL = prove
 (`!(r:A ring) P x y.
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> ring_0 (finite_adele_ring r) P =
            ring_0 (fraction_ring(adic_completion_ring r P)) /\
            ring_1 (finite_adele_ring r) P =
            ring_1 (fraction_ring(adic_completion_ring r P)) /\
            ring_add (finite_adele_ring r) x y P =
            ring_add (fraction_ring(adic_completion_ring r P)) (x P) (y P) /\
            ring_mul (finite_adele_ring r) x y P =
            ring_mul (fraction_ring(adic_completion_ring r P)) (x P) (y P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FINITE_ADELE_RING] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM]);;

let ULTRAMETRIC_MAT2_DET_UNIT =
  let real_one = prove
   (`!x y:real. &0 <= x /\ x <= &1 /\ y <= &1 /\ x * y = &1 ==> x = &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`x:real`; `y:real`; `&1:real`] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC) in
  prove
   (`!(R:B ring) (f:B->real) x11 x12 x21 x22 w11 w12 w21 w22.
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                 ==> f(ring_mul R x y) = f x * f y) /\
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                 ==> f(ring_sub R x y) <= max (f x) (f y)) /\
          (!x. &0 <= f x) /\ f(ring_1 R) = &1 /\
          x11 IN ring_carrier R /\ x12 IN ring_carrier R /\
          x21 IN ring_carrier R /\ x22 IN ring_carrier R /\
          w11 IN ring_carrier R /\ w12 IN ring_carrier R /\
          w21 IN ring_carrier R /\ w22 IN ring_carrier R /\
          f x11 <= &1 /\ f x12 <= &1 /\ f x21 <= &1 /\ f x22 <= &1 /\
          f w11 <= &1 /\ f w12 <= &1 /\ f w21 <= &1 /\ f w22 <= &1 /\
          ring_add R (ring_mul R x11 w11) (ring_mul R x12 w21) = ring_1 R /\
          ring_add R (ring_mul R x11 w12) (ring_mul R x12 w22) = ring_0 R /\
          ring_add R (ring_mul R x21 w11) (ring_mul R x22 w21) = ring_0 R /\
          ring_add R (ring_mul R x21 w12) (ring_mul R x22 w22) = ring_1 R
          ==> f(ring_sub R (ring_mul R x11 x22) (ring_mul R x12 x21)) = &1`,
   (REPEAT GEN_TAC THEN STRIP_TAC) THEN
   (SUBGOAL_THEN
     `ring_sub R (ring_mul R x11 x22) (ring_mul R x12 x21) IN ring_carrier R /\
      ring_sub R (ring_mul R w11 w22) (ring_mul R w12 w21) IN
      ring_carrier (R:B ring)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC]) THEN
   (SUBGOAL_THEN
     `!x y z w. x IN ring_carrier R /\ y IN ring_carrier R /\
                z IN ring_carrier R /\ w IN ring_carrier (R:B ring) /\
                f x <= &1 /\ f y <= &1 /\ f z <= &1 /\ f w <= &1
                ==> (f:B->real)(ring_sub R (ring_mul R x y) (ring_mul R z w))
                    <= &1`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `max ((f:B->real)(ring_mul (R:B ring) x y)) (f(ring_mul R z w))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL];
        ASM_SIMP_TAC[REAL_MAX_LE] THEN CONJ_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]];
      ALL_TAC]) THEN
   (SUBGOAL_THEN
     `ring_mul R (ring_sub R (ring_mul R x11 x22) (ring_mul R x12 x21))
                 (ring_sub R (ring_mul R w11 w22) (ring_mul R w12 w21)) =
      ring_1 (R:B ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_RULE
       `ring_mul (R:B ring)
          (ring_sub R (ring_mul R x11 x22) (ring_mul R x12 x21))
          (ring_sub R (ring_mul R w11 w22) (ring_mul R w12 w21)) =
        ring_sub R
         (ring_mul R (ring_add R (ring_mul R x11 w11) (ring_mul R x12 w21))
                     (ring_add R (ring_mul R x21 w12) (ring_mul R x22 w22)))
         (ring_mul R (ring_add R (ring_mul R x11 w12) (ring_mul R x12 w22))
                     (ring_add R (ring_mul R x21 w11) (ring_mul R x22 w21)))`]
      THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO; RING_1;
                        RING_0];
      ALL_TAC]) THEN
   (FIRST_X_ASSUM(MP_TAC o AP_TERM `f:B->real`) THEN ASM_SIMP_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC real_one THEN
    EXISTS_TAC `(f:B->real)(ring_sub (R:B ring) (ring_mul R w11 w22)
                                                (ring_mul R w12 w21))` THEN
    ASM_SIMP_TAC[]));;

let FINITE_ADELE_MAT2_LOCAL_DET_ABS_1 = prove
 (`!(r:A ring) P x11 x12 x21 x22 w11 w12 w21 w22.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ~(ideal_norm r P = 0) /\
        x11 IN ring_carrier(finite_adele_ring r) /\
        x12 IN ring_carrier(finite_adele_ring r) /\
        x21 IN ring_carrier(finite_adele_ring r) /\
        x22 IN ring_carrier(finite_adele_ring r) /\
        w11 IN ring_carrier(finite_adele_ring r) /\
        w12 IN ring_carrier(finite_adele_ring r) /\
        w21 IN ring_carrier(finite_adele_ring r) /\
        w22 IN ring_carrier(finite_adele_ring r) /\
        x11 IN integral_finite_adeles r /\ x12 IN integral_finite_adeles r /\
        x21 IN integral_finite_adeles r /\ x22 IN integral_finite_adeles r /\
        w11 IN integral_finite_adeles r /\ w12 IN integral_finite_adeles r /\
        w21 IN integral_finite_adeles r /\ w22 IN integral_finite_adeles r /\
        ring_add (finite_adele_ring r) (ring_mul (finite_adele_ring r) x11 w11)
          (ring_mul (finite_adele_ring r) x12 w21) =
        ring_1 (finite_adele_ring r) /\
        ring_add (finite_adele_ring r) (ring_mul (finite_adele_ring r) x11 w12)
          (ring_mul (finite_adele_ring r) x12 w22) =
        ring_0 (finite_adele_ring r) /\
        ring_add (finite_adele_ring r) (ring_mul (finite_adele_ring r) x21 w11)
          (ring_mul (finite_adele_ring r) x22 w21) =
        ring_0 (finite_adele_ring r) /\
        ring_add (finite_adele_ring r) (ring_mul (finite_adele_ring r) x21 w12)
          (ring_mul (finite_adele_ring r) x22 w22) =
        ring_1 (finite_adele_ring r)
        ==> adic_completion_abs r P
             (ring_sub (fraction_ring(adic_completion_ring r P))
               (ring_mul (fraction_ring(adic_completion_ring r P))
                 (x11 P) (x22 P))
               (ring_mul (fraction_ring(adic_completion_ring r P))
                 (x12 P) (x21 P))) = &1`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c &&
       type_of(lhs c) = `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
    then AP_THM th `P:A->bool`
    else th) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] FINITE_ADELE_RING_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL ([`fraction_ring(adic_completion_ring (r:A ring) P)`;
                  `adic_completion_abs (r:A ring) P`] @
                 [`(x11:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
                  `(x12:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
                  `(x21:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
                  `(x22:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
                  `(w11:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
                  `(w12:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
                  `(w21:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
                  `(w22:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`])
                ULTRAMETRIC_MAT2_DET_UNIT) THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ABS_MUL; ADIC_COMPLETION_ABS_SUB_LE;
               ADIC_COMPLETION_ABS_POS;
               ADIC_COMPLETION_ABS_1; ADIC_COMPLETION_ABS_INTEGRAL_LE_1;
                   FINITE_ADELE_COMPONENT_IN_CARRIER]);;

let FINITE_LEVEL_ZERO_MATRIX_LOCAL_ABS =
  let pick pat th =
    if can (term_match [] pat) (concl th) then th
    else failwith "pick" in
  prove
   (`!(r:A ring) n P (x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
          x IN group_carrier(general_linear_group(finite_adele_ring r)) /\
          finite_level_zero_matrix r n x /\
          finite_level_zero_matrix r n
           (ring_matrix_inv (finite_adele_ring r) x) /\
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~(ideal_norm r P = 0)
          ==> adic_completion_abs r P ((x$1$1) P) <= &1 /\
              adic_completion_abs r P ((x$1$2) P) <= &1 /\
              adic_completion_abs r P ((x$2$1) P) <= &1 /\
              adic_completion_abs r P ((x$2$2) P) <= &1 /\
              adic_completion_abs r P
               (ring_sub (fraction_ring(adic_completion_ring r P))
                 (ring_mul (fraction_ring(adic_completion_ring r P))
                   ((x$1$1) P) ((x$2$2) P))
                 (ring_mul (fraction_ring(adic_completion_ring r P))
                   ((x$1$2) P) ((x$2$1) P))) = &1`,
   (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC
     [`x11:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `x12:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `x21:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `x22:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2;
                ADELICGL2_LEVEL_MAT2] THEN
    STRIP_TAC) THEN
   (MP_TAC(ISPECL [`finite_adele_ring(r:A ring)`;
                   `ring_mat2
                     (x11:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                     x12 x21 x22`]
           RING_MATRIX_MUL_RINV) THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAT2]) THEN
   (MP_TAC(ISPECL [`finite_adele_ring(r:A ring)`;
                   `ring_mat2
                     (x11:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                     x12 x21 x22`]
           RING_MATRIX_INV) THEN
    FIRST_X_ASSUM(MP_TAC o pick
     `finite_level_zero_matrix (r:A ring) n
       (ring_matrix_inv (finite_adele_ring r) w)`) THEN
    SPEC_TAC(`ring_matrix_inv (finite_adele_ring(r:A ring))
               (ring_mat2
                 (x11:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                 x12 x21 x22)`,
             `w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`)) THEN
   (REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`w11:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `w12:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `w21:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `w22:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[RING_MATRIX_MAT2; RING_MATRIX_1_MAT2; ADELICGL2_LEVEL_MAT2;
                IMP_IMP] THEN
    STRIP_TAC) THEN
   (FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN STRIP_TAC) THEN
   (REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC ADIC_COMPLETION_ABS_INTEGRAL_LE_1 THEN ASM_REWRITE_TAC[]
        THEN NO_TAC) THEN
    MATCH_MP_TAC FINITE_ADELE_MAT2_LOCAL_DET_ABS_1 THEN
    MAP_EVERY EXISTS_TAC
     [`w11:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `w12:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `w21:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `w22:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    ASM_REWRITE_TAC[]));;

let ADELIC_HEIGHT_MUL_MAXIMAL_COMPACT =
  let pick pat th =
    if can (term_match [] pat) (concl th) then th
    else failwith "pick" in
  prove
   (`!(k:A ring)
       (g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) u.
          number_field k /\
          g IN group_carrier(general_linear_group(adele_ring k)) /\
          u IN adelic_maximal_compact k
          ==> adelic_height k (ring_matrix_mul (adele_ring k) g u) =
              adelic_height k g`,
   (GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`g11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `g12:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `g21:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `g22:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `u11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `u12:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `u21:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `u22:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
    STRIP_TAC) THEN
   (FIRST_X_ASSUM(MP_TAC o
      REWRITE_RULE[adelic_maximal_compact; adelic_level_zero;
                   finite_level_zero; IN_ELIM_THM; MATRIX_LAMBDA_SND_RING_MAT2;
                   MATRIX_LAMBDA_FST_MAT2; RING_MAT2_COMPONENT] o
      pick `x IN adelic_maximal_compact (k:A ring)`) THEN
    STRIP_TAC) THEN
   (FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] FINITE_LEVEL_ZERO_MATRIX_LOCAL_ABS)))
          THEN
   (FIRST_X_ASSUM(MP_TAC o
      REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] o
      pick `ring_mat2 a b c d IN
                 group_carrier(general_linear_group(adele_ring(k:A ring)))`)
                     THEN
    STRIP_TAC) THEN
   (ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2]) THEN
   (REWRITE_TAC[adelic_height; MATRIX_LAMBDA_FST_MAT2; MATRIX_LAMBDA_SND_MAT2;
                RING_MAT2_COMPONENT] THEN
    BINOP_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `s:A->complex` THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[ADELE_RING_FST_COMPONENTS; ARCH_LOCAL_HEIGHT_MAT2] THEN
      MATCH_MP_TAC ARCH_LOCAL_HEIGHT_MAT2_ISOMETRY_RMUL THEN ASM_SIMP_TAC[];
      ALL_TAC]) THEN
   (MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
   (MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t;
                                       `P:A->bool`] ADELE_RING_SND_IN_CARRIER))
     [`g11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `g12:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `g21:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `g22:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `u11:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `u12:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `u21:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `u22:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `P:A->bool`] NUMBER_FIELD_PRIME_IDEAL_NORM_NZ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
   (FIRST_X_ASSUM(MP_TAC o
      SPECL [`ring_carrier(ring_of_integers(k:A ring))`; `P:A->bool`]) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN STRIP_TAC) THEN
   (ASM_SIMP_TAC[ADELE_RING_SND_COMPONENTS] THEN
    MATCH_MP_TAC ADIC_LOCAL_HEIGHT_MAT2_INTEGRAL_RMUL THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]));;

let ADELIC_HEIGHT_UNIPOTENT_CENTRAL_MUL = prove
 (`!k:A ring.
        number_field k
        ==> (!(x:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
              (g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
                x IN ring_carrier(adele_ring k) /\
                g IN group_carrier(general_linear_group(adele_ring k))
                ==> adelic_height k
                     (ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) x
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))) g) =
                    adelic_height k g) /\
            (!(z:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
              (g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
                ring_unit (adele_ring k) z /\
                g IN group_carrier(general_linear_group(adele_ring k))
                ==> adelic_height k
                     (ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) z) g) =
                    adelic_height k g)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THENL
   [MATCH_MP_TAC ADELIC_HEIGHT_UPPER_SCALAR_MUL THEN
    ASM_REWRITE_TAC[RING_UNIT_1];
    SUBGOAL_THEN
     `ring_matrix_scalar (adele_ring (k:A ring)) z =
      ring_mat2 z (ring_0(adele_ring k)) (ring_0(adele_ring k)) z`
    SUBST1_TAC THENL
     [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MAT2_COMPONENT] THEN
      SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH];
      MATCH_MP_TAC ADELIC_HEIGHT_UPPER_SCALAR_MUL THEN
          ASM_REWRITE_TAC[RING_0]]]);;

(* ------------------------------------------------------------------------- *)
(* CONTINUOUS_ADELIC_HEIGHT (units topology of GL_2 over the adeles).        *)
(* ------------------------------------------------------------------------- *)

let ADELIC_LEVEL_ZERO_CARRIER_ENTRIES =
  let ball_full = prove
   (`!(r:A ring) (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
          x IN integral_finite_adeles r
          ==> x IN finite_adele_ideal_ball r (ring_carrier r)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of; SUBSET];
      ALL_TAC] THEN
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      integral_finite_adeles r` THEN
    REWRITE_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `q:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
      `!(f:C->B) (s:C->bool) t (x:B).
         s SUBSET t ==> x IN IMAGE f s ==> x IN IMAGE f t`) THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:num->A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `q:A->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) q`;
                   `IMAGE (adic_completion_ring_map (r:A ring) q)
                          (ring_carrier r)`]
      RING_IDEAL_IDEAL_GENERATED) THEN
    REWRITE_TAC[ring_ideal] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`y:num->A->bool`; `ring_1(adic_completion_ring (r:A ring) q)`] o
     last o CONJUNCTS) THEN
    ASM_SIMP_TAC[RING_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) q`;
                   `IMAGE (adic_completion_ring_map (r:A ring) q)
                          (ring_carrier r)`]
      IDEAL_GENERATED_SUBSET_CARRIER) THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_1; IN_IMAGE] THEN EXISTS_TAC `ring_1(r:A ring)` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_1]) in
  let snd_inv = prove
   (`!(k:A ring)
       (g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          g IN group_carrier(general_linear_group(adele_ring k))
          ==> ((lambda i j. SND(g$i$j))
               :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) IN
              group_carrier(general_linear_group
                             (finite_adele_ring(ring_of_integers k))) /\
              ((lambda i j. SND((ring_matrix_inv (adele_ring k) g)$i$j))
               :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) =
              ring_matrix_inv (finite_adele_ring(ring_of_integers k))
               (lambda i j. SND(g$i$j))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism (adele_ring (k:A ring),
                         finite_adele_ring(ring_of_integers k)) SND`
    ASSUME_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o ISPEC
     `g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` o
     CONJUNCT1 o REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
     MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
    FIRST_ASSUM(MP_TAC o ISPEC
     `g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` o
     MATCH_MP GROUP_HOMOMORPHISM_INV o
     MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; ring_matrix_map] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  prove
   (`!k:A ring.
       number_field k
       ==> adelic_level_zero k (ring_carrier(ring_of_integers k)) =
           {h | h IN group_carrier(general_linear_group(adele_ring k)) /\
                !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                      ==> SND(h$i$j) IN
                          integral_finite_adeles(ring_of_integers k) /\
                          SND((ring_matrix_inv (adele_ring k) h)$i$j) IN
                          integral_finite_adeles(ring_of_integers k)}`,
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    REWRITE_TAC[adelic_level_zero; finite_level_zero;
                finite_level_zero_matrix; IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `(h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring(k:A ring)))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP snd_inv) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[FORALL_1_2_2] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                   `SND((h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$1)`]
      ball_full) THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                   `SND((ring_matrix_inv (adele_ring(k:A ring))
                          (h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))$2$1)`]
      ball_full) THEN
    CONV_TAC TAUT);;

let OPEN_IN_ADELIC_LEVEL_ZERO_CARRIER =
  let open_conj = prove
   (`!(tp:B topology) P Q.
       open_in tp {x | x IN topspace tp /\ P x} /\
       open_in tp {x | x IN topspace tp /\ Q x}
       ==> open_in tp {x | x IN topspace tp /\ P x /\ Q x}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{x | x IN topspace tp /\ P x /\ Q x} =
      {x | x IN topspace tp /\ P x} INTER
      {x | x IN topspace tp /\ (Q:B->bool) x}`
    SUBST1_TAC THENL [SET_TAC[]; ASM_SIMP_TAC[OPEN_IN_INTER]]) in
  prove
   (`!k:A ring.
       number_field k
       ==> open_in (general_linear_topology (adele_ring k) (adele_topology k)
                    :((((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                     topology)
                   (adelic_level_zero k (ring_carrier(ring_of_integers k)))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_LEVEL_ZERO_CARRIER_ENTRIES] THEN
    SUBGOAL_THEN
     `!f:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
         ->(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          adele_topology k) f
        ==> open_in (general_linear_topology (adele_ring k) (adele_topology k))
             {h | h IN topspace(general_linear_topology (adele_ring k)
                                  (adele_topology k)) /\
                  SND(f h) IN integral_finite_adeles(ring_of_integers k)}`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `finite_adele_topology(ring_of_integers(k:A ring))` THEN
      ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES;
                   DEDEKIND_RING_OF_INTEGERS] THEN
      SUBGOAL_THEN
       `(\h:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
           SND((f:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                  ->(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) h)) =
        SND o f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology(k:A ring)` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(general_linear_group(adele_ring(k:A ring)))
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool =
      topspace(general_linear_topology (adele_ring k) (adele_topology k))`
    SUBST1_TAC THENL [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
                      ALL_TAC] THEN
    REWRITE_TAC[FORALL_1_2_2] THEN
    REPEAT(MATCH_MP_TAC open_conj THEN CONJ_TAC) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; TOPSPACE_ADELE_TOPOLOGY;
                 DIMINDEX_2; ARITH]);;

let CONTINUOUS_ADELIC_HEIGHT_FINITE_PART =
  let fin_rmul =
    let pick pat th =
      if can (term_match [] pat) (concl th) then th
      else failwith "pick" in
    prove
     (`!(k:A ring)
         (g:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) u.
            number_field k /\
            g IN group_carrier(general_linear_group(adele_ring k)) /\
            u IN adelic_level_zero k (ring_carrier(ring_of_integers k))
            ==> product {P | prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0(ring_of_integers k)})}
                 (\P. adic_local_height (ring_of_integers k) P
                       (lambda i j.
                          SND((ring_matrix_mul (adele_ring k) g u)$i$j) P)) =
                product {P | prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0(ring_of_integers k)})}
                 (\P. adic_local_height (ring_of_integers k) P
                       (lambda i j. SND(g$i$j) P))`,
     (GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
      MAP_EVERY X_GEN_TAC
       [`g11:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g12:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g21:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g22:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u11:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u12:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u21:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u22:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
      STRIP_TAC) THEN
     (FIRST_X_ASSUM(MP_TAC o
        REWRITE_RULE[adelic_level_zero;
                     finite_level_zero; IN_ELIM_THM;
                         MATRIX_LAMBDA_SND_RING_MAT2;
                     MATRIX_LAMBDA_FST_MAT2; RING_MAT2_COMPONENT] o
        pick `x IN adelic_level_zero (k:A ring) n`) THEN
      STRIP_TAC) THEN
     (FIRST_ASSUM(ASSUME_TAC o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] FINITE_LEVEL_ZERO_MATRIX_LOCAL_ABS)))
            THEN
     (FIRST_X_ASSUM(MP_TAC o
        REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] o
        pick `ring_mat2 a b c d IN
                   group_carrier(general_linear_group(adele_ring(k:A ring)))`)
                       THEN
      STRIP_TAC) THEN
     (ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2]) THEN
     (REWRITE_TAC[MATRIX_LAMBDA_SND_MAT2; RING_MAT2_COMPONENT]) THEN
     (MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
     (MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t;
                                         `P:A->bool`]
                                             ADELE_RING_SND_IN_CARRIER))
       [`g11:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g12:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g21:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `g22:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u11:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u12:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u21:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `u22:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
                     `P:A->bool`] NUMBER_FIELD_PRIME_IDEAL_NORM_NZ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
     (FIRST_X_ASSUM(MP_TAC o
        SPECL [`ring_carrier(ring_of_integers(k:A ring))`; `P:A->bool`]) THEN
      REWRITE_TAC[RING_MAT2_COMPONENT] THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN STRIP_TAC) THEN
     (ASM_SIMP_TAC[ADELE_RING_SND_COMPONENTS] THEN
      MATCH_MP_TAC ADIC_LOCAL_HEIGHT_MAT2_INTEGRAL_RMUL THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS])) in
  prove
   (`!k:A ring.
       number_field k
       ==> continuous_map
            (general_linear_topology (adele_ring k) (adele_topology k)
              :((((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               topology,
             euclideanreal)
            (\m. product {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0(ring_of_integers k)})}
                  (\P. adic_local_height (ring_of_integers k) P
                        (lambda i j. SND(m$i$j) P)))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    X_GEN_TAC `x:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    DISCH_TAC THEN
    EXISTS_TAC
     `left_coset (general_linear_group(adele_ring(k:A ring)))
       (x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       (adelic_level_zero k (ring_carrier(ring_of_integers k)))` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(adele_ring(k:A ring))
          :((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `general_linear_topology (adele_ring(k:A ring)) (adele_topology k)
          :((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
        `x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `adelic_level_zero (k:A ring) (ring_carrier(ring_of_integers k))`]
       OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[OPEN_IN_ADELIC_LEVEL_ZERO_CARRIER] THEN
        MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
        MP_TAC(MATCH_MP TOPOLOGICAL_RING_ADELE_RING
          (ASSUME `number_field(k:A ring)`)) THEN
        REWRITE_TAC[topological_ring] THEN SIMP_TAC[];
        SIMP_TAC[]];
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      EXISTS_TAC `group_id(general_linear_group(adele_ring(k:A ring)))
                   :(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      ASM_SIMP_TAC[GROUP_MUL_RID;
                   REWRITE_RULE[subgroup_of] ADELIC_LEVEL_ZERO_SUBGROUP];
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `u:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      DISCH_TAC THEN BETA_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      MATCH_MP_TAC fin_rmul THEN ASM_REWRITE_TAC[]]);;

let CONTINUOUS_ADELIC_HEIGHT_ARCH_PART =
  let fst_cont = prove
   (`!(k:A ring) (s:A->complex) (tp:C topology)
      (f:C->((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
       s IN complex_embeddings k /\ continuous_map (tp,adele_topology k) f
       ==> continuous_map (tp,euclidean) (\m. FST(f m) s)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\m. FST((f:C->((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) m)
                (s:A->complex)) =
      (\y:(A->complex)->complex. y s) o FST o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `infinite_adele_topology(k:A ring)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology(k:A ring)` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST];
      REWRITE_TAC[infinite_adele_topology] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MP_TAC(ISPECL [`(\g:A->complex. (euclidean:complex topology))`;
                     `complex_embeddings(k:A ring)`;
                     `s:A->complex`] CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN MATCH_ACCEPT_TAC]) in
  let den_nz = prove
   (`!a b c d:complex.
       ~(a * d - b * c = Cx(&0)) ==> ~(norm c pow 2 + norm d pow 2 = &0)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[REAL_SOS_EQ_0; COMPLEX_NORM_ZERO; DE_MORGAN_THM] THEN
    ASM_CASES_TAC `c = Cx(&0)` THEN ASM_CASES_TAC `d = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL]) in
  prove
   (`!k:A ring.
       number_field k
       ==> continuous_map
            (general_linear_topology (adele_ring k) (adele_topology k)
              :((((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               topology,
             euclideanreal)
            (\m. product (complex_embeddings k)
                  (\s. arch_local_height (lambda i j. FST(m$i$j) s)))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2; ARCH_LOCAL_HEIGHT_MAT2] THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> continuous_map
                 (general_linear_topology (adele_ring k) (adele_topology k)
                   :((((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                    topology,
                  euclidean)
                 (\m. FST(m$i$j) (s:A->complex))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC fst_cont THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; TOPSPACE_ADELE_TOPOLOGY;
                   DIMINDEX_2];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
      MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
          ASM_SIMP_TAC[ARITH];
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_SIMP_TAC[ARITH];
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; FORALL_RING_MAT2] THEN
      MAP_EVERY X_GEN_TAC
       [`a:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `b:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `c:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `d:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2;
                  RING_MAT2_COMPONENT] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
                     `ring_matrix_det (adele_ring(k:A ring))
                        (ring_mat2 a b c d)`;
                     `s:A->complex`] IDELE_FST_COMPONENT_NONZERO) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; ADELE_RING_FST_COMPONENTS] THEN
      MATCH_ACCEPT_TAC den_nz]);;

let CONTINUOUS_ADELIC_HEIGHT = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k)
              :((((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               topology,
              euclideanreal)
             (adelic_height k)`,
  GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[adelic_height] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN
  ASM_SIMP_TAC[CONTINUOUS_ADELIC_HEIGHT_ARCH_PART;
               CONTINUOUS_ADELIC_HEIGHT_FINITE_PART]);;
