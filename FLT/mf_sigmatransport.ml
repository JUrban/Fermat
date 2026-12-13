(* ========================================================================= *)
(* Transport of q_N-expansions under a ring homomorphism sg of a subfield    *)
(* K of C into C mapping K into K. For N <> 0,                               *)
(* tp g g' holds when g and g' are holomorphic on the upper half plane and,  *)
(* for some m, g * Delta^m and g' * Delta^m are N-periodic on the upper half *)
(* plane, bounded at infinity, with q_N-coefficients in K, those of the      *)
(* second being the sg-images of those of the first. Then tp is closed under *)
(* polynomials over K (SIGMA_TRANSPORT_POLY), g = 0 on the upper half plane  *)
(* iff g' = 0 there when tp g g' (SIGMA_TRANSPORT_ZERO), and tp jf jf for    *)
(* the j-invariant jf = E4^3 / Delta on the upper half plane                 *)
(* (SIGMA_TRANSPORT_JINV).                                                   *)
(* Top-level helpers (generic): ZQEXP_QCOEFF_INTEGER,                        *)
(* SUBRING_OF_COMPLEX_CLOSED, COMPLEX_SUBRING_HOMOMORPHISM_BASIC,            *)
(* COMPLEX_SUBRING_HOMOMORPHISM_VSUM, PERIODIC_UHP_ONE_NUM,                  *)
(* COMPLEX_SUBRING_HOMOMORPHISM_INTEGER, MODULAR_FORM_SL2Z_PERIODIC_BOUNDED, *)
(* QCOEFF_ALL_ZERO_IFF, COMPLEX_SUBFIELD_HOMOMORPHISM_ZERO; for the          *)
(* coefficient-data predicate qd shared by the three theorems:               *)
(* SIGMA_QD_MUL, SIGMA_QD_ZQEXP, SIGMA_QD_TRANSPORT, SIGMA_QD_TPAIR. The     *)
(* other helpers are local lets of the theorem that uses them.               *)
(*                                                                           *)
(* The theorem is QEXPANSION_SIGMA_TRANSPORT_PACKAGE (the conjunction of     *)
(* SIGMA_TRANSPORT_POLY, SIGMA_TRANSPORT_ZERO and SIGMA_TRANSPORT_JINV).     *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 17 theorems of this file are kept.  *)

needs "FLT/mf_ramanujan.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_forms.ml";;
needs "Library/fieldtheory.ml";;
needs "Multivariate/complex_ring.ml";;

let ZQEXP_QCOEFF_INTEGER =
  (* Local copy of QNOME_1_POW of FLT/mf_eisbasis.ml (not in the
     needs closure). *)
  let QNOME_1_POW = prove
   (`!N z. ~(N = 0) ==> nome (&1) z = nome (&N) z pow N`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N] THEN
    AP_TERM_TAC THEN UNDISCH_TAC `~(N = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD)
      in
  prove
   (`!(N:num) (f:complex->complex).
          ~(N = 0) /\ zqexp f
              ==> !n. ?x. integer x /\ qcoefficient (&N) f n = Cx x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC o
      REWRITE_RULE[zqexp]) THEN
    SUBGOAL_THEN `qcoefficient (&N) (f:complex->complex) =
                  (\m. if N divides m then Cx(a(m DIV N)) else Cx(&0))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFF_UNIQUE THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
      ASM_SIMP_TAC[QNOME_1_POW; COMPLEX_POW_POW] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\m. Cx((a:num->real) m) * nome (&N) z pow (N * m)`;
                     `(f:complex->complex) z`; `N:num`] SUMS_DILATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC SUMS_EQ THEN
      EXISTS_TAC `\m. if N divides m
                      then (\m. Cx((a:num->real) m) * nome (&N) z pow (N * m))
                           (m DIV N)
                      else vec 0` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      BETA_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o
        GEN_REWRITE_RULE I [divides]) THEN
      ASM_SIMP_TAC[DIV_MULT];
      X_GEN_TAC `m:num` THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [EXISTS_TAC `(a:num->real)(m DIV N)` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `&0:real` THEN REWRITE_TAC[INTEGER_CLOSED]]]);;

let SUBRING_OF_COMPLEX_CLOSED = prove
 (`!K. K subring_of complex_ring
       ==> Cx(&0) IN K /\ Cx(&1) IN K /\ (!x. x IN K ==> --x IN K) /\
           (!x y. x IN K /\ y IN K ==> x + y IN K) /\
           (!x y. x IN K /\ y IN K ==> x * y IN K)`,
  REWRITE_TAC[subring_of; COMPLEX_RING_CLAUSES] THEN MESON_TAC[]);;

let COMPLEX_SUBRING_HOMOMORPHISM_BASIC = prove
 (`!K (sg:complex->complex).
           K subring_of complex_ring /\
           ring_homomorphism(subring_generated complex_ring K,complex_ring) sg
           ==> sg(Cx(&0)) = Cx(&0) /\ sg(Cx(&1)) = Cx(&1) /\
               (!x. x IN K ==> sg(--x) = --sg x) /\
               (!x y. x IN K /\ y IN K ==> sg(x + y) = sg x + sg y) /\
               (!x y. x IN K /\ y IN K ==> sg(x * y) = sg x * sg y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES] THEN
  SIMP_TAC[]);;

let COMPLEX_SUBRING_HOMOMORPHISM_VSUM = prove
 (`!K (sg:complex->complex) (f:num->complex) n.
        K subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring K,complex_ring) sg /\
        (!i. f i IN K)
        ==> vsum(0..n) f IN K /\ sg(vsum(0..n) f) = vsum(0..n) (\i. sg(f i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_COMPLEX_CLOSED) THEN
  MP_TAC(SPECL [`K:complex->bool`; `sg:complex->complex`]
    COMPLEX_SUBRING_HOMOMORPHISM_BASIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES_NUMSEG; LE_0]);;

let SIGMA_QD_MUL = prove
 (`!N (K:complex->bool) (sg:complex->complex)
    (qd:(complex->complex)->(complex->complex)->bool).
        ~(N = 0) /\ K subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring K,complex_ring) sg /\
        (!z. z IN K ==> sg z IN K) /\
        (!h h'. qd h h' <=>
           h holomorphic_on upper_halfplane /\
               h' holomorphic_on upper_halfplane /\
           ((!z. z IN upper_halfplane ==> h(z + Cx(&N)) = h z) /\
            bounded_at_infinity h /\ (!n. qcoefficient (&N) h n IN K)) /\
           ((!z. z IN upper_halfplane ==> h'(z + Cx(&N)) = h' z) /\
            bounded_at_infinity h' /\ (!n. qcoefficient (&N) h' n IN K)) /\
           (!n. qcoefficient (&N) h' n = sg(qcoefficient (&N) h n)))
        ==> !h1 h1' h2 h2'. qd h1 h1' /\ qd h2 h2'
                            ==> qd (\z. h1 z * h2 z) (\z. h1' z * h2' z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`h1:complex->complex`; `h1':complex->complex`;
                       `h2:complex->complex`; `h2':complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_COMPLEX_CLOSED) THEN
  MP_TAC(SPECL [`K:complex->bool`; `sg:complex->complex`]
    COMPLEX_SUBRING_HOMOMORPHISM_BASIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; BOUNDED_AT_INFINITY_MUL] THEN
  SUBGOAL_THEN
   `qcoefficient (&N) (\z. h1 z * h2 z) =
    (\n. vsum(0..n)
     (\i. qcoefficient (&N) h1 i * qcoefficient (&N) h2 (n - i))) /\
    qcoefficient (&N) (\z. h1' z * h2' z) =
    (\n. vsum(0..n)
     (\i. qcoefficient (&N) h1' i * qcoefficient (&N) h2' (n - i)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC QCOEFF_MUL THEN
    ASM_SIMP_TAC[QCOEFF; REAL_OF_NUM_LT; LE_1];
    ALL_TAC] THEN
  REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`K:complex->bool`; `sg:complex->complex`;
     `\i. qcoefficient (&N) (h1:complex->complex) i *
          qcoefficient (&N) (h2:complex->complex) (n - i)`; `n:num`]
            COMPLEX_SUBRING_HOMOMORPHISM_VSUM) THEN
  MP_TAC(ISPECL [`K:complex->bool`; `sg:complex->complex`;
     `\i. qcoefficient (&N) (h1':complex->complex) i *
          qcoefficient (&N) (h2':complex->complex) (n - i)`; `n:num`]
            COMPLEX_SUBRING_HOMOMORPHISM_VSUM) THEN
  ASM_SIMP_TAC[]);;

let PERIODIC_UHP_ONE_NUM = prove
 (`!h:complex->complex.
        (!z. z IN upper_halfplane ==> h(z + Cx(&1)) = h z)
        ==> !N z. z IN upper_halfplane ==> h(z + Cx(&N)) = h z`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THENL
   [REWRITE_TAC[COMPLEX_ADD_RID];
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD; COMPLEX_ADD_ASSOC] THEN
    SUBGOAL_THEN `z + Cx(&N) IN upper_halfplane` ASSUME_TAC THENL
     [UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_ADD; IM_CX; REAL_ADD_RID];
      ASM_SIMP_TAC[]]]);;

let COMPLEX_SUBRING_HOMOMORPHISM_INTEGER = prove
 (`!K (sg:complex->complex) x.
        K subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring K,complex_ring) sg /\
        integer x
        ==> Cx x IN K /\ sg(Cx x) = Cx x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_COMPLEX_CLOSED) THEN
  MP_TAC(SPECL [`K:complex->bool`; `sg:complex->complex`]
    COMPLEX_SUBRING_HOMOMORPHISM_BASIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. Cx(&n) IN K /\ sg(Cx(&n)) = Cx(&n)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INTEGER_CASES]) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[CX_NEG]);;

let SIGMA_QD_ZQEXP = prove
 (`!N (K:complex->bool) (sg:complex->complex)
    (qd:(complex->complex)->(complex->complex)->bool).
        ~(N = 0) /\ K subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring K,complex_ring) sg /\
        (!z. z IN K ==> sg z IN K) /\
        (!h h'. qd h h' <=>
           h holomorphic_on upper_halfplane /\
               h' holomorphic_on upper_halfplane /\
           ((!z. z IN upper_halfplane ==> h(z + Cx(&N)) = h z) /\
            bounded_at_infinity h /\ (!n. qcoefficient (&N) h n IN K)) /\
           ((!z. z IN upper_halfplane ==> h'(z + Cx(&N)) = h' z) /\
            bounded_at_infinity h' /\ (!n. qcoefficient (&N) h' n IN K)) /\
           (!n. qcoefficient (&N) h' n = sg(qcoefficient (&N) h n)))
        ==> !h. h holomorphic_on upper_halfplane /\
                (!z. z IN upper_halfplane ==> h(z + Cx(&1)) = h z) /\
                bounded_at_infinity h /\ zqexp h
                ==> qd h h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `h:complex->complex` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane ==> h(z + Cx(&N)) = h z) /\
    (!n. qcoefficient (&N) h n IN K) /\
    (!n. sg(qcoefficient (&N) h n) = qcoefficient (&N) h n)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL [ASM_SMT_TAC[PERIODIC_UHP_ONE_NUM]; ALL_TAC;
     ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN
    MP_TAC(SPECL [`N:num`; `h:complex->complex`] ZQEXP_QCOEFF_INTEGER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`K:complex->bool`; `sg:complex->complex`; `x:real`]
      COMPLEX_SUBRING_HOMOMORPHISM_INTEGER) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]]);;

let SIGMA_QD_TRANSPORT = prove
 (`!N (K:complex->bool) (sg:complex->complex)
    (qd:(complex->complex)->(complex->complex)->bool).
        ~(N = 0) /\ K subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring K,complex_ring) sg /\
        (!z. z IN K ==> sg z IN K) /\
        (!h h'. qd h h' <=>
           h holomorphic_on upper_halfplane /\
               h' holomorphic_on upper_halfplane /\
           ((!z. z IN upper_halfplane ==> h(z + Cx(&N)) = h z) /\
            bounded_at_infinity h /\ (!n. qcoefficient (&N) h n IN K)) /\
           ((!z. z IN upper_halfplane ==> h'(z + Cx(&N)) = h' z) /\
            bounded_at_infinity h' /\ (!n. qcoefficient (&N) h' n IN K)) /\
           (!n. qcoefficient (&N) h' n = sg(qcoefficient (&N) h n)))
        ==> !h h' k k'. qd h h' /\
            (!z. z IN upper_halfplane ==> k z = h z /\ k' z = h' z)
                        ==> qd k k'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`h:complex->complex`; `h':complex->complex`;
                       `k:complex->complex`; `k':complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> z + Cx(&N) IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&N) k = qcoefficient (&N) h /\
      qcoefficient (&N) k' = qcoefficient (&N)
    h'`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[HOLOMORPHIC_TRANSFORM]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[HOLOMORPHIC_TRANSFORM]; ALL_TAC] THEN
  ASM_MESON_TAC[BOUNDED_AT_INFINITY_EQ]);;

let MODULAR_FORM_SL2Z_PERIODIC_BOUNDED = prove
 (`!k (f:complex->complex).
        modular_form k (group_carrier modular_group) f
        ==> f holomorphic_on upper_halfplane /\
            (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
            bounded_at_infinity f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[MODULAR_FORM_ALT; GSYM GAMMA0_1]) THEN
  DISCH_TAC THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[MODULAR_FORM_MULT_BOUNDED]] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_PERIODIC_1 THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `1`; `\A:mat2. Cx(&1)`] THEN
  ASM_REWRITE_TAC[]);;

let SIGMA_QD_TPAIR = prove
 (`!N (K:complex->bool) (sg:complex->complex)
    (qd:(complex->complex)->(complex->complex)->bool)
    (tp:(complex->complex)->(complex->complex)->bool).
        ~(N = 0) /\ K subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring K,complex_ring) sg /\
        (!z. z IN K ==> sg z IN K) /\
        (!h h'. qd h h' <=>
           h holomorphic_on upper_halfplane /\
               h' holomorphic_on upper_halfplane /\
           ((!z. z IN upper_halfplane ==> h(z + Cx(&N)) = h z) /\
            bounded_at_infinity h /\ (!n. qcoefficient (&N) h n IN K)) /\
           ((!z. z IN upper_halfplane ==> h'(z + Cx(&N)) = h' z) /\
            bounded_at_infinity h' /\ (!n. qcoefficient (&N) h' n IN K)) /\
           (!n. qcoefficient (&N) h' n = sg(qcoefficient (&N) h n))) /\
        (!g g'. tp g g' <=>
           g holomorphic_on upper_halfplane /\
               g' holomorphic_on upper_halfplane /\
           ?m. ((!z. z IN upper_halfplane
                     ==> g(z + Cx(&N)) *
                         modular_discriminant(z + Cx(&N)) pow m =
                         g z * modular_discriminant z pow m) /\
                bounded_at_infinity (\z. g z * modular_discriminant z pow m) /\
                (!n. qcoefficient (&N) (\z. g z * modular_discriminant z pow m)
                 n IN K)) /\
               ((!z. z IN upper_halfplane
                     ==> g'(z + Cx(&N)) *
                         modular_discriminant(z + Cx(&N)) pow m =
                         g' z * modular_discriminant z pow m) /\
                bounded_at_infinity (\z. g' z * modular_discriminant z pow m)
                    /\
                (!n. qcoefficient (&N)
                 (\z. g' z * modular_discriminant z pow m) n IN K)) /\
               (!n. qcoefficient (&N) (\z. g' z * modular_discriminant z pow m)
                n =
                    sg(qcoefficient (&N)
                       (\z. g z * modular_discriminant z pow m) n)))
        ==> !g g'. tp g g' <=>
                   g holomorphic_on upper_halfplane /\
                       g' holomorphic_on upper_halfplane /\
                   ?m. qd (\z. g z * modular_discriminant z pow m)
                          (\z. g' z * modular_discriminant z pow m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `m:num` THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_POW;
               HOLOMORPHIC_ON_MODULAR_DISCRIMINANT]);;

let COMPLEX_SUBFIELD_HOMOMORPHISM_ZERO = prove
 (`!K (sg:complex->complex).
        K subfield_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring K,complex_ring) sg
        ==> !x. x IN K ==> (sg x = Cx(&0) <=> x = Cx(&0))`,
  REWRITE_TAC[subfield_of] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`K:complex->bool`; `sg:complex->complex`]
    COMPLEX_SUBRING_HOMOMORPHISM_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_COMPLEX_CLOSED) THEN
  MP_TAC(ISPECL [`subring_generated complex_ring K`; `complex_ring`;
                 `sg:complex->complex`] FIELD_HOMOMORPHISM_IMP_MONOMORPHISM)
                   THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; COMPLEX_RING_CLAUSES;
               ring_monomorphism] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&1)`) THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ASM_MESON_TAC[]]);;
