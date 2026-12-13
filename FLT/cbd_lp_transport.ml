(* ========================================================================= *)
(* Langlands-Tunnell, the designated partners: the transports of the         *)
(* spherical Hecke algebra between a nonzero prime v of a number field k and *)
(* the primes above it in an extension l (h:A->B the homomorphism of k into  *)
(* l).                                                                       *)
(*                                                                           *)
(* Notation of this header: O_v the completed ring at v, K_v its field of    *)
(* fractions, G_v = GL2(K_v), U_v = local_integral_set k v, H(G_v,U_v) the   *)
(* spherical Hecke algebra cbd_local_spherical k v, pw_v m =                 *)
(* cbd_hecke_power_sum k v m; E the fibre ring completion_fibre (k,l) h v    *)
(* (the product of the L_q, q above v), G_E = GL2(E), U_E =                  *)
(* semilocal_integral_set (k,l) h v, T = cbd_fibre_tensor (k,l) h v.         *)
(*                                                                           *)
(* The four statements:                                                      *)
(*  LP_SPLIT_TRANSPORT   at a prime v with more than one prime above it in   *)
(*     a cyclic extension of prime degree, for q above v: the map of GL2     *)
(*     induced by adic_completion_field_hom .. h v q is a group isomorphism  *)
(*     of G_v onto G_q, it maps U_v onto U_q, and the pullback of pw_q m     *)
(*     along it is pw_v m.                                                   *)
(*  LP_INERT_POWER_SUM_BASE_CHANGE   at a prime v with one unramified prime  *)
(*     w above it: every map b of the spherical functions of G_E to those    *)
(*     of G_v that is additive, multiplicative, linear, maps the unit to the *)
(*     unit and the two generators to pw_v n and to the indicator of the     *)
(*     scalar pv^n (n the degree, pv irreducible in O_v) maps                *)
(*     T(\q. pw_q m) to pw_v (n m).                                          *)
(*  LP_FIBRE_TENSOR_CONVOLUTION   the fibre tensor of spherical functions is *)
(*     spherical for (G_E,U_E), and the fibre tensor of convolutions is the  *)
(*     convolution of the fibre tensors.                                     *)
(*  LP_SEMILOCAL_SPHERICAL_SUM   a spherical function of (G_E,U_E) is a      *)
(*     finite sum of fibre tensors of spherical functions.                   *)
(*                                                                           *)
(* Method. The pullback of Hecke functions, indicators and convolutions      *)
(* along a group isomorphism is in FLT/cbd_lp_pullback.ml.                   *)
(* PART 1: the Satake power sums in a ring, with the product rule and the    *)
(* recurrence of the multiples; a commutative Hecke algebra with complex     *)
(* coefficients as a ring; two small lemmas on general linear groups and on  *)
(* Hecke functions. PART 2: three abstract lemmas on a sequence with         *)
(* the three clauses of the power sums in a Hecke algebra: the product rule  *)
(* pw(n(i+2)) = pw n * pw(n(i+1)) - c^n ind(z^n) * pw(n i) (in the ring of   *)
(* PART 1, by SATAKE_POW_MULTIPLE_RECURRENCE); the transport of the clauses  *)
(* along a group isomorphism; the image of the sequence under a map b that   *)
(* is additive, multiplicative and linear. PART 3: the Hecke algebra of a    *)
(* finite product of groups (tensors are Hecke functions, indicators of      *)
(* double cosets are tensors of indicators) and the decomposition of a Hecke *)
(* function into indicators of double cosets.                                *)
(* PART 4: the pair of completions at q above v (the completion maps of the  *)
(* rings and of the fields, the valuation, irreducible elements and residue  *)
(* fields; the completion map of the rings is an isomorphism if that of the  *)
(* fields is and e = 1). PART 5: the place (facts of                         *)
(* FLT/cbd_ann_finite.ml), the clauses of the power sums for any             *)
(* irreducible element, and LP_SPLIT_TRANSPORT by ANN_POWER_SUM_UNIQUE. PART *)
(* 6: the fibre ring (COMPLETION_FIBRE_GL_PRODUCT,                           *)
(* SEMILOCAL_INTEGRAL_SET_PRODUCT): the fibre tensor is the pullback of the  *)
(* tensor on the product group;                                              *)
(* LP_FIBRE_TENSOR_CONVOLUTION (both convolutions as Haar integrals,         *)
(* SEMILOCAL_HAAR_INTEGRAL_CPRODUCT); LP_SEMILOCAL_SPHERICAL_SUM.            *)
(* PART 7: LP_INERT_POWER_SUM_BASE_CHANGE.                                   *)
(*                                                                           *)
(* The file needs FLT/cbd_ann_finite.ml,                                     *)
(* FLT/splitfibre.ml and FLT/cbd_lp_pullback.ml.                             *)
(* type_invention_error is switched off before every needs line and on for   *)
(* the text of this file; the entry value is put back at the end. The file   *)
(* pins the numeral priorities after the needs lines and restores the        *)
(* interface at the end.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 34 theorems of this file are kept.  *)

let cbd_lp_transport_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_finite.ml";;
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
type_invention_error := false;;
needs "FLT/cbd_lp_pullback.ml";;
type_invention_error := true;;

let cbd_lp_transport_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Satake power sums in a commutative ring: they lie in the ring, and    *)
(* the product rule P_(i+j) = P_i P_j - e^j P_(i-j) for j <= i.              *)
(* ------------------------------------------------------------------------- *)

let SATAKE_POW_IN_CARRIER = prove
 (`!(r:A ring) (n:num) s e.
        s IN ring_carrier r /\ e IN ring_carrier r
        ==> satake_pow r n s e IN ring_carrier r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q:num. satake_pow r q (s:A) e IN ring_carrier r /\
            satake_pow r (q + 1) s e IN ring_carrier r`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; satake_pow] THEN ASM_REWRITE_TAC[RING_OF_NUM];
    POP_ASSUM STRIP_ASSUME_TAC THEN
    ASM_REWRITE_TAC[ADD1; ARITH_RULE `((q:num) + 1) + 1 = q + 2`;
                    satake_pow] THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL]]);;

(* The product rule: P_(i+j) = P_i P_j - e^j P_(i-j) for j <= i.             *)

let SATAKE_POW_ADD_SUB =
  let lemma0 = RING_RULE
   `!(r:A ring) x.
        x IN ring_carrier r
        ==> x = ring_sub r (ring_mul r x (ring_of_num r 2))
                           (ring_mul r (ring_1 r) x)`
  and lemma1 = RING_RULE
   `!(r:A ring) s e x y.
        s IN ring_carrier r /\ e IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r (ring_mul r s y) (ring_mul r e x) =
            ring_sub r (ring_mul r y s) (ring_mul r e x)`
  and lemma2 = RING_RULE
   `!(r:A ring) s e p pm pm1 em pd pd1.
        s IN ring_carrier r /\ e IN ring_carrier r /\
        p IN ring_carrier r /\ pm IN ring_carrier r /\
        pm1 IN ring_carrier r /\ em IN ring_carrier r /\
        pd IN ring_carrier r /\ pd1 IN ring_carrier r
        ==> ring_sub r
              (ring_mul r s
                 (ring_sub r (ring_mul r p pm1)
                             (ring_mul r (ring_mul r em e) pd1)))
              (ring_mul r e
                 (ring_sub r (ring_mul r p pm)
                    (ring_mul r em
                       (ring_sub r (ring_mul r s pd1) (ring_mul r e pd))))) =
            ring_sub r
              (ring_mul r p
                 (ring_sub r (ring_mul r s pm1) (ring_mul r e pm)))
              (ring_mul r (ring_mul r em (ring_mul r e e)) pd)` in
  prove
   (`!(r:A ring) s e (i:num) (j:num).
        s IN ring_carrier r /\ e IN ring_carrier r /\ j <= i
        ==> satake_pow r (i + j) s e =
            ring_sub r (ring_mul r (satake_pow r i s e) (satake_pow r j s e))
                       (ring_mul r (ring_pow r e j)
                                   (satake_pow r (i - j) s e))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!m:num.
        (!n:num. m <= n
             ==> satake_pow r (n + m) (s:A) e =
                 ring_sub r
                   (ring_mul r (satake_pow r n s e) (satake_pow r m s e))
                   (ring_mul r (ring_pow r e m)
                               (satake_pow r (n - m) s e))) /\
        (!n:num. m + 1 <= n
             ==> satake_pow r (n + (m + 1)) s e =
                 ring_sub r
                   (ring_mul r (satake_pow r n s e)
                               (satake_pow r (m + 1) s e))
                   (ring_mul r (ring_pow r e (m + 1))
                               (satake_pow r (n - (m + 1)) s e)))`
    MP_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1 o SPEC `j:num`) THEN
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
        REWRITE_TAC[ADD_CLAUSES; SUB_0; satake_pow; ring_pow] THEN
        MATCH_MP_TAC lemma0 THEN ASM_SIMP_TAC[SATAKE_POW_IN_CARRIER];
        REWRITE_TAC[ADD_CLAUSES] THEN X_GEN_TAC `n:num` THEN
        GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
        DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
        REWRITE_TAC[ARITH_RULE `(1 + (d:num)) + 1 = d + 2`;
                    ARITH_RULE `(1 + (d:num)) - 1 = d`;
                    ARITH_RULE `1 + (d:num) = d + 1`] THEN
        REWRITE_TAC[satake_pow] THEN ASM_SIMP_TAC[RING_POW_1] THEN
        MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[SATAKE_POW_IN_CARRIER]];
      ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "am") (LABEL_TAC "am1")) THEN
    REWRITE_TAC[ADD1] THEN
    CONJ_TAC THENL [USE_THEN "am1" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `((m:num) + 1) + 1 = m + 2`] THEN
    X_GEN_TAC `n:num` THEN
    GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
    REMOVE_THEN "am" (MP_TAC o SPEC `((m:num) + 2) + d`) THEN
    REMOVE_THEN "am1" (MP_TAC o SPEC `((m:num) + 2) + d`) THEN
    REWRITE_TAC[ARITH_RULE `(m:num) + 1 <= (m + 2) + d`;
                ARITH_RULE `(m:num) <= (m + 2) + d`] THEN
    REWRITE_TAC[ARITH_RULE `(((m:num) + 2) + d) - (m + 1) = d + 1`;
                ARITH_RULE `(((m:num) + 2) + d) - m = d + 2`;
                ARITH_RULE `(((m:num) + 2) + d) - (m + 2) = d`] THEN
    REWRITE_TAC[ARITH_RULE
     `(((m:num) + 2) + d) + (m + 2) = ((((m + 2) + d) + m)) + 2`] THEN
    REWRITE_TAC[satake_pow] THEN
    REWRITE_TAC[ARITH_RULE
     `((((m:num) + 2) + d) + m) + 1 = ((m + 2) + d) + (m + 1)`] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1; RING_POW_2] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC lemma2 THEN
    ASM_SIMP_TAC[SATAKE_POW_IN_CARRIER; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* A commutative Hecke algebra with complex coefficients is a ring           *)
(* under pointwise addition and convolution.                                 *)
(* ------------------------------------------------------------------------- *)

let HECKE_FUNCTIONS_COMPLEX_RING = prove
 (`!(G:A group) u.
        u subgroup_of G /\
        hecke_indicator G u complex_ring (group_id G) IN
        hecke_functions G u complex_ring /\
        (!f1 f2. f1 IN hecke_functions G u complex_ring /\
                 f2 IN hecke_functions G u complex_ring
                 ==> hecke_convolution G u complex_ring f1 f2 =
                     hecke_convolution G u complex_ring f2 f1)
        ==> ?r. ring_carrier r = hecke_functions G u complex_ring /\
                ring_0 r = (\x:A. Cx(&0)) /\
                ring_1 r = hecke_indicator G u complex_ring (group_id G) /\
                ring_neg r = (\(f:A->complex) x. --(f x)) /\
                ring_add r = (\(f1:A->complex) f2 x. f1 x + f2 x) /\
                ring_mul r = hecke_convolution G u complex_ring`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `ring(hecke_functions (G:A group) u complex_ring,
         (\x:A. Cx(&0)),
         hecke_indicator G u complex_ring (group_id G),
         (\(f:A->complex) x. --(f x)),
         (\(f1:A->complex) f2 x. f1 x + f2 x),
         hecke_convolution G u complex_ring)` THEN
  MP_TAC(fst(EQ_IMP_RULE(ISPEC
   `(hecke_functions (G:A group) u complex_ring,
     (\x:A. Cx(&0)),
     hecke_indicator G u complex_ring (group_id G),
     (\(f:A->complex) x. --(f x)),
     (\(f1:A->complex) f2 x. f1 x + f2 x),
     hecke_convolution G u complex_ring)` (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES;
                  IN_UNIV] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:(A->bool)->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; SUBSET; FORALL_IN_GSPEC];
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[COMPLEX_NEG_MINUS1] THEN
      MATCH_MP_TAC HECKE_FUNCTIONS_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`f1:A->complex`; `f2:A->complex`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `complex_ring`;
                     `f1:A->complex`; `f2:A->complex`]
        HECKE_FUNCTIONS_ADD) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      CONV_TAC COMPLEX_RING;
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      CONV_TAC COMPLEX_RING;
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      CONV_TAC COMPLEX_RING;
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      CONV_TAC COMPLEX_RING;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_ASSOC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_LID THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC
       [`f1:A->complex`; `f2:A->complex`; `f3:A->complex`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `complex_ring`;
                     `f1:A->complex`; `f2:A->complex`; `f3:A->complex`]
        HECKE_CONVOLUTION_RADD) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES]];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add;
                    ring_mul]]);;

(* ------------------------------------------------------------------------- *)
(* The recurrence of the subsequence of multiples,                           *)
(* P_(n(i+2)) = P_n P_(n(i+1)) - e^n P_(n i).                                *)
(* ------------------------------------------------------------------------- *)

let SATAKE_POW_MULTIPLE_RECURRENCE = prove
 (`!(r:A ring) s e (n:num) (i:num).
        s IN ring_carrier r /\ e IN ring_carrier r
        ==> satake_pow r (n * (i + 2)) s e =
            ring_sub r
              (ring_mul r (satake_pow r n s e)
                          (satake_pow r (n * (i + 1)) s e))
              (ring_mul r (ring_pow r e n) (satake_pow r (n * i) s e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A`; `e:A`; `(n:num) * (i + 1)`; `n:num`]
    SATAKE_POW_ADD_SUB) THEN
  SUBGOAL_THEN
   `(n:num) * (i + 1) + n = n * (i + 2) /\ n * (i + 1) - n = n * i /\
    n <= n * (i + 1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SIMP_TAC[SATAKE_POW_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The convolution and complex multiples.                                    *)
(* ------------------------------------------------------------------------- *)

let HECKE_CONVOLUTION_COMPLEX_LMUL = prove
 (`!(G:A group) u c f1 f2.
        u subgroup_of G /\ f1 IN hecke_functions G u complex_ring /\
        f2 IN hecke_functions G u complex_ring
        ==> hecke_convolution G u complex_ring (\x. c * f1 x) f2 =
            (\x. c * hecke_convolution G u complex_ring f1 f2 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `complex_ring`; `c:complex`;
                 `f1:A->complex`; `f2:A->complex`]
    HECKE_CONVOLUTION_LMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);;

let HECKE_CONVOLUTION_COMPLEX_RMUL = prove
 (`!(G:A group) u c f1 f2.
        u subgroup_of G /\ f1 IN hecke_functions G u complex_ring /\
        f2 IN hecke_functions G u complex_ring
        ==> hecke_convolution G u complex_ring f1 (\x. c * f2 x) =
            (\x. c * hecke_convolution G u complex_ring f1 f2 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `complex_ring`; `c:complex`;
                 `f1:A->complex`; `f2:A->complex`]
    HECKE_CONVOLUTION_RMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* A ring isomorphism induces a group isomorphism of the general linear      *)
(* groups.                                                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_ISOMORPHISM_GENERAL_LINEAR_GROUP = prove
 (`!(r:A ring) (r':B ring) f.
        ring_isomorphism (r,r') f
        ==> group_isomorphism
             (general_linear_group r:(A^N^N)group,general_linear_group r')
             (ring_matrix_map f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphism; group_isomorphism] THEN
  DISCH_THEN(CHOOSE_THEN
   (MP_TAC o MATCH_MP GROUP_ISOMORPHISMS_GENERAL_LINEAR_GROUP)) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The powers of a scalar 2 x 2 matrix in the general linear group.          *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_GENERAL_LINEAR_GROUP_SCALAR_MAT2 = prove
 (`!(r:A ring) a n.
        a IN ring_carrier r
        ==> group_pow (general_linear_group r)
              (ring_mat2 a (ring_0 r) (ring_0 r) a) n =
            ring_mat2 (ring_pow r a n) (ring_0 r) (ring_0 r)
                      (ring_pow r a n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ring_pow] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_POW; RING_0;
               RING_MUL_RZERO; RING_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* A Hecke function is invariant under left translation by the               *)
(* subgroup.                                                                 *)
(* ------------------------------------------------------------------------- *)

let HECKE_FUNCTIONS_LEFT_INVARIANT = prove
 (`!(G:A group) u (r0:R ring) f.
        f IN hecke_functions G u r0
        ==> !y z. y IN u /\ z IN group_carrier G
                  ==> f (group_mul G y z) = f z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* PART 2. Three abstract lemmas on power sums in Hecke algebras.            *)
(* ========================================================================= *)

(* Label the conjuncts of the antecedent of the goal h1, h2, ...             *)

let CBDLP2T_LABEL_HYPS_TAC : tactic =
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    EVERY(map2 (fun i c -> LABEL_TAC ("h" ^ string_of_int i) c)
               (1--length cs) cs));;

(* ------------------------------------------------------------------------- *)
(* The product rule for a sequence pw with the three clauses of the power    *)
(* sums in a commutative Hecke algebra (the indicator of a, the indicator of *)
(* a central element z and a constant c): pw is the sequence of the Satake   *)
(* power sums of the ring HECKE_FUNCTIONS_COMPLEX_RING at (ind a, c ind z),  *)
(* the n-th power of c ind z is c^n ind(z^n), and so                         *)
(* pw(n(i+2)) = pw n * pw(n(i+1)) - c^n ind(z^n) * pw(n i).                  *)
(* ------------------------------------------------------------------------- *)

let CBDLP2T_POWER_SUM_PRODUCT_RULE = prove
 (`!(G:A group) u a z c (pw:num->A->complex).
        u subgroup_of G /\
        (!y. y IN group_carrier G
             ==> hecke_indicator G u complex_ring y IN
                 hecke_functions G u complex_ring) /\
        (!f1 f2. f1 IN hecke_functions G u complex_ring /\
                 f2 IN hecke_functions G u complex_ring
                 ==> hecke_convolution G u complex_ring f1 f2 =
                     hecke_convolution G u complex_ring f2 f1) /\
        a IN group_carrier G /\ z IN group_carrier G /\
        (!x. x IN group_carrier G ==> group_mul G z x = group_mul G x z) /\
        pw 0 = (\x. Cx(&2) *
                    hecke_indicator G u complex_ring (group_id G) x) /\
        pw 1 = hecke_indicator G u complex_ring a /\
        (!i. pw (i + 2) =
             (\x. hecke_convolution G u complex_ring
                    (hecke_indicator G u complex_ring a) (pw (i + 1)) x -
                  c * hecke_convolution G u complex_ring
                        (hecke_indicator G u complex_ring z) (pw i) x))
        ==> !n i. pw (n * (i + 2)) =
                  (\x. hecke_convolution G u complex_ring (pw n)
                         (pw (n * (i + 1))) x -
                       c pow n *
                       hecke_convolution G u complex_ring
                         (hecke_indicator G u complex_ring (group_pow G z n))
                         (pw (n * i)) x)`,
  REPEAT GEN_TAC THEN CBDLP2T_LABEL_HYPS_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`] HECKE_FUNCTIONS_COMPLEX_RING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "h2" MATCH_MP_TAC THEN
    REWRITE_TAC[GROUP_ID];
    DISCH_THEN(X_CHOOSE_THEN `r:(A->complex)ring` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> hecke_convolution G u complex_ring
                (hecke_indicator G u complex_ring z)
                (hecke_indicator G u complex_ring y) =
              hecke_indicator G u complex_ring (group_mul G z y)`
  (LABEL_TAC "cm") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INDICATOR_CENTRAL_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "h6" (K ALL_TAC) THEN REMOVE_THEN "h3" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `hecke_indicator G u complex_ring (a:A) IN
    hecke_functions G u complex_ring /\
    hecke_indicator G u complex_ring (z:A) IN
    hecke_functions G u complex_ring /\
    (\x:A. c * hecke_indicator G u complex_ring z x) IN
    hecke_functions G u complex_ring`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC HECKE_FUNCTIONS_COMPLEX_LMUL) THEN
    REWRITE_TAC[ETA_AX] THEN
    USE_THEN "h2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. satake_pow (r:(A->complex)ring) m
          (hecke_indicator (G:A group) u complex_ring a)
          (\x:A. c * hecke_indicator G u complex_ring z x) IN
        hecke_functions G u complex_ring`
  (LABEL_TAC "sph") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`r:(A->complex)ring`; `m:num`;
      `hecke_indicator (G:A group) u complex_ring a`;
      `\x:A. c * hecke_indicator (G:A group) u complex_ring z x`]
     SATAKE_POW_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (r:(A->complex)ring) 2 =
    (\x:A. Cx(&2) * hecke_indicator G u complex_ring (group_id G) x)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [TWO] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [ONE] THEN
    REWRITE_TAC[ring_of_num] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (pw:num->A->complex) m =
        satake_pow (r:(A->complex)ring) m
          (hecke_indicator (G:A group) u complex_ring a)
          (\x:A. c * hecke_indicator G u complex_ring z x)`
  (LABEL_TAC "pws") THENL
   [SUBGOAL_THEN
     `!m. (pw:num->A->complex) m =
          satake_pow (r:(A->complex)ring) m
            (hecke_indicator (G:A group) u complex_ring a)
            (\x:A. c * hecke_indicator G u complex_ring z x) /\
          pw (m + 1) =
          satake_pow r (m + 1)
            (hecke_indicator G u complex_ring a)
            (\x:A. c * hecke_indicator G u complex_ring z x)`
    (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; satake_pow] THEN ASM_REWRITE_TAC[];
      POP_ASSUM STRIP_ASSUME_TAC THEN
      REWRITE_TAC[ADD1; ARITH_RULE `((m:num) + 1) + 1 = m + 2`] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[satake_pow; ring_sub] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[HECKE_CONVOLUTION_COMPLEX_LMUL; ETA_AX] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow (r:(A->complex)ring)
          (\x:A. c * hecke_indicator (G:A group) u complex_ring z x) n =
        (\x. c pow n *
             hecke_indicator G u complex_ring (group_pow G z n) x)`
  (LABEL_TAC "rp") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ring_pow; group_pow; complex_pow] THEN
    ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_LID]; ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G (z:A) n IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `hecke_indicator G u complex_ring (group_pow G (z:A) n) IN
      hecke_functions G u complex_ring /\
      (\x:A. c pow n *
             hecke_indicator G u complex_ring (group_pow G z n) x) IN
      hecke_functions G u complex_ring`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN TRY(MATCH_MP_TAC HECKE_FUNCTIONS_COMPLEX_LMUL) THEN
      REWRITE_TAC[ETA_AX] THEN
      USE_THEN "h2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[HECKE_CONVOLUTION_COMPLEX_LMUL;
                 HECKE_CONVOLUTION_COMPLEX_RMUL; ETA_AX] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  USE_THEN "pws" (fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `i:num`] THEN
  SUBGOAL_THEN
   `hecke_indicator G u complex_ring (group_pow G (z:A) n) IN
    hecke_functions G u complex_ring`
  ASSUME_TAC THENL
   [USE_THEN "h2" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:(A->complex)ring`;
    `hecke_indicator (G:A group) u complex_ring a`;
    `\x:A. c * hecke_indicator (G:A group) u complex_ring z x`;
    `n:num`; `i:num`] SATAKE_POW_MULTIPLE_RECURRENCE) THEN
  ASM_REWRITE_TAC[ring_sub] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[HECKE_CONVOLUTION_COMPLEX_LMUL; ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The three clauses of the power sums are transported by a group            *)
(* isomorphism t of G onto G' that maps the subgroup u onto IMAGE t u: if pw *)
(* has the clauses for (t a, t b, c) in the Hecke algebra of G', then its    *)
(* pullback has them for (a, b, c) in the Hecke algebra of G (from the       *)
(* pullback lemmas of FLT/cbd_lp_pullback.ml).                               *)
(* ------------------------------------------------------------------------- *)

let CBDLP2T_POWER_SUM_CLAUSES_PULLBACK = prove
 (`!(G:A group) (G':B group) (t:A->B) u a b c (pw:num->B->complex).
        group_isomorphism (G,G') t /\ u subgroup_of G /\
        a IN group_carrier G /\ b IN group_carrier G /\
        (!m. pw m IN hecke_functions G' (IMAGE t u) complex_ring) /\
        hecke_indicator G' (IMAGE t u) complex_ring (t a) IN
        hecke_functions G' (IMAGE t u) complex_ring /\
        hecke_indicator G' (IMAGE t u) complex_ring (t b) IN
        hecke_functions G' (IMAGE t u) complex_ring /\
        pw 0 = (\x. Cx(&2) * hecke_indicator G' (IMAGE t u) complex_ring
                               (group_id G') x) /\
        pw 1 = hecke_indicator G' (IMAGE t u) complex_ring (t a) /\
        (!i. pw (i + 2) =
             (\x. hecke_convolution G' (IMAGE t u) complex_ring
                    (hecke_indicator G' (IMAGE t u) complex_ring (t a))
                    (pw (i + 1)) x -
                  c * hecke_convolution G' (IMAGE t u) complex_ring
                        (hecke_indicator G' (IMAGE t u) complex_ring (t b))
                        (pw i) x))
        ==> (\x. if x IN group_carrier G then pw 0 (t x) else Cx(&0)) =
            (\x. Cx(&2) *
                 hecke_indicator G u complex_ring (group_id G) x) /\
            (\x. if x IN group_carrier G then pw 1 (t x) else Cx(&0)) =
            hecke_indicator G u complex_ring a /\
            (!i. (\x. if x IN group_carrier G then pw (i + 2) (t x)
                      else Cx(&0)) =
                 (\x. hecke_convolution G u complex_ring
                        (hecke_indicator G u complex_ring a)
                        (\x. if x IN group_carrier G then pw (i + 1) (t x)
                             else Cx(&0)) x -
                      c * hecke_convolution G u complex_ring
                            (hecke_indicator G u complex_ring b)
                            (\x. if x IN group_carrier G then pw i (t x)
                                 else Cx(&0)) x))`,
  REPEAT GEN_TAC THEN CBDLP2T_LABEL_HYPS_TAC THEN
  SUBGOAL_THEN `(t:A->B) (group_id G) = group_id G'` ASSUME_TAC THENL
   [USE_THEN "h1" (MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> hecke_indicator G u complex_ring y =
              (\x. if x IN group_carrier G
                   then hecke_indicator G' (IMAGE (t:A->B) u) complex_ring
                          (t y) (t x)
                   else Cx(&0))`
  (LABEL_TAC "ip") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`G:A group`; `G':B group`; `t:A->B`; `u:A->bool`;
                   `complex_ring`; `y:A`] HECKE_INDICATOR_PULLBACK) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f1:B->complex) f2.
        f1 IN hecke_functions G' (IMAGE (t:A->B) u) complex_ring /\
        f2 IN hecke_functions G' (IMAGE t u) complex_ring
        ==> hecke_convolution G u complex_ring
              (\x:A. if x IN group_carrier G then f1 (t x) else Cx(&0))
              (\x. if x IN group_carrier G then f2 (t x) else Cx(&0)) =
            (\x. if x IN group_carrier G
                 then hecke_convolution G' (IMAGE t u) complex_ring f1 f2
                        (t x)
                 else Cx(&0))`
  (LABEL_TAC "cp") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`G:A group`; `G':B group`; `t:A->B`; `u:A->bool`;
                   `complex_ring`; `f1:B->complex`; `f2:B->complex`]
      HECKE_CONVOLUTION_PULLBACK) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  USE_THEN "ip" (fun th ->
    USE_THEN "h3" (ASSUME_TAC o MATCH_MP th) THEN
    USE_THEN "h4" (ASSUME_TAC o MATCH_MP th) THEN
    ASSUME_TAC(MATCH_MP th (ISPEC `G:A group` GROUP_ID))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cp" (MP_TAC o SPECL
     [`hecke_indicator G' (IMAGE (t:A->B) u) complex_ring (t a)`;
      `(pw:num->B->complex) (i + 1)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "cp" (MP_TAC o SPECL
     [`hecke_indicator G' (IMAGE (t:A->B) u) complex_ring (t b)`;
      `(pw:num->B->complex) i`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* A map b of one Hecke algebra (G',u') to another (G,u) that is additive,   *)
(* multiplicative, linear and maps the unit to the unit carries a sequence   *)
(* pwe with the three clauses for (a1, b1, c) to the sequence qw with        *)
(* qw 0 = twice the unit, qw 1 = b a1 and the same recursion for             *)
(* (b a1, b b1, c): two-step induction.                                      *)
(* ------------------------------------------------------------------------- *)

let CBDLP2T_BASE_CHANGE_POWER_SUMS = prove
 (`!(G':B group) u' (G:A group) u (b:(B->complex)->(A->complex)) a1 b1 c
    (pwe:num->B->complex) (qw:num->A->complex).
        u' subgroup_of G' /\
        a1 IN hecke_functions G' u' complex_ring /\
        b1 IN hecke_functions G' u' complex_ring /\
        hecke_indicator G' u' complex_ring (group_id G') IN
        hecke_functions G' u' complex_ring /\
        (!m. pwe m IN hecke_functions G' u' complex_ring) /\
        (!f1 f2. f1 IN hecke_functions G' u' complex_ring /\
                 f2 IN hecke_functions G' u' complex_ring
                 ==> b (\x. f1 x + f2 x) = (\x. b f1 x + b f2 x) /\
                     b (hecke_convolution G' u' complex_ring f1 f2) =
                     hecke_convolution G u complex_ring (b f1) (b f2)) /\
        (!d f. f IN hecke_functions G' u' complex_ring
               ==> b (\x. d * f x) = (\x. d * b f x)) /\
        b (hecke_indicator G' u' complex_ring (group_id G')) =
        hecke_indicator G u complex_ring (group_id G) /\
        pwe 0 = (\x. Cx(&2) *
                     hecke_indicator G' u' complex_ring (group_id G') x) /\
        pwe 1 = a1 /\
        (!i. pwe (i + 2) =
             (\x. hecke_convolution G' u' complex_ring a1 (pwe (i + 1)) x -
                  c * hecke_convolution G' u' complex_ring b1 (pwe i) x)) /\
        qw 0 = (\x. Cx(&2) *
                    hecke_indicator G u complex_ring (group_id G) x) /\
        qw 1 = b a1 /\
        (!i. qw (i + 2) =
             (\x. hecke_convolution G u complex_ring (qw 1) (qw (i + 1)) x -
                  c * hecke_convolution G u complex_ring (b b1) (qw i) x))
        ==> !m. b (pwe m) = qw m`,
  REPEAT GEN_TAC THEN CBDLP2T_LABEL_HYPS_TAC THEN
  SUBGOAL_THEN
   `!m:num. (b:(B->complex)->(A->complex)) (pwe m) = qw m /\
            b (pwe (m + 1)) = qw (m + 1)`
  (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN CONJ_TAC THENL
     [USE_THEN "h9" SUBST1_TAC THEN USE_THEN "h12" SUBST1_TAC THEN
      USE_THEN "h7" (MP_TAC o SPECL
       [`Cx(&2)`;
        `hecke_indicator (G':B group) u' complex_ring (group_id G')`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  REWRITE_TAC[ADD1; ARITH_RULE `((m:num) + 1) + 1 = m + 2`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "h11" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "h14" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "h13" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(b:(B->complex)->(A->complex))
      (hecke_convolution G' u' complex_ring a1
         ((pwe:num->B->complex) (m + 1))) =
    hecke_convolution G u complex_ring (b a1) (qw (m + 1)) /\
    b (hecke_convolution G' u' complex_ring b1 (pwe m)) =
    hecke_convolution G u complex_ring (b b1) (qw m) /\
    hecke_convolution G' u' complex_ring a1 (pwe (m + 1)) IN
    hecke_functions G' u' complex_ring /\
    hecke_convolution G' u' complex_ring b1 (pwe m) IN
    hecke_functions G' u' complex_ring`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "h6" (MP_TAC o SPECL
       [`a1:B->complex`; `(pwe:num->B->complex) (m + 1)`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "h6" (MP_TAC o SPECL
       [`b1:B->complex`; `(pwe:num->B->complex) m`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `fa:B->complex =
    hecke_convolution G' u' complex_ring a1
      ((pwe:num->B->complex) (m + 1))` THEN
  ABBREV_TAC
   `fb:B->complex =
    hecke_convolution G' u' complex_ring b1 ((pwe:num->B->complex) m)` THEN
  SUBGOAL_THEN
   `(\x:B. (fa:B->complex) x - c * (fb:B->complex) x) =
    (\x. fa x + (\x. --c * fb x) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  USE_THEN "h6" (MP_TAC o SPECL
   [`fa:B->complex`; `\x:B. --c * (fb:B->complex) x`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HECKE_FUNCTIONS_COMPLEX_LMUL THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  USE_THEN "h7" (MP_TAC o SPECL [`--c:complex`; `fb:B->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* PART 3.                                                                   *)
(* The Hecke algebra of a finite product of groups                           *)
(* G i with subgroups u i. The left cosets and the double cosets of the      *)
(* product subgroup are the products of those of the components              *)
(* (LEFT_COSET_PRODUCT_GROUP, RIGHT_COSET_PRODUCT_GROUP and                  *)
(* GROUP_SETMUL_PRODUCT_GROUP of Library/grouptheory.ml), so the tensor      *)
(* z |-> prod_i x i (z i) of Hecke functions is a Hecke function and the     *)
(* indicator of a double coset of the product is the tensor of the           *)
(* indicators of the double cosets of the components.                        *)
(* ========================================================================= *)

(* Membership in a Cartesian product with EXTENSIONAL unfolded.              *)

let IN_CARTESIAN_PRODUCT_ARB = prove
 (`!k s (w:K->A).
        w IN cartesian_product k s <=>
        (!i. ~(i IN k) ==> w i = ARB) /\ (!i. i IN k ==> w i IN s i)`,
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL]);;

let HECKE_FUNCTIONS_PRODUCT_GROUP = prove
 (`!k (G:K->A group) u (x:K->A->complex).
        FINITE k /\ (!i. i IN k ==> u i subgroup_of G i) /\
        (!i. i IN k ==> x i IN hecke_functions (G i) (u i) complex_ring)
        ==> (\z. if z IN group_carrier(product_group k G)
                 then cproduct k (\i. x i (z i)) else Cx(&0)) IN
            hecke_functions (product_group k G) (cartesian_product k u)
                            complex_ring`,
  REPEAT GEN_TAC THEN CBDLP2T_LABEL_HYPS_TAC THEN
  SUBGOAL_THEN
   `!i:K. i IN k
          ==> (!a w:A. a IN u i /\ w IN group_carrier (G i)
                       ==> (x:K->A->complex) i (group_mul (G i) a w) =
                           x i w /\
                           x i (group_mul (G i) w a) = x i w) /\
              FINITE {left_coset (G i) w (u i) | w |
                      w IN group_carrier (G i) /\ ~(x i w = Cx(&0))}`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "h3" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`y:K->A`; `z:K->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K->bool`; `u:K->A->bool`; `G:K->A group`]
      CARTESIAN_PRODUCT_SUBGROUP_OF_PRODUCT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(y:K->A) IN group_carrier (product_group k G)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    SUBGOAL_THEN
     `!i:K. i IN k
            ==> (y:K->A) i IN u i /\ (z:K->A) i IN group_carrier (G i)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(z:K->A) IN group_carrier (product_group k G)` THEN
      UNDISCH_TAC `(y:K->A) IN cartesian_product k u` THEN
      REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT_ARB] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:K` THEN
    DISCH_TAC THEN REWRITE_TAC[PRODUCT_GROUP; RESTRICTION] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "loc" (MP_TAC o SPEC `i:K`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(MP_TAC o SPECL [`(y:K->A) i`; `(z:K->A) i`] o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\c:K->A->bool. cartesian_product k c)
            (cartesian_product k
              (\i. {left_coset ((G:K->A group) i) w (u i) | w |
                    w IN group_carrier (G i) /\
                    ~((x:K->A->complex) i w = Cx(&0))}))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `z:K->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!i:K. i IN k ==> (z:K->A) i IN group_carrier (G i)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(z:K->A) IN group_carrier (product_group k G)` THEN
      REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT_ARB] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `RESTRICTION k
        (\i:K. left_coset ((G:K->A group) i) ((z:K->A) i) (u i))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LEFT_COSET_PRODUCT_GROUP; CARTESIAN_PRODUCT_EQ] THEN
      DISJ2_TAC THEN SIMP_TAC[RESTRICTION];
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN EXISTS_TAC `(z:K->A) i` THEN
      ASM_SIMP_TAC[]]]);;

let HECKE_INDICATOR_PRODUCT_GROUP = prove
 (`!k (G:K->A group) u z.
        FINITE k /\ (!i. i IN k ==> u i subgroup_of G i) /\
        z IN group_carrier(product_group k G)
        ==> hecke_indicator (product_group k G) (cartesian_product k u)
                            complex_ring z =
            (\w. if w IN group_carrier(product_group k G)
                 then cproduct k
                       (\i. hecke_indicator (G i) (u i) complex_ring
                              (z i) (w i))
                 else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:K->A` THEN
  REWRITE_TAC[hecke_indicator; COMPLEX_RING_CLAUSES;
              RIGHT_COSET_PRODUCT_GROUP; GROUP_SETMUL_PRODUCT_GROUP] THEN
  MP_TAC(ISPECL
   [`\i:K. (w:K->A) i IN
           group_setmul (G i) (right_coset (G i) (u i) (z i)) (u i)`;
    `k:K->bool`] CPRODUCT_INDICATOR) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT_ARB] THEN
  SUBGOAL_THEN
   `!i:K. i IN k
          ==> !y:A. y IN group_setmul (G i)
                           (right_coset (G i) (u i) (z i)) (u i)
                    ==> y IN group_carrier (G i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(u:K->A->bool) i SUBSET group_carrier (G i) /\
      (z:K->A) i IN group_carrier (G i)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_SIMP_TAC[];
        UNDISCH_TAC `(z:K->A) IN group_carrier (product_group k G)` THEN
        REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT_ARB] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[IN_DOUBLE_COSET] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `!i:K. ~(i IN k) ==> (w:K->A) i = ARB` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `!i:K. i IN k
          ==> (w:K->A) i IN
              group_setmul (G i) (right_coset (G i) (u i) (z i)) (u i)` THEN
  ASM_REWRITE_TAC[COND_ID] THEN
  SUBGOAL_THEN `!i:K. i IN k ==> (w:K->A) i IN group_carrier (G i)`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* PART 4. A prime q of l above a nonzero prime v of k: the two completion   *)
(* rings, their fields of fractions and the completion maps between them.    *)
(* (For a fibre with one prime these are lemmas of                           *)
(* FLT/cbd_inert_place.ml; here for every prime above v.)                    *)
(* ========================================================================= *)

(* In a discrete valuation ring an irreducible element generates the         *)
(* maximal ideal; an element of valuation 1 is irreducible.                  *)

let CBDLP2T_DVR_IRREDUCIBLE_IDEAL = prove
 (`!(r:A ring) p m.
        DVR r /\ ring_irreducible r p /\ maximal_ideal r m
        ==> ideal_generated r {p} = m`,
  REWRITE_TAC[DVR] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `maximal_ideal r (ideal_generated r {p:A})` MP_TAC THENL
   [ASM_MESON_TAC[RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL]; ALL_TAC] THEN
  UNDISCH_TAC `maximal_ideal r (m:A->bool)` THEN
  ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN MESON_TAC[]);;

let CBDLP2T_DVR_VALUATION_1_IRREDUCIBLE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) m x.
        DVR r /\ field_of_fractions (r,k) h /\ maximal_ideal r m /\
        x IN ring_carrier r /\ ~(x = ring_0 r) /\
        dedekind_valuation (r,k) h m (h x) = &1
        ==> ring_irreducible r x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `q:A` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A`; `m:A->bool`]
    CBDLP2T_DVR_IRREDUCIBLE_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(h:A->B) x IN ring_carrier k /\ ~(h x = ring_0 k) /\
    h q IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `q:A`; `(h:A->B) x`;
                 `1:num`] DVR_VALUATION_UNIT_POW) THEN
  ASM_SIMP_TAC[RING_POW_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `x:A = ring_mul r u q` SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    ASM_MESON_TAC[RING_ASSOCIATES_IRREDUCIBLE; RING_ASSOCIATES_LMUL]]);;

(* A homomorphism (j,f) of pairs (ring, field of fractions) of discrete      *)
(* valuation rings that keeps the valuation: j maps irreducible elements to  *)
(* irreducible elements, and j is an isomorphism if f is one.                *)

let CBDLP2T_DVR_EXTENSION_UNIFORMIZER = prove
 (`!(r:A ring) (k:B ring) (h:A->B) m (r':C ring) (k':D ring) (h':C->D) m'
    (j:A->C) (f:B->D) p.
        DVR r /\ field_of_fractions (r,k) h /\ maximal_ideal r m /\
        DVR r' /\ field_of_fractions (r',k') h' /\ maximal_ideal r' m' /\
        ring_monomorphism (r,r') j /\
        (!x. x IN ring_carrier r ==> f (h x) = h' (j x)) /\
        (!a. a IN ring_carrier k /\ ~(a = ring_0 k)
             ==> dedekind_valuation (r',k') h' m' (f a) =
                 dedekind_valuation (r,k) h m a) /\
        ring_irreducible r p
        ==> ring_irreducible r' (j p)`,
  REPEAT GEN_TAC THEN CBDLP2T_LABEL_HYPS_TAC THEN
  USE_THEN "h10" (ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN `~(p:A = ring_0 r)` ASSUME_TAC THENL
   [USE_THEN "h10" MP_TAC THEN SIMP_TAC[ring_irreducible]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `m:A->bool`]
    CBDLP2T_DVR_IRREDUCIBLE_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  USE_THEN "h2" (STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k) /\
    (j:A->C) p IN ring_carrier r' /\ ~(j p = ring_0 r')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`r':C ring`; `k':D ring`; `h':C->D`; `m':C->bool`]
    CBDLP2T_DVR_VALUATION_1_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "h9" (MP_TAC o SPEC `(h:A->B) p`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "h8" (MP_TAC o SPEC `p:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let CBDLP2T_DVR_EXTENSION_ISOMORPHISM = prove
 (`!(r:A ring) (k:B ring) (h:A->B) m (r':C ring) (k':D ring) (h':C->D) m'
    (j:A->C) (f:B->D).
        DVR r /\ field_of_fractions (r,k) h /\ maximal_ideal r m /\
        DVR r' /\ field_of_fractions (r',k') h' /\ maximal_ideal r' m' /\
        ring_monomorphism (r,r') j /\
        (!x. x IN ring_carrier r ==> f (h x) = h' (j x)) /\
        (!a. a IN ring_carrier k /\ ~(a = ring_0 k)
             ==> dedekind_valuation (r',k') h' m' (f a) =
                 dedekind_valuation (r,k) h m a) /\
        ring_isomorphism (k,k') f
        ==> ring_isomorphism (r,r') j`,
  REPEAT GEN_TAC THEN CBDLP2T_LABEL_HYPS_TAC THEN
  REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  USE_THEN "h1" (X_CHOOSE_TAC `p:A` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  USE_THEN "h4" (X_CHOOSE_TAC `p':C` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `m:A->bool`]
    CBDLP2T_DVR_IRREDUCIBLE_IDEAL) THEN
  MP_TAC(ISPECL [`r':C ring`; `p':C`; `m':C->bool`]
    CBDLP2T_DVR_IRREDUCIBLE_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "int") THEN
  MP_TAC(ISPECL [`r':C ring`; `k':D ring`; `h':C->D`; `p':C`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "int'") THEN
  USE_THEN "h2" (STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  USE_THEN "h5" (STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  USE_THEN "h10" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM])
    THEN
  USE_THEN "h10" (ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(h':C->D) y IN ring_carrier k'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `?a:B. a IN ring_carrier k /\ (f:B->D) a = h' (y:C)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `a:B = ring_0 k` THENL
   [EXISTS_TAC `ring_0 r:A` THEN REWRITE_TAC[RING_0] THEN
    SUBGOAL_THEN `(h':C->D) y = ring_0 k'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_MONOMORPHISM_EQ_0;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  USE_THEN "h9" (MP_TAC o SPEC `a:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `~((h':C->D) y = ring_0 k')` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  USE_THEN "int'" (MP_TAC o SPEC `(h':C->D) y`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h':C->D) y IN IMAGE h' (ring_carrier r')`
   (fun th -> REWRITE_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "int" (MP_TAC o SPEC `a:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= dedekind_valuation (r:A ring,k:B ring) h m a`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_monomorphism (r':C ring,k':D ring) h'` THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* The pair of completions at q above v as such a pair: the data, the        *)
(* valuation (multiplied by the ramification index), the cardinality of the  *)
(* residue field (the power with the residue degree).                        *)

let CBDLP2T_PAIR_COMPLETIONS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (q:B->bool).
        number_field (k:A ring) /\ number_field (l:B ring) /\ ring_homomorphism
          (k,l) (h:A->B) /\ prime_ideal (ring_of_integers k) (v:A->bool) /\ ~(v
          = {ring_0 k}) /\ prime_ideal (ring_of_integers l) q /\ IMAGE h v
          SUBSET q
        ==> DVR (adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)) /\
            field_of_fractions ((adic_completion_ring (ring_of_integers (k:A
              ring)) (v:A->bool)),(fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_fractionate
              (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))
              {a | ring_regular (adic_completion_ring (ring_of_integers k) v)
              a}) /\
            maximal_ideal (adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool)) (ideal_generated (adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)) (IMAGE
              (adic_completion_ring_map (ring_of_integers k) v) v)) /\
            DVR (adic_completion_ring (ring_of_integers (l:B ring))
              (q:B->bool)) /\
            field_of_fractions ((adic_completion_ring (ring_of_integers (l:B
              ring)) (q:B->bool)),(fraction_ring(adic_completion_ring
              (ring_of_integers (l:B ring)) (q:B->bool)))) (ring_fractionate
              (adic_completion_ring (ring_of_integers (l:B ring)) (q:B->bool))
              {a | ring_regular (adic_completion_ring (ring_of_integers l) q)
              a}) /\
            maximal_ideal (adic_completion_ring (ring_of_integers (l:B ring))
              (q:B->bool)) (ideal_generated (adic_completion_ring
              (ring_of_integers (l:B ring)) (q:B->bool)) (IMAGE
              (adic_completion_ring_map (ring_of_integers l) q) q)) /\
            ring_monomorphism ((adic_completion_ring (ring_of_integers (k:A
              ring)) (v:A->bool)),(adic_completion_ring (ring_of_integers (l:B
              ring)) (q:B->bool))) (adic_completion_ring_hom (ring_of_integers
              (l:B ring)) (q:B->bool) (h:A->B)) /\
            (!x. x IN ring_carrier (adic_completion_ring (ring_of_integers (k:A
              ring)) (v:A->bool))
                 ==> (adic_completion_field_hom (ring_of_integers (k:A
                   ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool)
                   (q:B->bool)) ((ring_fractionate (adic_completion_ring
                   (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
                   (adic_completion_ring (ring_of_integers k) v) a}) x) =
                   (ring_fractionate (adic_completion_ring (ring_of_integers
                   (l:B ring)) (q:B->bool)) {a | ring_regular
                   (adic_completion_ring (ring_of_integers l) q) a})
                   ((adic_completion_ring_hom (ring_of_integers (l:B ring))
                   (q:B->bool) (h:A->B)) x)) /\
            (!a. a IN ring_carrier (fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool))) /\ ~(a = ring_0
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))))
                 ==> dedekind_valuation ((adic_completion_ring
                   (ring_of_integers (l:B ring))
                   (q:B->bool)),(fraction_ring(adic_completion_ring
                   (ring_of_integers (l:B ring)) (q:B->bool))))
                   (ring_fractionate (adic_completion_ring (ring_of_integers
                   (l:B ring)) (q:B->bool)) {a | ring_regular
                   (adic_completion_ring (ring_of_integers l) q) a})
                   (ideal_generated (adic_completion_ring (ring_of_integers
                   (l:B ring)) (q:B->bool)) (IMAGE (adic_completion_ring_map
                   (ring_of_integers l) q) q))
                       ((adic_completion_field_hom (ring_of_integers (k:A
                         ring),ring_of_integers (l:B ring)) (h:A->B)
                         (v:A->bool) (q:B->bool)) a) =
                     &(ramification_index (ring_of_integers (k:A
                       ring),ring_of_integers (l:B ring)) (h:A->B) (q:B->bool))
                       *
                     dedekind_valuation ((adic_completion_ring
                       (ring_of_integers (k:A ring))
                       (v:A->bool)),(fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (v:A->bool))))
                       (ring_fractionate (adic_completion_ring
                       (ring_of_integers (k:A ring)) (v:A->bool)) {a |
                       ring_regular (adic_completion_ring (ring_of_integers k)
                       v) a}) (ideal_generated (adic_completion_ring
                       (ring_of_integers (k:A ring)) (v:A->bool)) (IMAGE
                       (adic_completion_ring_map (ring_of_integers k) v) v))
                       a) /\
            ring_monomorphism ((fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring))
              (v:A->bool))),(fraction_ring(adic_completion_ring
              (ring_of_integers (l:B ring)) (q:B->bool))))
              (adic_completion_field_hom (ring_of_integers (k:A
              ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool)
              (q:B->bool)) /\
            CARD(ring_carrier(quotient_ring (adic_completion_ring
              (ring_of_integers (l:B ring)) (q:B->bool)) (ideal_generated
              (adic_completion_ring (ring_of_integers (l:B ring)) (q:B->bool))
              (IMAGE (adic_completion_ring_map (ring_of_integers l) q) q)))) =
            CARD(ring_carrier(quotient_ring (adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)) (ideal_generated
              (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))
              (IMAGE (adic_completion_ring_map (ring_of_integers k) v) v))))
              EXP
            (residue_degree (ring_of_integers (k:A ring),ring_of_integers (l:B
              ring)) (h:A->B) (q:B->bool)) /\
            ~(q = {ring_0 l})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  SUBGOAL_THEN `~(q = {ring_0 (l:B ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(q = {ring_0(ring_of_integers(l:B ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`; `(ring_of_integers (l:B
    ring))`; `h:A->B`; `q:B->bool`; `v:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RING_HOM_MONOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`; `(ring_of_integers (l:B
    ring))`; `h:A->B`; `q:B->bool`; `v:A->bool`;
                 `(fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) (v:A->bool)))`; `(fraction_ring(adic_completion_ring
                   (ring_of_integers (l:B ring)) (q:B->bool)))`;
                   `(adic_completion_field_hom (ring_of_integers (k:A
                   ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool)
                   (q:B->bool))`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[adic_completion_field_hom]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:(num->A->bool)#(num->A->bool)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`; `v:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`(ring_of_integers (l:B ring))`; `q:B->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (adic_completion_ring (ring_of_integers (l:B ring))
     (q:B->bool)) (ideal_generated (adic_completion_ring (ring_of_integers (l:B
     ring)) (q:B->bool)) (IMAGE (adic_completion_ring_map (ring_of_integers l)
     q) q))`; `quotient_ring (ring_of_integers (l:B ring)) (q:B->bool)`]
   ISOMORPHIC_RING_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)) (ideal_generated (adic_completion_ring (ring_of_integers (k:A
     ring)) (v:A->bool)) (IMAGE (adic_completion_ring_map (ring_of_integers k)
     v) v))`; `quotient_ring (ring_of_integers (k:A ring)) (v:A->bool)`]
   ISOMORPHIC_RING_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM ideal_norm] THEN
  MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`; `(ring_of_integers (l:B
    ring))`; `h:A->B`; `q:B->bool`]
    IDEAL_NORM_RESIDUE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MP_TAC(ISPECL
     [`quotient_ring (adic_completion_ring (ring_of_integers (l:B ring))
       (q:B->bool)) (ideal_generated (adic_completion_ring (ring_of_integers
       (l:B ring)) (q:B->bool)) (IMAGE (adic_completion_ring_map
       (ring_of_integers l) q) q))`; `quotient_ring (ring_of_integers (l:B
       ring)) (q:B->bool)`]
     ISOMORPHIC_RING_FINITENESS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* With ramification index 1: irreducible elements stay irreducible, and the *)
(* completion map of the rings is an isomorphism if that of the fields is.   *)

let CBDLP2T_PAIR_UNRAMIFIED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (q:B->bool) pv.
        number_field (k:A ring) /\ number_field (l:B ring) /\ ring_homomorphism
          (k,l) (h:A->B) /\ prime_ideal (ring_of_integers k) (v:A->bool) /\ ~(v
          = {ring_0 k}) /\ prime_ideal (ring_of_integers l) q /\ IMAGE h v
          SUBSET q /\
        (ramification_index (ring_of_integers (k:A ring),ring_of_integers (l:B
          ring)) (h:A->B) (q:B->bool)) = 1 /\ ring_irreducible
          (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) pv
        ==> ring_irreducible (adic_completion_ring (ring_of_integers (l:B
          ring)) (q:B->bool)) ((adic_completion_ring_hom (ring_of_integers (l:B
          ring)) (q:B->bool) (h:A->B)) pv) /\
            CARD(ring_carrier(quotient_ring (adic_completion_ring
              (ring_of_integers (l:B ring)) (q:B->bool))
                   (ideal_generated (adic_completion_ring (ring_of_integers
                     (l:B ring)) (q:B->bool)) {(adic_completion_ring_hom
                     (ring_of_integers (l:B ring)) (q:B->bool) (h:A->B)) pv})))
                     =
            CARD(ring_carrier(quotient_ring (adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool))
                   (ideal_generated (adic_completion_ring (ring_of_integers
                     (k:A ring)) (v:A->bool)) {pv}))) EXP (residue_degree
                     (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                     (h:A->B) (q:B->bool))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    CBDLP2T_PAIR_COMPLETIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_MUL_LID] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_irreducible (adic_completion_ring (ring_of_integers (l:B
    ring)) (q:B->bool)) ((adic_completion_ring_hom (ring_of_integers (l:B
    ring)) (q:B->bool) (h:A->B)) (pv:num->A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`(adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))`;
       `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)))`; `(ring_fractionate (adic_completion_ring
       (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
       (adic_completion_ring (ring_of_integers k) v) a})`; `(ideal_generated
       (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) (IMAGE
       (adic_completion_ring_map (ring_of_integers k) v) v))`;
       `(adic_completion_ring (ring_of_integers (l:B ring)) (q:B->bool))`;
      `(fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        (q:B->bool)))`; `(ring_fractionate (adic_completion_ring
        (ring_of_integers (l:B ring)) (q:B->bool)) {a | ring_regular
        (adic_completion_ring (ring_of_integers l) q) a})`; `(ideal_generated
        (adic_completion_ring (ring_of_integers (l:B ring)) (q:B->bool)) (IMAGE
        (adic_completion_ring_map (ring_of_integers l) q) q))`;
        `(adic_completion_ring_hom (ring_of_integers (l:B ring)) (q:B->bool)
        (h:A->B))`; `(adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool) (q:B->bool))`]
     CBDLP2T_DVR_EXTENSION_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
    (v:A->bool))`; `pv:num->A->bool`; `(ideal_generated (adic_completion_ring
    (ring_of_integers (k:A ring)) (v:A->bool)) (IMAGE (adic_completion_ring_map
    (ring_of_integers k) v) v))`]
    CBDLP2T_DVR_IRREDUCIBLE_IDEAL) THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (l:B ring))
    (q:B->bool))`; `(adic_completion_ring_hom (ring_of_integers (l:B ring))
    (q:B->bool) (h:A->B)) (pv:num->A->bool)`; `(ideal_generated
    (adic_completion_ring (ring_of_integers (l:B ring)) (q:B->bool)) (IMAGE
    (adic_completion_ring_map (ring_of_integers l) q) q))`]
    CBDLP2T_DVR_IRREDUCIBLE_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[]);;

let CBDLP2T_PAIR_ISOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (q:B->bool).
        number_field (k:A ring) /\ number_field (l:B ring) /\ ring_homomorphism
          (k,l) (h:A->B) /\ prime_ideal (ring_of_integers k) (v:A->bool) /\ ~(v
          = {ring_0 k}) /\ prime_ideal (ring_of_integers l) q /\ IMAGE h v
          SUBSET q /\
        (ramification_index (ring_of_integers (k:A ring),ring_of_integers (l:B
          ring)) (h:A->B) (q:B->bool)) = 1 /\
        ring_isomorphism ((fraction_ring(adic_completion_ring (ring_of_integers
          (k:A ring)) (v:A->bool))),(fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) (q:B->bool))))
          (adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool) (q:B->bool))
        ==> ring_isomorphism ((adic_completion_ring (ring_of_integers (k:A
          ring)) (v:A->bool)),(adic_completion_ring (ring_of_integers (l:B
          ring)) (q:B->bool))) (adic_completion_ring_hom (ring_of_integers (l:B
          ring)) (q:B->bool) (h:A->B))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    CBDLP2T_PAIR_COMPLETIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_MUL_LID] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))`;
     `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)))`; `(ring_fractionate (adic_completion_ring (ring_of_integers
     (k:A ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
     (ring_of_integers k) v) a})`; `(ideal_generated (adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool)) (IMAGE
     (adic_completion_ring_map (ring_of_integers k) v) v))`;
     `(adic_completion_ring (ring_of_integers (l:B ring)) (q:B->bool))`;
     `(fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
     (q:B->bool)))`;
    `(ring_fractionate (adic_completion_ring (ring_of_integers (l:B ring))
      (q:B->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers l)
      q) a})`; `(ideal_generated (adic_completion_ring (ring_of_integers (l:B
      ring)) (q:B->bool)) (IMAGE (adic_completion_ring_map (ring_of_integers l)
      q) q))`; `(adic_completion_ring_hom (ring_of_integers (l:B ring))
      (q:B->bool) (h:A->B))`; `(adic_completion_field_hom (ring_of_integers
      (k:A ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool)
      (q:B->bool))`]
   CBDLP2T_DVR_EXTENSION_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 5. The spherical Hecke algebra at a nonzero prime v of k: the facts  *)
(* used below (FLT/cbd_ann_finite.ml), the three clauses of the power        *)
(* sums for ANY irreducible element of the completed ring, and               *)
(* LP_SPLIT_TRANSPORT.                                                       *)
(* ========================================================================= *)

let CBDLP2T_PLACE = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k})
        ==> (local_integral_set (k:A ring) (v:A->bool)) subgroup_of
          (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool))):
          (((num->A->bool)#(num->A->bool)->bool)^2^2)group) /\
            (!y. y IN group_carrier (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))): (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
                 ==> (hecke_indicator (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) (v:A->bool))):
                   (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
                   (local_integral_set (k:A ring) (v:A->bool)) complex_ring) y
                   IN (hecke_functions (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) (v:A->bool))):
                   (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
                   (local_integral_set (k:A ring) (v:A->bool)) complex_ring))
                   /\
            (!f1 f2. f1 IN (hecke_functions (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))): (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
              (local_integral_set (k:A ring) (v:A->bool)) complex_ring) /\ f2
              IN (hecke_functions (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))): (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
              (local_integral_set (k:A ring) (v:A->bool)) complex_ring)
                     ==> (hecke_convolution (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool))):
                       (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
                       (local_integral_set (k:A ring) (v:A->bool))
                       complex_ring) f1 f2 = (hecke_convolution
                       (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) (v:A->bool))):
                       (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
                       (local_integral_set (k:A ring) (v:A->bool))
                       complex_ring) f2 f1) /\
            DVR (adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool)) /\
            field_of_fractions ((adic_completion_ring (ring_of_integers (k:A
              ring)) (v:A->bool)),(fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_fractionate
              (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))
              {a | ring_regular (adic_completion_ring (ring_of_integers k) v)
              a}) /\
            IMAGE (ring_matrix_map (ring_fractionate (adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
              (adic_completion_ring (ring_of_integers k) v) a}))
                  (group_carrier(general_linear_group (adic_completion_ring
                    (ring_of_integers (k:A ring)) (v:A->bool)))) =
            (local_integral_set (k:A ring) (v:A->bool))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] ANN_PLACE_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 1 cs) THEN
    ASSUME_TAC(SYM(el 4 cs))) THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] CBDANN2_PLACE_CT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`f1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
    (v:A->bool))`; `(fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (v:A->bool)))`; `(ring_fractionate (adic_completion_ring
    (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
    (adic_completion_ring (ring_of_integers k) v) a})`; `complex_ring`;
                 `f1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
                   `f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
    GL2_LOCAL_HECKE_MUL_COMM) THEN
  ASM_REWRITE_TAC[]);;

let CBDLP2T_POWER_SUM_CLAUSES = prove
 (`!(k:A ring) (v:A->bool) pv.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\ ring_irreducible (adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)) pv
        ==> (cbd_hecke_power_sum (k:A ring) (v:A->bool)) 0 =
            (\x. Cx(&2) * (hecke_indicator (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))): (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
              (local_integral_set (k:A ring) (v:A->bool)) complex_ring)
              (group_id (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))): (((num->A->bool)#(num->A->bool)->bool)^2^2)group))
              x) /\
            (cbd_hecke_power_sum (k:A ring) (v:A->bool)) 1 = (hecke_indicator
              (general_linear_group (fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool))):
              (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
              (local_integral_set (k:A ring) (v:A->bool)) complex_ring)
              (ring_mat2 ((ring_fractionate (adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
              (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))))) /\
            (!i. (cbd_hecke_power_sum (k:A ring) (v:A->bool)) (i + 2) =
                 (\x. (hecke_convolution (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) (v:A->bool))):
                   (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
                   (local_integral_set (k:A ring) (v:A->bool)) complex_ring)
                   ((hecke_indicator (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) (v:A->bool))):
                   (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
                   (local_integral_set (k:A ring) (v:A->bool)) complex_ring)
                   (ring_mat2 ((ring_fractionate (adic_completion_ring
                   (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
                   (adic_completion_ring (ring_of_integers k) v) a}) pv)
                   (ring_0 (fraction_ring(adic_completion_ring
                   (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_0
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) (v:A->bool)))) (ring_1
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) (v:A->bool))))))
                        ((cbd_hecke_power_sum (k:A ring) (v:A->bool)) (i + 1))
                          x -
                      Cx(&(CARD(ring_carrier(quotient_ring
                        (adic_completion_ring (ring_of_integers (k:A ring))
                        (v:A->bool)) (ideal_generated (adic_completion_ring
                        (ring_of_integers (k:A ring)) (v:A->bool)) {pv}))))) *
                      (hecke_convolution (general_linear_group
                        (fraction_ring(adic_completion_ring (ring_of_integers
                        (k:A ring)) (v:A->bool))):
                        (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
                        (local_integral_set (k:A ring) (v:A->bool))
                        complex_ring) ((hecke_indicator (general_linear_group
                        (fraction_ring(adic_completion_ring (ring_of_integers
                        (k:A ring)) (v:A->bool))):
                        (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
                        (local_integral_set (k:A ring) (v:A->bool))
                        complex_ring) (ring_mat2 ((ring_fractionate
                        (adic_completion_ring (ring_of_integers (k:A ring))
                        (v:A->bool)) {a | ring_regular (adic_completion_ring
                        (ring_of_integers k) v) a}) pv) (ring_0
                        (fraction_ring(adic_completion_ring (ring_of_integers
                        (k:A ring)) (v:A->bool)))) (ring_0
                        (fraction_ring(adic_completion_ring (ring_of_integers
                        (k:A ring)) (v:A->bool)))) ((ring_fractionate
                        (adic_completion_ring (ring_of_integers (k:A ring))
                        (v:A->bool)) {a | ring_regular (adic_completion_ring
                        (ring_of_integers k) v) a}) pv)))
                        ((cbd_hecke_power_sum (k:A ring) (v:A->bool)) i) x)) /\
            (!m. (cbd_hecke_power_sum (k:A ring) (v:A->bool)) m IN
              (hecke_functions (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))): (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
              (local_integral_set (k:A ring) (v:A->bool)) complex_ring)) /\
            (ring_mat2 ((ring_fractionate (adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
              (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))))) IN group_carrier (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))): (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
              /\
            (ring_mat2 ((ring_fractionate (adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
              (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
              (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))
              {a | ring_regular (adic_completion_ring (ring_of_integers k) v)
              a}) pv)) IN group_carrier (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool))):
              (((num->A->bool)#(num->A->bool)->bool)^2^2)group)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP2T_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
    (v:A->bool))`; `(fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (v:A->bool)))`; `(ring_fractionate (adic_completion_ring
    (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
    (adic_completion_ring (ring_of_integers k) v) a})`; `pv:num->A->bool`]
    CBDANN2_DATUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`; `pv:num->A->bool`]
    CBDANN2_PLACE_ASSOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ANN_POWER_SUM_CLAUSES; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                  RING_0; RING_UNIT_1] THEN
  GEN_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`; `m:num`] ANN_POWER_SUM_SPHERICAL) THEN
  ASM_REWRITE_TAC[cbd_local_spherical]);;

(* ------------------------------------------------------------------------- *)
(* LP_SPLIT_TRANSPORT. A prime v with more than one prime above it splits    *)
(* completely: e = f = 1 and the completion map hm of the fields at q        *)
(* above v is an isomorphism, so the completion map j of the rings is one    *)
(* (CBDLP2T_PAIR_ISOMORPHISM), hm o H = H' o j gives the image of the        *)
(* integral points, and the pullback of the power sums at q has the three    *)
(* clauses at v for an irreducible pv (CBDLP2T_POWER_SUM_CLAUSES_PULLBACK;   *)
(* the clauses at q for j pv; the residue fields have the same number of     *)
(* elements): ANN_POWER_SUM_UNIQUE.                                          *)
(* ------------------------------------------------------------------------- *)

let LP_SPLIT_TRANSPORT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (Q:B->bool).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     Q IN prime_fibre (k,l) h v
     ==> group_isomorphism
           (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) v)),
            general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers l) Q)))
           (ring_matrix_map
              (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h v Q)
            :((num->A->bool)#(num->A->bool)->bool)^2^2
             ->((num->B->bool)#(num->B->bool)->bool)^2^2) /\
         IMAGE (ring_matrix_map
                  (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h v Q)
                :((num->A->bool)#(num->A->bool)->bool)^2^2
                 ->((num->B->bool)#(num->B->bool)->bool)^2^2)
               (local_integral_set k v) =
         local_integral_set l Q /\
         (!m. (\g. if g IN group_carrier
                            (general_linear_group
                               (fraction_ring
                                  (adic_completion_ring
                                     (ring_of_integers k) v)))
                   then cbd_hecke_power_sum l Q m
                          (ring_matrix_map
                             (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l)
                                h v Q) g)
                   else Cx(&0)) =
              cbd_hecke_power_sum k v m)`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `q:B->bool`] THEN
  REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `q:B->bool`] PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) (q:B->bool) /\ IMAGE (h:A->B) v SUBSET q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
    SIMP_TAC[prime_fibre; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    ADIC_COMPLETION_FIELD_HOM_ISOMORPHISM_DEGREE_1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    CBDLP2T_PAIR_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    CBDLP2T_PAIR_COMPLETIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "cmp" (el 7 cs) THEN ASSUME_TAC(el 11 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP2T_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 3 cs) THEN
    LABEL_TAC "fv" (el 5 cs)) THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] CBDLP2T_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "indq" (el 1 cs) THEN LABEL_TAC "fq" (el 5 cs)) THEN
  SUBGOAL_THEN
   `group_isomorphism ((general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool))):
     (((num->A->bool)#(num->A->bool)->bool)^2^2)group),(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
     (q:B->bool))): (((num->B->bool)#(num->B->bool)->bool)^2^2)group))
     (ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
     ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool) (q:B->bool)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
     ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool) (q:B->bool)))
     (local_integral_set (k:A ring) (v:A->bool)) = (local_integral_set (l:B
     ring) (q:B->bool))`
  ASSUME_TAC THENL
   [USE_THEN "fv" (SUBST1_TAC o SYM) THEN
    USE_THEN "fq" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_map (adic_completion_ring_hom (ring_of_integers (l:B
       ring)) (q:B->bool) (h:A->B)))
            (group_carrier(general_linear_group (adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)):
                           ((num->A->bool)^2^2)group)) =
      group_carrier(general_linear_group (adic_completion_ring
        (ring_of_integers (l:B ring)) (q:B->bool)))`
    (SUBST1_TAC o SYM) THENL
     [MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool))`; `(adic_completion_ring (ring_of_integers (l:B ring))
       (q:B->bool))`; `(adic_completion_ring_hom (ring_of_integers (l:B ring))
       (q:B->bool) (h:A->B))`]
       (INST_TYPE [`:2`,`:N`] GROUP_ISOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[GROUP_ISOMORPHISM];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f1:A->B) x = f2 x)
      ==> IMAGE f1 s = IMAGE f2 s`) THEN
    REWRITE_TAC[o_THM] THEN X_GEN_TAC `m:(num->A->bool)^2^2` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix (adic_completion_ring (ring_of_integers (k:A
      ring)) (v:A->bool)) (m:(num->A->bool)^2^2)`
    ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_matrix_map (\x. (ring_fractionate (adic_completion_ring
       (ring_of_integers (l:B ring)) (q:B->bool)) {a | ring_regular
       (adic_completion_ring (ring_of_integers l) q) a})
       ((adic_completion_ring_hom (ring_of_integers (l:B ring)) (q:B->bool)
       (h:A->B)) x))
                      (m:(num->A->bool)^2^2):((num->B->bool)#(num->B->bool)->
                        bool)^2^2` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `pv:num->A->bool` o
    MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`;
                 `pv:num->A->bool`] CBDLP2T_PAIR_UNRAMIFIED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[EXP_1] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `pv:num->A->bool`]
    CBDLP2T_POWER_SUM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    ASSUME_TAC(el 4 cs) THEN ASSUME_TAC(el 5 cs)) THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`; `(adic_completion_ring_hom
    (ring_of_integers (l:B ring)) (q:B->bool) (h:A->B)) (pv:num->A->bool)`]
    CBDLP2T_POWER_SUM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism ((fraction_ring(adic_completion_ring (ring_of_integers
     (k:A ring)) (v:A->bool))),(fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) (q:B->bool)))) (adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
     (v:A->bool) (q:B->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  SUBGOAL_THEN
   `ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
     ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool) (q:B->bool))
     (ring_mat2 ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A
     ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
     (ring_of_integers k) v) a}) pv) (ring_0
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool))))) =
    (ring_mat2 ((ring_fractionate (adic_completion_ring (ring_of_integers (l:B
      ring)) (q:B->bool)) {a | ring_regular (adic_completion_ring
      (ring_of_integers l) q) a}) ((adic_completion_ring_hom (ring_of_integers
      (l:B ring)) (q:B->bool) (h:A->B)) pv)) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
      (q:B->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (q:B->bool))))
               (ring_1 (fraction_ring(adic_completion_ring (ring_of_integers
                 (l:B ring))
                 (q:B->bool)))):((num->B->bool)#(num->B->bool)->bool)^2^2) /\
    ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool) (q:B->bool))
      (ring_mat2 ((ring_fractionate (adic_completion_ring (ring_of_integers
      (k:A ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
      (ring_of_integers k) v) a}) pv) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers k) v) a}) pv)) =
    (ring_mat2 ((ring_fractionate (adic_completion_ring (ring_of_integers (l:B
      ring)) (q:B->bool)) {a | ring_regular (adic_completion_ring
      (ring_of_integers l) q) a}) ((adic_completion_ring_hom (ring_of_integers
      (l:B ring)) (q:B->bool) (h:A->B)) pv)) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
      (q:B->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (q:B->bool))))
               ((ring_fractionate (adic_completion_ring (ring_of_integers (l:B
                 ring)) (q:B->bool)) {a | ring_regular (adic_completion_ring
                 (ring_of_integers l) q) a}) ((adic_completion_ring_hom
                 (ring_of_integers (l:B ring)) (q:B->bool) (h:A->B))
                 pv)):((num->B->bool)#(num->B->bool)->bool)^2^2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(hecke_indicator (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) (q:B->bool))):
     (((num->B->bool)#(num->B->bool)->bool)^2^2)group) (local_integral_set (l:B
     ring) (q:B->bool)) complex_ring) (ring_mat2 ((ring_fractionate
     (adic_completion_ring (ring_of_integers (l:B ring)) (q:B->bool)) {a |
     ring_regular (adic_completion_ring (ring_of_integers l) q) a})
     ((adic_completion_ring_hom (ring_of_integers (l:B ring)) (q:B->bool)
     (h:A->B)) pv)) (ring_0 (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) (q:B->bool))))
                  (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
                    (l:B ring)) (q:B->bool)))) (ring_1
                    (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                    ring)) (q:B->bool))))) IN (hecke_functions
                    (general_linear_group (fraction_ring(adic_completion_ring
                    (ring_of_integers (l:B ring)) (q:B->bool))):
                    (((num->B->bool)#(num->B->bool)->bool)^2^2)group)
                    (local_integral_set (l:B ring) (q:B->bool)) complex_ring)
                    /\
    (hecke_indicator (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (q:B->bool))):
      (((num->B->bool)#(num->B->bool)->bool)^2^2)group) (local_integral_set
      (l:B ring) (q:B->bool)) complex_ring) (ring_mat2 ((ring_fractionate
      (adic_completion_ring (ring_of_integers (l:B ring)) (q:B->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers l) q) a})
      ((adic_completion_ring_hom (ring_of_integers (l:B ring)) (q:B->bool)
      (h:A->B)) pv)) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (q:B->bool))))
                  (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
                    (l:B ring)) (q:B->bool)))) ((ring_fractionate
                    (adic_completion_ring (ring_of_integers (l:B ring))
                    (q:B->bool)) {a | ring_regular (adic_completion_ring
                    (ring_of_integers l) q) a}) ((adic_completion_ring_hom
                    (ring_of_integers (l:B ring)) (q:B->bool) (h:A->B)) pv)))
                    IN (hecke_functions (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                    ring)) (q:B->bool))):
                    (((num->B->bool)#(num->B->bool)->bool)^2^2)group)
                    (local_integral_set (l:B ring) (q:B->bool)) complex_ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "indq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool))):
     (((num->A->bool)#(num->A->bool)->bool)^2^2)group)`; `(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
     (q:B->bool))): (((num->B->bool)#(num->B->bool)->bool)^2^2)group)`;
     `ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
     ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool)
     (q:B->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2->((num->B->bool)#
     (num->B->bool)->bool)^2^2`;
    `(local_integral_set (k:A ring) (v:A->bool))`; `(ring_mat2
      ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)) {a | ring_regular (adic_completion_ring (ring_of_integers k)
      v) a}) pv) (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
      (k:A ring)) (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))))`; `(ring_mat2 ((ring_fractionate (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers k) v) a}) pv))`;
      `Cx(&(CARD(ring_carrier(quotient_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) (ideal_generated
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))
      {pv})))))`;
    `(cbd_hecke_power_sum (l:B ring) (q:B->bool))`]
      CBDLP2T_POWER_SUM_CLAUSES_PULLBACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `pv:num->A->bool`;
    `\(m:num) (y:((num->A->bool)#(num->A->bool)->bool)^2^2).
        if y IN group_carrier (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool))): (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
        then (cbd_hecke_power_sum (l:B ring) (q:B->bool)) m (ring_matrix_map
          (adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers (l:B ring)) (h:A->B) (v:A->bool) (q:B->bool))
          y) else Cx(&0)`]
   ANN_POWER_SUM_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]));;

(* ========================================================================= *)
(* PART 6. The fibre ring above a nonzero prime v of k. GL2 of the fibre     *)
(* ring is the product of the GL2 of the completions above v by the map      *)
(* theta of the components (COMPLETION_FIBRE_GL_PRODUCT), the semilocal      *)
(* integral points are the product of the local ones                         *)
(* (SEMILOCAL_INTEGRAL_SET_PRODUCT), and cbd_fibre_tensor is the pullback    *)
(* along theta of the tensor on the product group.                           *)
(* ========================================================================= *)

let CBDLP2T_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
        number_field (k:A ring) /\ number_field (l:B ring) /\ ring_homomorphism
          (k,l) (h:A->B) /\ prime_ideal (ring_of_integers k) (v:A->bool) /\ ~(v
          = {ring_0 k})
        ==> FINITE (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)) /\
            (!q. q IN (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
                 ==> prime_ideal (ring_of_integers l) q /\
                     ~(q = {ring_0 l})) /\
            (!q. q IN (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
              ==> (local_integral_set (l:B ring) (q:B->bool)) subgroup_of
              (general_linear_group (fraction_ring(adic_completion_ring
              (ring_of_integers (l:B ring)) (q:B->bool))):
              (((num->B->bool)#(num->B->bool)->bool)^2^2)group)) /\
            group_isomorphism ((general_linear_group (completion_fibre (k:A
              ring,l:B ring) (h:A->B) (v:A->bool)):
              (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group),
              (product_group (prime_fibre (k:A ring,l:B ring) (h:A->B)
              (v:A->bool)) (\q:B->bool. (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
              q)): (((num->B->bool)#(num->B->bool)->bool)^2^2)group))))
              (\x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
              RESTRICTION (prime_fibre (k:A ring,l:B ring) (h:A->B)
              (v:A->bool)) (\q:B->bool. (ring_matrix_map (\y. y q) x:
              ((num->B->bool)#(num->B->bool)->bool)^2^2))) /\
            (!x. x IN (semilocal_integral_set (k:A ring,l:B ring) (h:A->B)
              (v:A->bool)) <=>
                 x IN group_carrier (general_linear_group (completion_fibre
                   (k:A ring,l:B ring) (h:A->B) (v:A->bool)):
                   (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
                   /\
                 !q. q IN (prime_fibre (k:A ring,l:B ring) (h:A->B)
                   (v:A->bool)) ==> (ring_matrix_map (\y. y q)
                   (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
                   ((num->B->bool)#(num->B->bool)->bool)^2^2) IN
                   local_integral_set l q) /\
            IMAGE (\x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
              RESTRICTION (prime_fibre (k:A ring,l:B ring) (h:A->B)
              (v:A->bool)) (\q:B->bool. (ring_matrix_map (\y. y q) x:
              ((num->B->bool)#(num->B->bool)->bool)^2^2)))
              (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
              = (cartesian_product (prime_fibre (k:A ring,l:B ring) (h:A->B)
              (v:A->bool)) (\q:B->bool. local_integral_set (l:B ring) q)) /\
            (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
              subgroup_of (general_linear_group (completion_fibre (k:A ring,l:B
              ring) (h:A->B) (v:A->bool)):
              (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) /\
            (!q. q IN (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
                 ==> group_homomorphism ((general_linear_group
                   (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)):
                   (((B->bool)->(num->B->bool)#(num->B->bool)->
                   bool)^2^2)group),(general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                   ring)) (q:B->bool))):
                   (((num->B->bool)#(num->B->bool)->bool)^2^2)group))
                       (ring_matrix_map (\y. y q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
        ==> prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l})`
  (LABEL_TAC "pr") THENL
   [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC PRIME_FIBRE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
    ==> (local_integral_set (l:B ring) (q:B->bool)) subgroup_of
    (general_linear_group (fraction_ring(adic_completion_ring (ring_of_integers
    (l:B ring)) (q:B->bool))):
    (((num->B->bool)#(num->B->bool)->bool)^2^2)group)`
  (LABEL_TAC "sgq") THENL
   [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] CBDLP2T_PLACE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_GL_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "iso" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!x. x IN (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
     <=>
        x IN group_carrier (general_linear_group (completion_fibre (k:A
          ring,l:B ring) (h:A->B) (v:A->bool)):
          (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) /\
        !q. q IN (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)) ==>
          (ring_matrix_map (\y. y q)
          (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
          ((num->B->bool)#(num->B->bool)->bool)^2^2) IN local_integral_set (l:B
          ring) q`
  (LABEL_TAC "inE") THENL
   [ASM_SIMP_TAC[SEMILOCAL_INTEGRAL_SET_PRODUCT; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
    RESTRICTION (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
    (\q:B->bool. (ring_matrix_map (\y. y q) x:
    ((num->B->bool)#(num->B->bool)->bool)^2^2))) (semilocal_integral_set (k:A
    ring,l:B ring) (h:A->B) (v:A->bool)) = (cartesian_product (prime_fibre (k:A
    ring,l:B ring) (h:A->B) (v:A->bool)) (\q:B->bool. local_integral_set (l:B
    ring) q))` (LABEL_TAC "img") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_CARTESIAN_PRODUCT]
       THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `z:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2` THEN
      DISCH_TAC THEN
    SUBGOAL_THEN `(z:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2) IN
      group_carrier (product_group (prime_fibre (k:A ring,l:B ring) (h:A->B)
      (v:A->bool)) (\q:B->bool. (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q)):
      (((num->B->bool)#(num->B->bool)->bool)^2^2)group)))` MP_TAC THENL
     [POP_ASSUM MP_TAC THEN
      REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT_ARB] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      USE_THEN "sgq" (MP_TAC o SPEC `q:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "iso" (SUBST1_TAC o SYM o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
      ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `(z:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2) IN
      (cartesian_product (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
      (\q:B->bool. local_integral_set (l:B ring) q))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool)) = {x |
       x IN group_carrier (general_linear_group (completion_fibre (k:A ring,l:B
       ring) (h:A->B) (v:A->bool)):
       (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) /\
       (\x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2. RESTRICTION
       (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)) (\q:B->bool.
       (ring_matrix_map (\y. y q) x:
       ((num->B->bool)#(num->B->bool)->bool)^2^2))) x IN (cartesian_product
       (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)) (\q:B->bool.
       local_integral_set (l:B ring) q))}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT]
       THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `(product_group (prime_fibre (k:A ring,l:B ring) (h:A->B)
        (v:A->bool)) (\q:B->bool. (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q)):
        (((num->B->bool)#(num->B->bool)->bool)^2^2)group)))` THEN CONJ_TAC
        THENL
       [MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[CARTESIAN_PRODUCT_SUBGROUP_OF_PRODUCT_GROUP] THEN
        ASM_SIMP_TAC[]]];
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MP_TAC(ISPECL
     [`\q:B->bool. fraction_ring(adic_completion_ring
                     (ring_of_integers (l:B ring)) q)`;
      `(prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`; `q:B->bool`]
        RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[]]);;

(* cbd_fibre_tensor as a pullback along theta.                               *)

let CBDLP2T_FIBRE_TENSOR_PULLBACK = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
        number_field (k:A ring) /\ number_field (l:B ring) /\ ring_homomorphism
          (k,l) (h:A->B) /\ prime_ideal (ring_of_integers k) (v:A->bool) /\ ~(v
          = {ring_0 k})
        ==> !x. (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool)) x =
                (\y. if y IN group_carrier (general_linear_group
                  (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)):
                  (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
                     then (\z. if z IN group_carrier (product_group
                       (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
                       (\q:B->bool. (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (l:B ring)) q)):
                       (((num->B->bool)#(num->B->bool)->bool)^2^2)group))) then
                       cproduct (prime_fibre (k:A ring,l:B ring) (h:A->B)
                       (v:A->bool)) (\q. x q (z q)) else Cx(&0))
                       ((\x:((B->bool)->(num->B->bool)#(num->B->bool)->
                       bool)^2^2. RESTRICTION (prime_fibre (k:A ring,l:B ring)
                       (h:A->B) (v:A->bool)) (\q:B->bool. (ring_matrix_map (\y.
                       y q) x: ((num->B->bool)#(num->B->bool)->bool)^2^2))) y)
                       else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    CBDLP2T_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  X_GEN_TAC `x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`
    THEN
  REWRITE_TAC[cbd_fibre_tensor; FUN_EQ_THM] THEN X_GEN_TAC
    `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

(* The fibre tensor of spherical functions is spherical.                     *)

let CBDLP2T_FIBRE_TENSOR_SPHERICAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) x.
        number_field (k:A ring) /\ number_field (l:B ring) /\ ring_homomorphism
          (k,l) (h:A->B) /\ prime_ideal (ring_of_integers k) (v:A->bool) /\ ~(v
          = {ring_0 k}) /\ (!q. q IN (prime_fibre (k:A ring,l:B ring) (h:A->B)
          (v:A->bool)) ==> x q IN cbd_local_spherical l q)
        ==> (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool)) x IN
          (hecke_functions (general_linear_group (completion_fibre (k:A
          ring,l:B ring) (h:A->B) (v:A->bool)):
          (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
          (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
          complex_ring)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cbd_local_spherical]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    CBDLP2T_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 2 cs) THEN ASSUME_TAC(el 3 cs) THEN
    ASSUME_TAC(el 5 cs) THEN ASSUME_TAC(el 6 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    CBDLP2T_FIBRE_TENSOR_PULLBACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]
    THEN
  MP_TAC(ISPECL
   [`(general_linear_group (completion_fibre (k:A ring,l:B ring) (h:A->B)
     (v:A->bool)):
     (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)`;
     `(product_group (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
     (\q:B->bool. (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) q)):
     (((num->B->bool)#(num->B->bool)->bool)^2^2)group)))`;
     `(\x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2. RESTRICTION
     (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)) (\q:B->bool.
     (ring_matrix_map (\y. y q) x:
     ((num->B->bool)#(num->B->bool)->bool)^2^2)))`; `(semilocal_integral_set
     (k:A ring,l:B ring) (h:A->B) (v:A->bool))`; `complex_ring`;
    `(\z. if z IN group_carrier (product_group (prime_fibre (k:A ring,l:B ring)
      (h:A->B) (v:A->bool)) (\q:B->bool. (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q)):
      (((num->B->bool)#(num->B->bool)->bool)^2^2)group))) then cproduct
      (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)) (\q. x q (z q))
      else
      Cx(&0)):((B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2)->complex`]
      HECKE_FUNCTIONS_PULLBACK) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`(prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`; `(\q:B->bool.
     (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) q)):
     (((num->B->bool)#(num->B->bool)->bool)^2^2)group))`; `(\q:B->bool.
     local_integral_set (l:B ring) q)`;
     `x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`]
   HECKE_FUNCTIONS_PRODUCT_GROUP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LP_FIBRE_TENSOR_CONVOLUTION. The first part is                            *)
(* CBDLP2T_FIBRE_TENSOR_SPHERICAL. For the second part both convolutions     *)
(* are Haar integrals (HAAR_MEASURE_INTEGRAL_HECKE_CONVOLUTION; the          *)
(* integral points have measure 1), and semilocal_haar integrates a product  *)
(* of functions of the components as the product of the integrals for        *)
(* local_haar (SEMILOCAL_HAAR_INTEGRAL_CPRODUCT).                            *)
(* ------------------------------------------------------------------------- *)

let LP_FIBRE_TENSOR_CONVOLUTION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
   (x1:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)
   (x2:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     (!Q. Q IN prime_fibre (k,l) h v
          ==> x1 Q IN cbd_local_spherical l Q /\
              x2 Q IN cbd_local_spherical l Q)
     ==> cbd_fibre_tensor (k,l) h v x1 IN
         cbd_semilocal_spherical (k,l) h v /\
         cbd_fibre_tensor (k,l) h v
           (\Q. hecke_convolution
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers l) Q)))
                  (local_integral_set l Q) complex_ring (x1 Q) (x2 Q)) =
         hecke_convolution
           (general_linear_group (completion_fibre (k,l) h v))
           (semilocal_integral_set (k,l) h v) complex_ring
           (cbd_fibre_tensor (k,l) h v x1)
           (cbd_fibre_tensor (k,l) h v x2)`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `x1:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
      `x2:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `x1:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
                   complex`]
    CBDLP2T_FIBRE_TENSOR_SPHERICAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `x2:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
                   complex`]
    CBDLP2T_FIBRE_TENSOR_SPHERICAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[cbd_semilocal_spherical] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cbd_local_spherical]) THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(MATCH_MP HECKE_FUNCTIONS_LEFT_INVARIANT th)
    with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    CBDLP2T_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN LABEL_TAC "pr" (el 1 cs) THEN
    LABEL_TAC "sgq" (el 2 cs) THEN ASSUME_TAC(el 6 cs) THEN
    LABEL_TAC "hom" (el 7 cs)) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC
    `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  ASM_CASES_TAC `(y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
    group_carrier (general_linear_group (completion_fibre (k:A ring,l:B ring)
    (h:A->B) (v:A->bool)):
    (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cbd_fibre_tensor; hecke_convolution;
                    COMPLEX_RING_CLAUSES]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SEMILOCAL_HAAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `measure_carrier (semilocal_haar (k:A ring,l:B ring) (h:A->B) v) =
    group_carrier (general_linear_group (completion_fibre (k:A ring,l:B ring)
      (h:A->B) (v:A->bool)):
      (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SIMP_TAC[left_invariant_measure];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`(semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))`;
     `(cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool))
     (x1:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)`;
    `(cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool))
      (x2:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)`;
      `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`] o
   MATCH_MP (REWRITE_RULE[IMP_CONJ]
     HAAR_MEASURE_INTEGRAL_HECKE_CONVOLUTION)) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!q. q IN (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
        ==> (ring_matrix_map (\y. y q)
          (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
          ((num->B->bool)#(num->B->bool)->bool)^2^2) IN group_carrier
          (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) (q:B->bool))):
          (((num->B->bool)#(num->B->bool)->bool)^2^2)group) /\
            measure_integrable (local_haar (l:B ring) q)
             (\z.
               (x1:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
               complex) q z *
                  (x2:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
                    complex) q
                   (group_mul (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                     ring)) (q:B->bool))):
                     (((num->B->bool)#(num->B->bool)->bool)^2^2)group)
                     (group_inv (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                     ring)) (q:B->bool))):
                     (((num->B->bool)#(num->B->bool)->bool)^2^2)group) z)
                     (ring_matrix_map (\y. y q)
                     (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
                     ((num->B->bool)#(num->B->bool)->bool)^2^2))) /\
            measure_integral (local_haar l q)
             (\z. x1 q z *
                  x2 q (group_mul (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                    ring)) (q:B->bool))):
                    (((num->B->bool)#(num->B->bool)->bool)^2^2)group)
                    (group_inv (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                    ring)) (q:B->bool))):
                    (((num->B->bool)#(num->B->bool)->bool)^2^2)group) z)
                    (ring_matrix_map (\y. y q)
                    (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
                    ((num->B->bool)#(num->B->bool)->bool)^2^2))) =
            (hecke_convolution (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
              (q:B->bool))): (((num->B->bool)#(num->B->bool)->bool)^2^2)group)
              (local_integral_set (l:B ring) (q:B->bool)) complex_ring) (x1 q)
              (x2 q) (ring_matrix_map (\y. y q)
              (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
              ((num->B->bool)#(num->B->bool)->bool)^2^2)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "sgq" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `(ring_matrix_map (\y. y q)
      (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
      ((num->B->bool)#(num->B->bool)->bool)^2^2) IN group_carrier
      (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (q:B->bool))):
      (((num->B->bool)#(num->B->bool)->bool)^2^2)group)` ASSUME_TAC THENL
     [USE_THEN "hom" (MP_TAC o SPEC `q:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] ANN_PLACE_DATUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> let cs = CONJUNCTS th in
      ASSUME_TAC(el 6 cs) THEN ASSUME_TAC(el 5 cs)) THEN
    MP_TAC(ISPECL [`l:B ring`; `q:B->bool`]
      COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `(x1:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) q IN
       (hecke_functions (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
       (q:B->bool))): (((num->B->bool)#(num->B->bool)->bool)^2^2)group)
       (local_integral_set (l:B ring) (q:B->bool)) complex_ring) /\
      (x2:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) q IN
        (hecke_functions (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        (q:B->bool))): (((num->B->bool)#(num->B->bool)->bool)^2^2)group)
        (local_integral_set (l:B ring) (q:B->bool)) complex_ring)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EVERY_ASSUM(fun th ->
      try ASSUME_TAC(MATCH_MP HECKE_FUNCTIONS_LEFT_INVARIANT th)
      with Failure _ -> ALL_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`(local_integral_set (l:B ring) (q:B->bool))`;
       `(x1:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) q`;
      `(x2:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) q`;
        `(ring_matrix_map (\y. y q)
        (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
        ((num->B->bool)#(num->B->bool)->bool)^2^2)`] o
     MATCH_MP (REWRITE_RULE[IMP_CONJ]
       HAAR_MEASURE_INTEGRAL_HECKE_CONVOLUTION)) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `\(q:B->bool) (z:((num->B->bool)#(num->B->bool)->bool)^2^2).
        (x1:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) q z
          *
        (x2:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) q
          (group_mul (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) (q:B->bool))):
            (((num->B->bool)#(num->B->bool)->bool)^2^2)group) (group_inv
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) (q:B->bool))):
            (((num->B->bool)#(num->B->bool)->bool)^2^2)group) z)
            (ring_matrix_map (\y. y q)
            (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
            ((num->B->bool)#(num->B->bool)->bool)^2^2))`]
   SEMILOCAL_HAAR_INTEGRAL_CPRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[cbd_fibre_tensor] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    W(fun (asl,w) ->
      SUBGOAL_THEN (mk_eq(lhand w,rand(concl th))) SUBST1_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:B->bool` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[];
        ALL_TAC]) THEN
    SUBST1_TAC(SYM th)) THEN
  W(fun (asl,w) ->
    let lt,rt = dest_eq w in
    MP_TAC(ISPECL [rand(rator lt); rand lt; rand rt]
      MEASURE_INTEGRAL_EQ_ON)) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC
    `z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN DISCH_TAC
    THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; CPRODUCT_MUL] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
  X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  USE_THEN "hom" (MP_TAC o SPEC `q:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV]);;

(* The indicator of a double coset of the fibre group is the fibre tensor of *)
(* the indicators of the double cosets of the components.                    *)

let CBDLP2T_FIBRE_INDICATOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) z.
        number_field (k:A ring) /\ number_field (l:B ring) /\ ring_homomorphism
          (k,l) (h:A->B) /\ prime_ideal (ring_of_integers k) (v:A->bool) /\ ~(v
          = {ring_0 k}) /\ z IN group_carrier (general_linear_group
          (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)):
          (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
        ==> (hecke_indicator (general_linear_group (completion_fibre (k:A
          ring,l:B ring) (h:A->B) (v:A->bool)):
          (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
          (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
          complex_ring) z = (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B)
          (v:A->bool)) (\q. (hecke_indicator (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
          (q:B->bool))): (((num->B->bool)#(num->B->bool)->bool)^2^2)group)
          (local_integral_set (l:B ring) (q:B->bool)) complex_ring)
          (ring_matrix_map (\y. y q)
          (z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
          ((num->B->bool)#(num->B->bool)->bool)^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    CBDLP2T_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 2 cs) THEN ASSUME_TAC(el 3 cs) THEN
    ASSUME_TAC(el 5 cs) THEN ASSUME_TAC(el 6 cs)) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (general_linear_group (completion_fibre (k:A
     ring,l:B ring) (h:A->B) (v:A->bool)):
     (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
        ==> RESTRICTION (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
          (\q:B->bool. (ring_matrix_map (\y. y q)
          (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
          ((num->B->bool)#(num->B->bool)->bool)^2^2)) IN group_carrier
          (product_group (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
          (\q:B->bool. (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
          q)): (((num->B->bool)#(num->B->bool)->bool)^2^2)group)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(general_linear_group (completion_fibre (k:A ring,l:B ring)
    (h:A->B) (v:A->bool)):
    (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)`;
    `(product_group (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))
    (\q:B->bool. (general_linear_group (fraction_ring(adic_completion_ring
    (ring_of_integers (l:B ring)) q)):
    (((num->B->bool)#(num->B->bool)->bool)^2^2)group)))`;
    `(\x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2. RESTRICTION
    (prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)) (\q:B->bool.
    (ring_matrix_map (\y. y q) x:
    ((num->B->bool)#(num->B->bool)->bool)^2^2)))`; `(semilocal_integral_set
    (k:A ring,l:B ring) (h:A->B) (v:A->bool))`; `complex_ring`;
    `z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
    HECKE_INDICATOR_PULLBACK) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`(prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`; `(\q:B->bool.
     (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) q)):
     (((num->B->bool)#(num->B->bool)->bool)^2^2)group))`; `(\q:B->bool.
     local_integral_set (l:B ring) q)`; `RESTRICTION (prime_fibre (k:A ring,l:B
     ring) (h:A->B) (v:A->bool)) (\q:B->bool. (ring_matrix_map (\y. y q)
     (z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
     ((num->B->bool)#(num->B->bool)->bool)^2^2))`]
   HECKE_INDICATOR_PRODUCT_GROUP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[cbd_fibre_tensor; FUN_EQ_THM] THEN X_GEN_TAC
    `w:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* LP_SEMILOCAL_SPHERICAL_SUM. A spherical function of the fibre ring is a   *)
(* finite sum of multiples of indicators of double cosets                    *)
(* (HECKE_FUNCTIONS_VSUM_INDICATORS), each of which is a fibre tensor of     *)
(* indicators; the coefficient is put into the factor at one prime q0 above  *)
(* v (there is one: NUMBER_FIELD_PRIME_IDEALS_ABOVE).                        *)
(* ------------------------------------------------------------------------- *)

(* So the indicators of the double cosets of the fibre group are spherical.  *)

let CBDLP2T_FIBRE_INDICATOR_SPHERICAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) z.
        number_field (k:A ring) /\ number_field (l:B ring) /\ ring_homomorphism
          (k,l) (h:A->B) /\ prime_ideal (ring_of_integers k) (v:A->bool) /\ ~(v
          = {ring_0 k}) /\ z IN group_carrier (general_linear_group
          (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)):
          (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) ==>
          (hecke_indicator (general_linear_group (completion_fibre (k:A
          ring,l:B ring) (h:A->B) (v:A->bool)):
          (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
          (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
          complex_ring) z IN (hecke_functions (general_linear_group
          (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)):
          (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
          (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
          complex_ring)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
    CBDLP2T_FIBRE_INDICATOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CBDLP2T_FIBRE_TENSOR_SPHERICAL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[cbd_local_spherical] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    CBDLP2T_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "pr" (el 1 cs) THEN LABEL_TAC "hom" (el 7 cs)) THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] CBDLP2T_PLACE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
  USE_THEN "hom" (MP_TAC o SPEC `q:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 7. LP_INERT_POWER_SUM_BASE_CHANGE. One prime w above v, unramified.  *)
(* The component at w is a group isomorphism pi of GL2 of the fibre ring     *)
(* onto GL2 of the completion at w that maps the semilocal integral points   *)
(* onto the local ones, and the fibre tensor of the power sums at w is       *)
(* their pullback along pi: by CBDLP2T_POWER_SUM_CLAUSES_PULLBACK it has the *)
(* three clauses in the Hecke algebra of the fibre ring for the images of    *)
(* diag(pv,1) and diag(pv,pv) under completion_fibre_hom (their components   *)
(* at w are these matrices for the irreducible element j pv; the residue     *)
(* field at w has q^n elements, n the degree = the residue degree). A map b  *)
(* with the six properties carries this sequence to the sequence with the    *)
(* recursion of i |-> pw(n i) at v (CBDLP2T_BASE_CHANGE_POWER_SUMS), which   *)
(* is the product rule CBDLP2T_POWER_SUM_PRODUCT_RULE for the central        *)
(* element diag(pv,pv).                                                      *)
(* ========================================================================= *)

let LP_INERT_POWER_SUM_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w:B->bool) pp
   (b:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)
      ->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) m.
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     prime_fibre (k,l) h v = {w} /\
     ramification_index (ring_of_integers k,ring_of_integers l) h w = 1 /\
     ring_irreducible (adic_completion_ring (ring_of_integers k) v) pp /\
     (!f. f IN cbd_semilocal_spherical (k,l) h v
          ==> b f IN cbd_local_spherical k v) /\
     (!f1 f2. f1 IN cbd_semilocal_spherical (k,l) h v /\
              f2 IN cbd_semilocal_spherical (k,l) h v
              ==> b (\x. f1 x + f2 x) = (\x. b f1 x + b f2 x) /\
                  b (hecke_convolution
                       (general_linear_group (completion_fibre (k,l) h v))
                       (semilocal_integral_set (k,l) h v) complex_ring
                       f1 f2) =
                  hecke_convolution
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
                    (local_integral_set k v) complex_ring (b f1) (b f2)) /\
     (!a f. f IN cbd_semilocal_spherical (k,l) h v
            ==> b (\x. a * f x) = (\x. a * b f x)) /\
     b (hecke_indicator
          (general_linear_group (completion_fibre (k,l) h v))
          (semilocal_integral_set (k,l) h v) complex_ring
          (group_id (general_linear_group (completion_fibre (k,l) h v)))) =
     hecke_indicator
       (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
       (local_integral_set k v) complex_ring
       (group_id
         (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) v)))) /\
     b (hecke_indicator
          (general_linear_group (completion_fibre (k,l) h v))
          (semilocal_integral_set (k,l) h v) complex_ring
          (ring_matrix_map (completion_fibre_hom (k,l) h v)
             (ring_mat2
                (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) v)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) v) a}
                   pp)
                (ring_0
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v)))
                (ring_0
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v)))
                (ring_1
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v)))))) =
     cbd_hecke_power_sum k v (extension_degree (k,l) h) /\
     b (hecke_indicator
          (general_linear_group (completion_fibre (k,l) h v))
          (semilocal_integral_set (k,l) h v) complex_ring
          (ring_matrix_map (completion_fibre_hom (k,l) h v)
             (ring_mat2
                (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) v)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) v) a}
                   pp)
                (ring_0
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v)))
                (ring_0
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v)))
                (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) v)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) v) a}
                   pp)))) =
     hecke_indicator
       (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
       (local_integral_set k v) complex_ring
       (ring_mat2
          (ring_pow
             (fraction_ring(adic_completion_ring (ring_of_integers k) v))
             (ring_fractionate
                (adic_completion_ring (ring_of_integers k) v)
                {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) v) a} pp)
             (extension_degree (k,l) h))
          (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          (ring_pow
             (fraction_ring(adic_completion_ring (ring_of_integers k) v))
             (ring_fractionate
                (adic_completion_ring (ring_of_integers k) v)
                {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) v) a} pp)
             (extension_degree (k,l) h)))
     ==> b (cbd_fibre_tensor (k,l) h v (\Q. cbd_hecke_power_sum l Q m)) =
         cbd_hecke_power_sum k v (extension_degree (k,l) h * m)`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `w:B->bool`;
    `pv:num->A->bool`;
      `b:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)->
      ((num->A->bool)#(num->A->bool)->bool)^2^2->complex`; `m:num`] THEN
  REWRITE_TAC[cbd_cyclic_extension] THEN CBDLP2T_LABEL_HYPS_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cbd_semilocal_spherical]) THEN
  SUBGOAL_THEN `(w:B->bool) IN (prime_fibre (k:A ring,l:B ring) (h:A->B)
    (v:A->bool))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) (w:B->bool) /\ IMAGE (h:A->B) v SUBSET w`
  STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN SIMP_TAC[prime_fibre; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    CBDLP2T_PAIR_COMPLETIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "cmp" (el 7 cs) THEN ASSUME_TAC(el 9 cs) THEN
    ASSUME_TAC(el 11 cs)) THEN
  SUBGOAL_THEN `(residue_degree (ring_of_integers (k:A ring),ring_of_integers
    (l:B ring)) (h:A->B) (w:B->bool)) = (extension_degree (k:A ring,l:B ring)
    (h:A->B))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `w:B->bool`]
      NUMBER_FIELD_RESIDUE_DEGREE_EQ_EXTENSION_DEGREE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "h10" MP_TAC THEN REWRITE_TAC[prime_fibre];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`;
                 `pv:num->A->bool`] CBDLP2T_PAIR_UNRAMIFIED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDLP2T_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "sgv" (el 0 cs) THEN LABEL_TAC "indv" (el 1 cs) THEN
    LABEL_TAC "commv" (el 2 cs) THEN ASSUME_TAC(el 3 cs) THEN
    ASSUME_TAC(el 4 cs)) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`] CBDLP2T_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "sgw" (el 0 cs) THEN LABEL_TAC "indw" (el 1 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `pv:num->A->bool`]
    CBDLP2T_POWER_SUM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "v0" (el 0 cs) THEN LABEL_TAC "v1" (el 1 cs) THEN
    LABEL_TAC "v2" (el 2 cs) THEN ASSUME_TAC(el 4 cs) THEN
    ASSUME_TAC(el 5 cs)) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `(adic_completion_ring_hom
    (ring_of_integers (l:B ring)) (w:B->bool) (h:A->B)) (pv:num->A->bool)`]
    CBDLP2T_POWER_SUM_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "w0" (el 0 cs) THEN LABEL_TAC "w1" (el 1 cs) THEN
    LABEL_TAC "w2" (el 2 cs) THEN LABEL_TAC "wsph" (el 3 cs) THEN
    ASSUME_TAC(el 4 cs) THEN ASSUME_TAC(el 5 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    CBDLP2T_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN LABEL_TAC "pr" (el 1 cs) THEN
    LABEL_TAC "inE" (el 4 cs) THEN ASSUME_TAC(el 6 cs)) THEN
  SUBGOAL_THEN
   `group_isomorphism ((general_linear_group (completion_fibre (k:A ring,l:B
     ring) (h:A->B) (v:A->bool)):
     (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group),
     (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) (w:B->bool))):
     (((num->B->bool)#(num->B->bool)->bool)^2^2)group))
      (ring_matrix_map (\y. y
        w):((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->((num->B->
        bool)#(num->B->bool)->bool)^2^2)`
  (LABEL_TAC "piso") THENL
   [REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MP_TAC(ISPECL
     [`\q:B->bool. fraction_ring(adic_completion_ring
                     (ring_of_integers (l:B ring)) q)`;
      `w:B->bool`] RING_ISOMORPHISM_PRODUCT_PROJECTION) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_map (\y. y
     w):((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->((num->B->bool)#
     (num->B->bool)->bool)^2^2) (semilocal_integral_set (k:A ring,l:B ring)
     (h:A->B) (v:A->bool)) = (local_integral_set (l:B ring) (w:B->bool))`
  (LABEL_TAC "pimg") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC
       `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
      USE_THEN "inE" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_SING];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC
      `y:((num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(y:((num->B->bool)#(num->B->bool)->bool)^2^2) IN
      group_carrier (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (w:B->bool))):
      (((num->B->bool)#(num->B->bool)->bool)^2^2)group)` MP_TAC THENL
     [USE_THEN "sgw" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "piso" (SUBST1_TAC o SYM o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
      ASM_REWRITE_TAC[] THEN
    USE_THEN "inE" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[IN_SING] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(y:((num->B->bool)#(num->B->bool)->bool)^2^2) IN
      (local_integral_set (l:B ring) (w:B->bool))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool)) (\q.
     (cbd_hecke_power_sum (l:B ring) (q:B->bool)) i) =
            (\y. if y IN group_carrier (general_linear_group (completion_fibre
              (k:A ring,l:B ring) (h:A->B) (v:A->bool)):
              (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
                 then (cbd_hecke_power_sum (l:B ring) (w:B->bool)) i
                   (ring_matrix_map (\y. y w)
                   (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2):
                   ((num->B->bool)#(num->B->bool)->bool)^2^2) else Cx(&0))`
  (LABEL_TAC "tp") THENL
   [GEN_TAC THEN REWRITE_TAC[cbd_fibre_tensor] THEN
    ASM_REWRITE_TAC[CPRODUCT_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B)
    (v:A->bool)) (\q. (cbd_hecke_power_sum (l:B ring) (q:B->bool)) i) IN
    (hecke_functions (general_linear_group (completion_fibre (k:A ring,l:B
    ring) (h:A->B) (v:A->bool)):
    (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
    (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
    complex_ring)`
  (LABEL_TAC "tsph") THENL
   [GEN_TAC THEN MATCH_MP_TAC CBDLP2T_FIBRE_TENSOR_SPHERICAL THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `q:B->bool = w` SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    MATCH_MP_TAC ANN_POWER_SUM_SPHERICAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
     (v:A->bool)) (ring_mat2 ((ring_fractionate (adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
     (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool))))) IN group_carrier (general_linear_group (completion_fibre
     (k:A ring,l:B ring) (h:A->B) (v:A->bool)):
     (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) /\
    ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
      (v:A->bool)) (ring_mat2 ((ring_fractionate (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers k) v) a}) pv)) IN
      group_carrier (general_linear_group (completion_fibre (k:A ring,l:B ring)
      (h:A->B) (v:A->bool)):
      (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  USE_THEN "h12" (ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_matrix_map (\y. y w)
      (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
        (v:A->bool)) (ring_mat2 ((ring_fractionate (adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
        (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool))))):((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) =
    (ring_mat2 ((ring_fractionate (adic_completion_ring (ring_of_integers (l:B
      ring)) (w:B->bool)) {a | ring_regular (adic_completion_ring
      (ring_of_integers l) w) a}) ((adic_completion_ring_hom (ring_of_integers
      (l:B ring)) (w:B->bool) (h:A->B)) pv)) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (w:B->bool))))
               (ring_1 (fraction_ring(adic_completion_ring (ring_of_integers
                 (l:B ring))
                 (w:B->bool)))):((num->B->bool)#(num->B->bool)->bool)^2^2) /\
    ring_matrix_map (\y. y w)
      (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
        (v:A->bool)) (ring_mat2 ((ring_fractionate (adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
        (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
        (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
        ring_regular (adic_completion_ring (ring_of_integers k) v) a})
        pv)):((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) =
    (ring_mat2 ((ring_fractionate (adic_completion_ring (ring_of_integers (l:B
      ring)) (w:B->bool)) {a | ring_regular (adic_completion_ring
      (ring_of_integers l) w) a}) ((adic_completion_ring_hom (ring_of_integers
      (l:B ring)) (w:B->bool) (h:A->B)) pv)) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
      (w:B->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (w:B->bool))))
               ((ring_fractionate (adic_completion_ring (ring_of_integers (l:B
                 ring)) (w:B->bool)) {a | ring_regular (adic_completion_ring
                 (ring_of_integers l) w) a}) ((adic_completion_ring_hom
                 (ring_of_integers (l:B ring)) (w:B->bool) (h:A->B))
                 pv)):((num->B->bool)#(num->B->bool)->bool)^2^2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2; completion_fibre_hom; RESTRICTION;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hecke_indicator (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) (w:B->bool))):
     (((num->B->bool)#(num->B->bool)->bool)^2^2)group) (local_integral_set (l:B
     ring) (w:B->bool)) complex_ring) (ring_mat2 ((ring_fractionate
     (adic_completion_ring (ring_of_integers (l:B ring)) (w:B->bool)) {a |
     ring_regular (adic_completion_ring (ring_of_integers l) w) a})
     ((adic_completion_ring_hom (ring_of_integers (l:B ring)) (w:B->bool)
     (h:A->B)) pv)) (ring_0 (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) (w:B->bool))))
                  (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
                    (l:B ring)) (w:B->bool)))) (ring_1
                    (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                    ring)) (w:B->bool))))) IN (hecke_functions
                    (general_linear_group (fraction_ring(adic_completion_ring
                    (ring_of_integers (l:B ring)) (w:B->bool))):
                    (((num->B->bool)#(num->B->bool)->bool)^2^2)group)
                    (local_integral_set (l:B ring) (w:B->bool)) complex_ring)
                    /\
    (hecke_indicator (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (w:B->bool))):
      (((num->B->bool)#(num->B->bool)->bool)^2^2)group) (local_integral_set
      (l:B ring) (w:B->bool)) complex_ring) (ring_mat2 ((ring_fractionate
      (adic_completion_ring (ring_of_integers (l:B ring)) (w:B->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers l) w) a})
      ((adic_completion_ring_hom (ring_of_integers (l:B ring)) (w:B->bool)
      (h:A->B)) pv)) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (w:B->bool))))
                  (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
                    (l:B ring)) (w:B->bool)))) ((ring_fractionate
                    (adic_completion_ring (ring_of_integers (l:B ring))
                    (w:B->bool)) {a | ring_regular (adic_completion_ring
                    (ring_of_integers l) w) a}) ((adic_completion_ring_hom
                    (ring_of_integers (l:B ring)) (w:B->bool) (h:A->B)) pv)))
                    IN (hecke_functions (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                    ring)) (w:B->bool))):
                    (((num->B->bool)#(num->B->bool)->bool)^2^2)group)
                    (local_integral_set (l:B ring) (w:B->bool)) complex_ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "indw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group (completion_fibre (k:A ring,l:B ring) (h:A->B)
     (v:A->bool)):
     (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)`;
     `(general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) (w:B->bool))):
     (((num->B->bool)#(num->B->bool)->bool)^2^2)group)`; `ring_matrix_map (\y.
     y
     w):((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->((num->B->bool)#
     (num->B->bool)->bool)^2^2`;
    `(semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))`;
      `ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
      (v:A->bool)) (ring_mat2 ((ring_fractionate (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))))):((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) (h:A->B)
      (v:A->bool)) (ring_mat2 ((ring_fractionate (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers k) v) a})
      pv)):((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `Cx(&(CARD(ring_carrier(quotient_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) (ideal_generated
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))
      {pv}))))) pow (extension_degree (k:A ring,l:B ring) (h:A->B))`;
      `(cbd_hecke_power_sum (l:B ring) (w:B->bool))`]
   CBDLP2T_POWER_SUM_CLAUSES_PULLBACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM CX_POW; REAL_OF_NUM_POW]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "c0" (el 0 cs) THEN LABEL_TAC "c1" (el 1 cs) THEN
    LABEL_TAC "c2" (el 2 cs)) THEN
  REMOVE_THEN "w0" (K ALL_TAC) THEN REMOVE_THEN "w1" (K ALL_TAC) THEN
  REMOVE_THEN "w2" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring))
    (v:A->bool))`; `(fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (v:A->bool)))`; `(ring_fractionate (adic_completion_ring
    (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
    (adic_completion_ring (ring_of_integers k) v) a})`; `pv:num->A->bool`]
    CBDANN2_DATUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool))): (((num->A->bool)#(num->A->bool)->bool)^2^2)group)
        ==> group_mul (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool))):
          (((num->A->bool)#(num->A->bool)->bool)^2^2)group) (ring_mat2
          ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A
          ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
          (ring_of_integers k) v) a}) pv) (ring_0
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
          (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
          ring_regular (adic_completion_ring (ring_of_integers k) v) a}) pv)) x
          =
            group_mul (general_linear_group (fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool))):
              (((num->A->bool)#(num->A->bool)->bool)^2^2)group) x (ring_mat2
              ((ring_fractionate (adic_completion_ring (ring_of_integers (k:A
              ring)) (v:A->bool)) {a | ring_regular (adic_completion_ring
              (ring_of_integers k) v) a}) pv) (ring_0
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
              (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))
              {a | ring_regular (adic_completion_ring (ring_of_integers k) v)
              a}) pv))`
  (LABEL_TAC "cen") THENL
   [REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool))):
     (((num->A->bool)#(num->A->bool)->bool)^2^2)group)`; `(local_integral_set
     (k:A ring) (v:A->bool))`; `(ring_mat2 ((ring_fractionate
     (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
     ring_regular (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)))))`; `(ring_mat2 ((ring_fractionate (adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
     (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
     (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
     ring_regular (adic_completion_ring (ring_of_integers k) v) a}) pv))`;
    `Cx(&(CARD(ring_carrier(quotient_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) (ideal_generated
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))
      {pv})))))`; `(cbd_hecke_power_sum (k:A ring) (v:A->bool))`]
      CBDLP2T_POWER_SUM_PRODUCT_RULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "pr2" o SPEC `(extension_degree (k:A ring,l:B ring)
    (h:A->B))`) THEN
  REMOVE_THEN "v1" (K ALL_TAC) THEN REMOVE_THEN "v2" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (v:A->bool)))`; `(ring_fractionate (adic_completion_ring
    (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
    (adic_completion_ring (ring_of_integers k) v) a}) (pv:num->A->bool)`;
    `(extension_degree (k:A ring,l:B ring) (h:A->B))`]
    GROUP_POW_GENERAL_LINEAR_GROUP_SCALAR_MAT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(hecke_indicator (general_linear_group (completion_fibre (k:A ring,l:B
     ring) (h:A->B) (v:A->bool)):
     (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
     (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
     complex_ring) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring)
     (h:A->B) (v:A->bool)) (ring_mat2 ((ring_fractionate (adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
     (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (v:A->bool)))))) IN (hecke_functions (general_linear_group
     (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)):
     (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
     (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
     complex_ring) /\
    (hecke_indicator (general_linear_group (completion_fibre (k:A ring,l:B
      ring) (h:A->B) (v:A->bool)):
      (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
      (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
      complex_ring) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring)
      (h:A->B) (v:A->bool)) (ring_mat2 ((ring_fractionate (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers k) v) a}) pv))) IN
      (hecke_functions (general_linear_group (completion_fibre (k:A ring,l:B
      ring) (h:A->B) (v:A->bool)):
      (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
      (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
      complex_ring) /\
    (hecke_indicator (general_linear_group (completion_fibre (k:A ring,l:B
      ring) (h:A->B) (v:A->bool)):
      (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
      (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
      complex_ring) (group_id (general_linear_group (completion_fibre (k:A
      ring,l:B ring) (h:A->B) (v:A->bool)):
      (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)) IN
      (hecke_functions (general_linear_group (completion_fibre (k:A ring,l:B
      ring) (h:A->B) (v:A->bool)):
      (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
      (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
      complex_ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC CBDLP2T_FIBRE_INDICATOR_SPHERICAL THEN
    ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group (completion_fibre (k:A ring,l:B ring) (h:A->B)
     (v:A->bool)):
     (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)`;
     `(semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))`;
     `(general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (v:A->bool))):
     (((num->A->bool)#(num->A->bool)->bool)^2^2)group)`; `(local_integral_set
     (k:A ring) (v:A->bool))`;
    `b:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)->
      ((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `(hecke_indicator (general_linear_group (completion_fibre (k:A ring,l:B
      ring) (h:A->B) (v:A->bool)):
      (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
      (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
      complex_ring) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring)
      (h:A->B) (v:A->bool)) (ring_mat2 ((ring_fractionate (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) (ring_1
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool))))))`;
    `(hecke_indicator (general_linear_group (completion_fibre (k:A ring,l:B
      ring) (h:A->B) (v:A->bool)):
      (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
      (semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (v:A->bool))
      complex_ring) (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring)
      (h:A->B) (v:A->bool)) (ring_mat2 ((ring_fractionate (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) v) a}) pv) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))) ((ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) {a |
      ring_regular (adic_completion_ring (ring_of_integers k) v) a}) pv)))`;
    `Cx(&(CARD(ring_carrier(quotient_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)) (ideal_generated
      (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool))
      {pv}))))) pow (extension_degree (k:A ring,l:B ring) (h:A->B))`;
    `\i:num. (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool)) (\q.
      (cbd_hecke_power_sum (l:B ring) (q:B->bool)) i)`;
    `\i:num. (cbd_hecke_power_sum (k:A ring) (v:A->bool)) ((extension_degree
      (k:A ring,l:B ring) (h:A->B)) * i)`]
   CBDLP2T_BASE_CHANGE_POWER_SUMS) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

the_interface := cbd_lp_transport_saved_interface;;
type_invention_error := cbd_lp_transport_saved_tie;;
