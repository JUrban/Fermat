(* ========================================================================= *)
(* Smoothness tools at the infinite places for adelic GL2, over              *)
(* FLT/archadelic.ml and FLT/glinfadeleopen.ml: a real spanning family of    *)
(* the infinite adeles of a number field, the inverse of x + t u in GL2 of   *)
(* the infinite adeles as x' - t x'ux' + t^2 R(t) with R bounded near 0, a   *)
(* local Lipschitz bound for a function on GL2 whose directional             *)
(* derivatives along all lines are continuous, and the chain rule along      *)
(* curves x + t v + t^2 R(t) (Frechet style from the Lipschitz bound,        *)
(* without a C1 => Frechet lemma).                                           *)
(*                                                                           *)
(* These are helper results for a later theorem in FLT/spectralleaves.ml.    *)
(* No new definitions; no overloads, no infix or priority changes.           *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/glinfadeleopen.ml";;

(* ------------------------------------------------------------------------- *)
(* Every component of a ring matrix is in the carrier (any index).           *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_COMPONENT_IN_CARRIER = prove
 (`!(r:A ring) (m:A^N^M). ring_matrix r m ==> !i j. m$i$j IN ring_carrier r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  SUBGOAL_THEN `?k. 1 <= k /\ k <= dimindex(:M) /\ !z:(A^N)^M. z$i = z$k`
  STRIP_ASSUME_TAC THENL [MATCH_ACCEPT_TAC FINITE_INDEX_INRANGE; ALL_TAC] THEN
  SUBGOAL_THEN `?h. 1 <= h /\ h <= dimindex(:N) /\ !z:A^N. z$j = z$h`
  STRIP_ASSUME_TAC THENL [MATCH_ACCEPT_TAC FINITE_INDEX_INRANGE; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A pointwise "for small t" property over a finite set holds uniformly.     *)
(* ------------------------------------------------------------------------- *)

let FINITE_UNIFORM_EPSILON = prove
 (`!(s:C->bool) (P:C->real->bool).
     FINITE s /\
     (!g. g IN s ==> ?e. &0 < e /\ !t. abs t < e ==> P g t)
     ==> ?e. &0 < e /\ !g t. g IN s /\ abs t < e ==> P g t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `ee:C->real` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  EXISTS_TAC `inf((&1) INSERT IMAGE (ee:C->real) s)` THEN
  MP_TAC(ISPEC `(&1) INSERT IMAGE (ee:C->real) s` INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY] THEN
  REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_INSERT; IN_IMAGE] THEN
  STRIP_TAC THEN CONJ_TAC THEN
  ASM_SMT_TAC[REAL_LT_01; REAL_LTE_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Entries of a 2x2 matrix of infinite adeles given by RESTRICTION lambdas.  *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_MATRIX_ENTRY = prove
 (`!(l:B ring) (h:num->num->(B->complex)->complex) i j g.
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ g IN complex_embeddings l
     ==> (((lambda i j. RESTRICTION (complex_embeddings l) (h i j))
           :((B->complex)->complex)^2^2)$i$j) g = h i j g`,
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Equality of two such matrices is entrywise pointwise equality.            *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_MATRIX_EQ_POINTWISE = prove
 (`!(l:B ring) (h1:num->num->(B->complex)->complex) h2.
     ((lambda i j. RESTRICTION (complex_embeddings l) (h1 i j))
      :((B->complex)->complex)^2^2) =
     (lambda i j. RESTRICTION (complex_embeddings l) (h2 i j)) <=>
     !i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
             g IN complex_embeddings l ==> h1 i j g = h2 i j g`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [CART_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [CART_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IMP_CONJ; RIGHT_FORALL_IMP_THM]);;

(* ------------------------------------------------------------------------- *)
(* Entries of the inverse in GL2 of the infinite adeles (2x2 adjugate).      *)
(* ------------------------------------------------------------------------- *)

let GL_INFINITE_ADELE_INVERSE_ENTRIES = prove
 (`!(l:B ring) (y:((B->complex)->complex)^2^2) (g:B->complex).
     y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     g IN complex_embeddings l
     ==> ~((y$1$1) g * (y$2$2) g - (y$1$2) g * (y$2$1) g = Cx(&0)) /\
         ((ring_matrix_inv (infinite_adele_ring l) y)$1$1) g =
         inv((y$1$1) g * (y$2$2) g - (y$1$2) g * (y$2$1) g) * (y$2$2) g /\
         ((ring_matrix_inv (infinite_adele_ring l) y)$1$2) g =
         inv((y$1$1) g * (y$2$2) g - (y$1$2) g * (y$2$1) g) * --((y$1$2) g) /\
         ((ring_matrix_inv (infinite_adele_ring l) y)$2$1) g =
         inv((y$1$1) g * (y$2$2) g - (y$1$2) g * (y$2$1) g) * --((y$2$1) g) /\
         ((ring_matrix_inv (infinite_adele_ring l) y)$2$2) g =
         inv((y$1$1) g * (y$2$2) g - (y$1$2) g * (y$2$1) g) * (y$1$1) g`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun (v,i,j) ->
    ABBREV_TAC (mk_eq(mk_var(v,`:(B->complex)->complex`),
      vsubst [mk_small_numeral i,`i:num`; mk_small_numeral j,`j:num`]
       `(y:((B->complex)->complex)^2^2)$i$j`)))
   [("a",1,1); ("b",1,2); ("c",2,1); ("d",2,2)] THEN
  SUBGOAL_THEN `y:((B->complex)->complex)^2^2 = ring_mat2 a b c d`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"; "d"] THEN
    REWRITE_TAC[GSYM RING_MAT2_EXPAND];
    ALL_TAC] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN
   `(ring_sub (infinite_adele_ring l) (ring_mul (infinite_adele_ring l) a d)
      (ring_mul (infinite_adele_ring l) b c):(B->complex)->complex) g =
    a g * d g - b g * c g`
  MP_TAC THENL
   [ASM_SIMP_TAC[INFINITE_ADELE_RING_SUB; INFINITE_ADELE_RING; RESTRICTION];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_unit (infinite_adele_ring l)
     (ring_sub (infinite_adele_ring l) (ring_mul (infinite_adele_ring l) a d)
       (ring_mul (infinite_adele_ring l) b c):(B->complex)->complex)` THEN
  SPEC_TAC
   (`ring_sub (infinite_adele_ring l) (ring_mul (infinite_adele_ring l) a d)
      (ring_mul (infinite_adele_ring l) b c):(B->complex)->complex`,
    `D:(B->complex)->complex`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~((D:(B->complex)->complex) g = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_INFINITE_ADELE]; ALL_TAC] THEN
  ASM_SIMP_TAC[INFINITE_ADELE_RING_INV_EVAL; INFINITE_ADELE_RING;
               RESTRICTION] THEN
  UNDISCH_TAC `~((D:(B->complex)->complex) g = Cx(&0))` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A real spanning family of the infinite adeles of a number field.          *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_REAL_SPAN =
  let vdelta = prove
   (`!(s:C->bool) (a:C) (f:C->complex).
       a IN s ==> vsum s (\x. f x * (if x = a then Cx(&1) else Cx(&0))) = f a`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (s:C->bool) (\x. if x = a then (f:C->complex) a else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      BETA_TAC THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA]]) in
  prove
   (`!(l:B ring) (z:(B->complex)->complex).
        number_field l /\ z IN ring_carrier(infinite_adele_ring l)
        ==> (!e:B->complex.
               e IN complex_embeddings l
               ==> RESTRICTION (complex_embeddings l)
                    (\g:B->complex. (if e = g then Cx(&1) else Cx(&0)) +
                         (if RESTRICTION (ring_carrier l) (cnj o e) = g
                          then Cx(&1) else Cx(&0)))
                   IN ring_carrier(infinite_adele_ring l) /\
                   RESTRICTION (complex_embeddings l)
                    (\g:B->complex. ii * ((if e = g then Cx(&1) else Cx(&0)) -
                         (if RESTRICTION (ring_carrier l) (cnj o e) = g
                          then Cx(&1) else Cx(&0))))
                   IN ring_carrier(infinite_adele_ring l)) /\
            z = RESTRICTION (complex_embeddings l)
                 (\g:B->complex. vsum (complex_embeddings l)
                   (\e:B->complex.
                      Cx(Re(z e) / &2) *
                      ((if e = g then Cx(&1) else Cx(&0)) +
                       (if RESTRICTION (ring_carrier l) (cnj o e) = g
                        then Cx(&1) else Cx(&0))) +
                      Cx(Im(z e) / &2) *
                      (ii * ((if e = g then Cx(&1) else Cx(&0)) -
                       (if RESTRICTION (ring_carrier l) (cnj o e) = g
                        then Cx(&1) else Cx(&0))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(complex_embeddings (l:B ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_HAS_SIZE; HAS_SIZE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!e g:B->complex.
        e IN complex_embeddings l /\ g IN complex_embeddings l
        ==> (e = RESTRICTION (ring_carrier l) (cnj o g) <=>
             RESTRICTION (ring_carrier l) (cnj o e) = g)`
    ASSUME_TAC THENL
     [MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      CONJ_TAC THEN X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ;
                   COMPLEX_EMBEDDINGS_CNJ_CNJ] THEN
      REPEAT COND_CASES_TAC THEN
      REWRITE_TAC[CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_II; CNJ_CX] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:B->complex` THEN
    ONCE_REWRITE_TAC[RESTRICTION] THEN BETA_TAC THEN COND_CASES_TAC THENL
     [ALL_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[INFINITE_ADELE_RING; IN_ELIM_THM;
        IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM]) THEN
      ASM_MESON_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `vsum (complex_embeddings l)
        (\e:B->complex.
           (Cx(Re(z e) / &2) + ii * Cx(Im(z e) / &2)) *
           (if e = g then Cx(&1) else Cx(&0)) +
           (Cx(Re(z e) / &2) - ii * Cx(Im(z e) / &2)) *
           (if e = RESTRICTION (ring_carrier l) (cnj o g)
            then Cx(&1) else Cx(&0)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ] THEN
      REPEAT COND_CASES_TAC THEN CONV_TAC COMPLEX_RING] THEN
    ASM_SIMP_TAC[VSUM_ADD; vdelta; COMPLEX_EMBEDDINGS_CNJ] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INFINITE_ADELE_RING; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RE_CNJ; IM_CNJ] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The inverse of x + t u is x' - t x'ux' + t^2 R(t), R bounded near 0.      *)
(* ------------------------------------------------------------------------- *)

let GL_INFINITE_ADELE_INVERSE_LINE =
  let mul_eval528 = prove
 (`!(l:B ring) (m:((B->complex)->complex)^2^2)
    (n:((B->complex)->complex)^2^2) (g:B->complex).
     ring_matrix (infinite_adele_ring l) m /\
     ring_matrix (infinite_adele_ring l) n /\
     g IN complex_embeddings l
     ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> ((ring_matrix_mul (infinite_adele_ring l) m n)$i$j) g =
                   (m$i$1) g * (n$1$j) g + (m$i$2) g * (n$2$j) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((i:num) = 1 \/ i = 2) /\ ((j:num) = 1 \/ j = 2)`
  MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2; INFINITE_ADELE_RING; RESTRICTION]) in
  let ent_bound529 = prove
 (`!(l:B ring) (m:((B->complex)->complex)^2^2).
     number_field l
     ==> ?K. &0 < K /\
             !i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                     g IN complex_embeddings l
                     ==> norm((m$i$j) g) <= K`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\g:B->complex. norm(((m:((B->complex)->complex)^2^2)$1$1) g) + norm((m$1$2)
       g) +
                    norm((m$2$1) g) + norm((m$2$2) g)`;
    `complex_embeddings(l:B ring)`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN EXISTS_TAC `abs (a:real) + &1` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B->complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((i:num) = 1 \/ i = 2) /\ ((j:num) = 1 \/ j = 2)`
  MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t NORM_POS_LE))
   [`((m:((B->complex)->complex)^2^2)$1$1) (g:B->complex)`;
    `((m:((B->complex)->complex)^2^2)$1$2) (g:B->complex)`;
    `((m:((B->complex)->complex)^2^2)$2$1) (g:B->complex)`;
    `((m:((B->complex)->complex)^2^2)$2$2) (g:B->complex)`] THEN
  REAL_ARITH_TAC) in
  let mul_bound529 = prove
 (`!(l:B ring) (m:((B->complex)->complex)^2^2)
    (n:((B->complex)->complex)^2^2) (a:real) (b:real).
     ring_matrix (infinite_adele_ring l) m /\
     ring_matrix (infinite_adele_ring l) n /\
     (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
              g IN complex_embeddings l
              ==> norm((m$i$j) g) <= a) /\
     (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
              g IN complex_embeddings l
              ==> norm((n$i$j) g) <= b)
     ==> !i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                 g IN complex_embeddings l
                 ==> norm(((ring_matrix_mul (infinite_adele_ring l) m n)$i$j)
                           g) <= &2 * a * b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[mul_eval528] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `norm(((m:((B->complex)->complex)^2^2)$i$1) (g:B->complex) *
         ((n:((B->complex)->complex)^2^2)$1$j) g) +
    norm((m$i$2) g * (n$2$j) g)` THEN
  REWRITE_TAC[NORM_TRIANGLE] THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(x:real) <= a * b /\ y <= a * b ==> x + y <= &2 * a * b`) THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[NORM_POS_LE; ARITH_RULE `1 <= 1 /\ 1 <= 2 /\ 2 <= 2`]) in
  let cpoly_half529 = prove
 (`!a b c d p q r s:complex.
     ~(a * c - p * r = Cx(&0))
     ==> ?e. &0 < e /\
             !t. abs t < e
                 ==> norm(a * c - p * r) / &2 <=
                     norm((a + Cx t * b) * (c + Cx t * d) -
                          (p + Cx t * q) * (r + Cx t * s))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `d0:complex = a * c - p * r` THEN
  ABBREV_TAC `d1:complex = a * d + b * c - p * s - q * r` THEN
  ABBREV_TAC `d2:complex = b * d - q * s` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. (a + Cx t * b) * (c + Cx t * d) - (p + Cx t * q) * (r + Cx t * s) =
        d0 + Cx t * d1 + Cx t * Cx t * d2`
   (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY EXPAND_TAC ["d0"; "d1"; "d2"] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  EXISTS_TAC
   `min (&1) (norm(d0:complex) /
              (&2 * (norm(d1:complex) + norm(d2:complex) + &1)))` THEN
  SUBGOAL_THEN `&0 < norm(d0:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  MP_TAC(ISPEC `d1:complex` NORM_POS_LE) THEN
  MP_TAC(ISPEC `d2:complex` NORM_POS_LE) THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &2 * (norm(d1:complex) + norm(d2:complex) + &1)`
  ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_DIV; REAL_LT_01; REAL_LT_RDIV_EQ] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`d0:complex`; `Cx t * d1 + Cx t * Cx t * d2`]
    (NORM_ARITH `!x y:complex. norm x <= norm(x + y) + norm y`)) THEN
  MP_TAC(ISPECL [`Cx t * d1`; `Cx t * Cx t * d2`] NORM_TRIANGLE) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `abs t * abs t * norm(d2:complex) <= abs t * norm d2`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= abs t * norm(d1:complex) /\ &0 <= abs t * norm(d2:complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC) in
  let carrier_restr529 = prove
 (`!(l:B ring) (z:(B->complex)->complex) f.
     z IN ring_carrier(infinite_adele_ring l)
     ==> (z = RESTRICTION (complex_embeddings l) f <=>
          !g. g IN complex_embeddings l ==> z g = f g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              EXTENSIONAL] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  ASM_MESON_TAC[]) in
  let inv_step529 = prove
 (`!(l:B ring) (x:((B->complex)->complex)^2^2)
    (y:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2)
    (t:real) (g:B->complex).
     x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     ring_matrix (infinite_adele_ring l) u /\
     g IN complex_embeddings l /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> (y$i$j) g = (x$i$j) g + Cx t * (u$i$j) g)
     ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> ((ring_matrix_inv (infinite_adele_ring l) y)$i$j) g =
                   ((ring_matrix_inv (infinite_adele_ring l) x)$i$j) g -
                   Cx t *
                   ((ring_matrix_mul (infinite_adele_ring l)
                      (ring_matrix_mul (infinite_adele_ring l)
                        (ring_matrix_inv (infinite_adele_ring l) y) u)
                      (ring_matrix_inv (infinite_adele_ring l) x))$i$j) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((i:num) = 1 \/ i = 2) /\ ((j:num) = 1 \/ j = 2)`
  MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[mul_eval528; RING_MATRIX_MUL; RING_MATRIX_INV; ARITH] THEN
  MP_TAC(ISPECL [`l:B ring`; `y:((B->complex)->complex)^2^2`;
                 `g:B->complex`] GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
  MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
                 `g:B->complex`] GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
  ASM_SIMP_TAC[ARITH] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
  CONV_TAC COMPLEX_FIELD) in
  let yinv_bound529 = prove
 (`!(l:B ring) (y:((B->complex)->complex)^2^2) (g:B->complex)
    (my:real) (ky:real).
     y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     g IN complex_embeddings l /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> norm((y$i$j) g) <= ky) /\
     inv(norm((y$1$1) g * (y$2$2) g - (y$1$2) g * (y$2$1) g)) <= my
     ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> norm(((ring_matrix_inv (infinite_adele_ring l) y)$i$j) g)
                   <= my * ky`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `y:((B->complex)->complex)^2^2`;
                 `g:B->complex`] GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((i:num) = 1 \/ i = 2) /\ ((j:num) = 1 \/ j = 2)`
  MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; NORM_NEG] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_INV_EQ; ARITH]) in
  prove
 (`!(l:B ring) (x:((B->complex)->complex)^2^2)
    (u:((B->complex)->complex)^2^2).
     number_field l /\
     x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
     ==> ?d bd (R:real->((B->complex)->complex)^2^2).
           &0 < d /\
           !t. abs t < d
               ==> ((lambda i j. RESTRICTION (complex_embeddings l)
                       (\g. (x$i$j) g + Cx t * (u$i$j) g))
                    :((B->complex)->complex)^2^2) IN
                   group_carrier(general_linear_group(infinite_adele_ring l)) /\
                   (!i j. (R t)$i$j IN ring_carrier(infinite_adele_ring l)) /\
                   ring_matrix_inv (infinite_adele_ring l)
                    ((lambda i j. RESTRICTION (complex_embeddings l)
                        (\g. (x$i$j) g + Cx t * (u$i$j) g))
                     :((B->complex)->complex)^2^2) =
                   ((lambda i j. RESTRICTION (complex_embeddings l)
                      (\g. ((ring_matrix_inv (infinite_adele_ring l) x)$i$j) g -
                           Cx t *
                           ((ring_matrix_mul (infinite_adele_ring l)
                              (ring_matrix_mul (infinite_adele_ring l)
                                (ring_matrix_inv (infinite_adele_ring l) x) u)
                              (ring_matrix_inv (infinite_adele_ring l) x))$i$j)
                           g +
                           Cx(t pow 2) * ((R t)$i$j) g))
                    :((B->complex)->complex)^2^2) /\
                   (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                            g IN complex_embeddings l
                            ==> norm(((R t)$i$j) g) <= bd)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
                 `u:((B->complex)->complex)^2^2`]
    GL_INFINITE_ADELE_LINE_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC)
      THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring l) (u:((B->complex)->complex)^2^2)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ring_matrix]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`]
    ent_bound529) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `k1:real` STRIP_ASSUME_TAC)
      THEN
  MP_TAC(ISPECL [`l:B ring`; `u:((B->complex)->complex)^2^2`]
    ent_bound529) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `k2:real` STRIP_ASSUME_TAC)
      THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_matrix_inv (infinite_adele_ring l)
                   (x:((B->complex)->complex)^2^2)`] ent_bound529) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `k3:real` STRIP_ASSUME_TAC)
      THEN
  ABBREV_TAC `(kk:real) = k1 + k2 + k3` THEN
  SUBGOAL_THEN `&0 < kk /\ (k1:real) <= kk /\ k2 <= kk /\ k3 <= kk`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "kk" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
             g IN complex_embeddings l
             ==> norm(((x:((B->complex)->complex)^2^2)$i$j) g) <= kk) /\
    (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
             g IN complex_embeddings l
             ==> norm(((u:((B->complex)->complex)^2^2)$i$j) g) <= kk) /\
    (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
             g IN complex_embeddings l
             ==> norm(((ring_matrix_inv (infinite_adele_ring l)
                        (x:((B->complex)->complex)^2^2))$i$j) g) <= kk)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_embeddings(l:B ring)`;
    `\(g:B->complex) (t:real).
       norm(((x:((B->complex)->complex)^2^2)$1$1) g * (x$2$2) g -
            (x$1$2) g * (x$2$1) g) / &2 <=
       norm(((x$1$1) g + Cx t * ((u:((B->complex)->complex)^2^2)$1$1) g) *
            ((x$2$2) g + Cx t * (u$2$2) g) -
            ((x$1$2) g + Cx t * (u$1$2) g) *
            ((x$2$1) g + Cx t * (u$2$1) g))`] FINITE_UNIFORM_EPSILON) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN ANTS_TAC THENL
   [X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC cpoly_half529 THEN
    MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
                   `g:B->complex`] GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`\g:B->complex. inv(norm(((x:((B->complex)->complex)^2^2)$1$1) g *
                             (x$2$2) g - (x$1$2) g * (x$2$1) g))`;
    `complex_embeddings(l:B ring)`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
  EXISTS_TAC `min (e0:real) (min e1 (&1))` THEN
  EXISTS_TAC `&2 * (&2 * (&2 * (&2 * ((&2 * (abs (a:real) + &1)) * (&2 * kk)) *
      kk) *
                         kk) * kk) * kk` THEN
  EXISTS_TAC
   `\t:real. ring_matrix_mul (infinite_adele_ring l)
     (ring_matrix_mul (infinite_adele_ring l)
       (ring_matrix_mul (infinite_adele_ring l)
         (ring_matrix_mul (infinite_adele_ring l)
           (ring_matrix_inv (infinite_adele_ring l)
             ((lambda i j. RESTRICTION (complex_embeddings l)
                 (\g. ((x:((B->complex)->complex)^2^2)$i$j) g +
                      Cx t * ((u:((B->complex)->complex)^2^2)$i$j) g))
              :((B->complex)->complex)^2^2)) u)
         (ring_matrix_inv (infinite_adele_ring l) x)) u)
     (ring_matrix_inv (infinite_adele_ring l) x)` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN; REAL_LT_01]; ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
  BETA_TAC THEN
  ABBREV_TAC
   `y = ((lambda i j. RESTRICTION (complex_embeddings l)
           (\g. ((x:((B->complex)->complex)^2^2)$i$j) g +
                Cx t * ((u:((B->complex)->complex)^2^2)$i$j) g))
         :((B->complex)->complex)^2^2)` THEN
  SUBGOAL_THEN
   `(y:((B->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring l))`
  ASSUME_TAC THENL [EXPAND_TAC "y" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g i j. g IN complex_embeddings l /\
            1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> ((y:((B->complex)->complex)^2^2)$i$j) g =
                ((x:((B->complex)->complex)^2^2)$i$j) g +
                Cx t * ((u:((B->complex)->complex)^2^2)$i$j) g`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MATRIX_COMPONENT_IN_CARRIER THEN
        REWRITE_TAC[RING_MATRIX_MUL];
    REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`l:B ring`; lhand w; rand(rand w)]
      carrier_restr529)) THEN
    ANTS_TAC THENL [SIMP_TAC[RING_MATRIX_COMPONENT_IN_CARRIER; RING_MATRIX_INV];
        ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[mul_eval528; RING_MATRIX_MUL; RING_MATRIX_INV; ARITH;
                 CX_POW] THEN
    MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
                   `y:((B->complex)->complex)^2^2`;
                   `u:((B->complex)->complex)^2^2`; `t:real`;
                   `g:B->complex`] inv_step529) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(SIMP_RULE
      [mul_eval528; RING_MATRIX_MUL; RING_MATRIX_INV; ARITH;
       ASSUME `ring_matrix (infinite_adele_ring l)
                 (u:((B->complex)->complex)^2^2)`;
       ASSUME `(g:B->complex) IN complex_embeddings l`;
       ASSUME `1 <= i`; ASSUME `i <= 2`; ASSUME `1 <= j`; ASSUME `j <= 2`]
      (end_itlist CONJ (map (fun (a,b) -> SPECL [a;b] th)
        [`i:num`,`j:num`; `i:num`,`1`; `i:num`,`2`])))) THEN
    CONV_TAC COMPLEX_RING;
    REPEAT(MATCH_MP_TAC mul_bound529 THEN
           ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_INV]) THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `y:((B->complex)->complex)^2^2`;
                   `g:B->complex`; `&2 * (abs (a:real) + &1)`; `&2 * (kk:real)`]
      yinv_bound529) THEN
    ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i1:num`; `j1:num`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(((x:((B->complex)->complex)^2^2)$i1$j1) (g:B->complex)) +
                  norm(Cx t * ((u:((B->complex)->complex)^2^2)$i1$j1) g)` THEN
      CONJ_TAC THENL [REWRITE_TAC[NORM_TRIANGLE]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      SUBGOAL_THEN
       `norm(((x:((B->complex)->complex)^2^2)$i1$j1) (g:B->complex)) <= kk /\
        norm(((u:((B->complex)->complex)^2^2)$i1$j1) g) <= kk`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `abs t * norm(((u:((B->complex)->complex)^2^2)$i1$j1) (g:B->complex)) <=
        &1 * kk`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((y:((B->complex)->complex)^2^2)$1$1) g * (y$2$2) g -
      (y$1$2) g * (y$2$1) g =
      (((x:((B->complex)->complex)^2^2)$1$1) g +
       Cx t * ((u:((B->complex)->complex)^2^2)$1$1) g) *
      ((x$2$2) g + Cx t * (u$2$2) g) -
      ((x$1$2) g + Cx t * (u$1$2) g) * ((x$2$1) g + Cx t * (u$2$1) g)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
                   `g:B->complex`] GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm(((x:((B->complex)->complex)^2^2)$1$1) g * (x$2$2) g -
           (x$1$2) g * (x$2$1) g) / &2 <=
      norm(((x$1$1) g + Cx t * ((u:((B->complex)->complex)^2^2)$1$1) g) *
           ((x$2$2) g + Cx t * (u$2$2) g) -
           ((x$1$2) g + Cx t * (u$1$2) g) * ((x$2$1) g + Cx t * (u$2$1) g)) /\
      inv(norm((x$1$1) g * (x$2$2) g - (x$1$2) g * (x$2$1) g)) <= a`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `inv(norm(((x:((B->complex)->complex)^2^2)$1$1) g * (x$2$2) g -
               (x$1$2) g * (x$2$1) g) / &2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN
      ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Local Lipschitz bound from continuous derivatives along all lines         *)
(* (telescoping over the real spanning family and the mean value theorem).   *)
(* ------------------------------------------------------------------------- *)

let ARCH_LINE_DERIV_LOCAL_LIPSCHITZ =
  let in_gl529 = prove
 (`!(r:A ring) (m:A^N^N).
        m IN group_carrier(general_linear_group r) <=>
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) in
  let gl_sub529 = prove
 (`!(l:B ring) (x:((B->complex)->complex)^2^2) b i j w.
     number_field l /\
     x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
     open_in (infinite_adele_topology l) w /\
     (if b then ring_matrix_inv (infinite_adele_ring l) x else x)$i$j IN w
     ==> ?e. &0 < e /\
             !y:((B->complex)->complex)^2^2. y IN
                 group_carrier(general_linear_group(infinite_adele_ring l)) /\
                 (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                          g IN complex_embeddings l
                          ==> norm((y$i$j) g - (x$i$j) g) < e /\
                              norm(((ring_matrix_inv (infinite_adele_ring l) y)
                                    $i$j) g -
                                   ((ring_matrix_inv (infinite_adele_ring l) x)
                                    $i$j) g) < e)
                 ==> (if b then ring_matrix_inv (infinite_adele_ring l) y
                      else y)$i$j IN w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:((B->complex)->complex)->bool`;
                 `(if b then ring_matrix_inv (infinite_adele_ring l) x
                   else x:((B->complex)->complex)^2^2)$i$j`]
    INFINITE_ADELE_TOPOLOGY_NEIGHBOURHOOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN
    ASM_MESON_TAC[RING_MATRIX_COMPONENT_IN_CARRIER; RING_MATRIX_INV; in_gl529];
    X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[]]) in
  let gl_box529 = prove
 (`!(l:B ring) (U:(((B->complex)->complex)^2^2)->bool)
    (x:((B->complex)->complex)^2^2).
     number_field l /\
     open_in (general_linear_topology (infinite_adele_ring l)
                (infinite_adele_topology l)) U /\
     x IN U
     ==> ?e. &0 < e /\
             !y:((B->complex)->complex)^2^2.
                 y IN
                 group_carrier(general_linear_group(infinite_adele_ring l)) /\
                 (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                          g IN complex_embeddings l
                          ==> norm((y$i$j) g - (x$i$j) g) < e /\
                              norm(((ring_matrix_inv (infinite_adele_ring l) y)
                                    $i$j) g -
                                   ((ring_matrix_inv (infinite_adele_ring l) x)
                                    $i$j) g) < e)
                 ==> y IN U`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN
  REWRITE_TAC[general_linear_topology; OPEN_IN_SUBBASE] THEN
  SPEC_TAC(`U:(((B->complex)->complex)^2^2)->bool`,
           `U:(((B->complex)->complex)^2^2)->bool`) THEN
  REWRITE_TAC[FORALL_UNION_OF; ARBITRARY] THEN
  X_GEN_TAC `tt:((((B->complex)->complex)^2^2)->bool)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[IN_UNIONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(((B->complex)->complex)^2^2)->bool`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(MESON[]
   `!P:real->((B->complex)->complex)^2^2->bool.
      (?e. &0 < e /\ !y. P e y ==> y IN (c:(((B->complex)->complex)^2^2)->bool))
          /\
      c IN tt
        ==> (?e. &0 < e /\ !y. P e y ==> ?t. t IN tt /\ y IN t)`) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(x:((B->complex)->complex)^2^2) IN c` THEN
  SUBGOAL_THEN
   `((FINITE INTERSECTION_OF
      {{g:((B->complex)->complex)^2^2 |
         (if b then ring_matrix_inv (infinite_adele_ring l) g else g)$i$j
         IN u} |
       b,i,j,u | 1 <= i /\ i <= dimindex(:2) /\
                 1 <= j /\ j <= dimindex(:2) /\
                 open_in (infinite_adele_topology l) u})
     relative_to group_carrier(general_linear_group(infinite_adele_ring l)))
    c`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`c:(((B->complex)->complex)^2^2)->bool`,
           `c:(((B->complex)->complex)^2^2)->bool`) THEN
  REWRITE_TAC[FORALL_RELATIVE_TO; FORALL_INTERSECTION_OF] THEN
  X_GEN_TAC `ww:((((B->complex)->complex)^2^2)->bool)->bool` THEN
  STRIP_TAC THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ww:((((B->complex)->complex)^2^2)->bool)->bool`;
    `\(c:(((B->complex)->complex)^2^2)->bool) (t:real).
       !y:((B->complex)->complex)^2^2.
         y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
         (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                  g IN complex_embeddings l
                  ==> norm((y$i$j) g -
                           ((x:((B->complex)->complex)^2^2)$i$j) g) < t /\
                      norm(((ring_matrix_inv (infinite_adele_ring l) y)
                            $i$j) g -
                           ((ring_matrix_inv (infinite_adele_ring l) x)
                            $i$j) g) < t)
         ==> y IN c`] FINITE_UNIFORM_EPSILON) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN ANTS_TAC THENL
   [X_GEN_TAC `c1:(((B->complex)->complex)^2^2)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c1:(((B->complex)->complex)^2^2)->bool` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; DIMINDEX_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `i:num`
      (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN
        `u:((B->complex)->complex)->bool` STRIP_ASSUME_TAC)))) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `(x:((B->complex)->complex)^2^2) IN INTERS ww` THEN
    REWRITE_TAC[IN_INTERS] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{g:((B->complex)->complex)^2^2 |
       (if b then ring_matrix_inv (infinite_adele_ring l) g else g)$i$j
       IN u}`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`; `b:bool`;
                   `i:num`; `j:num`; `u:((B->complex)->complex)->bool`]
      gl_sub529) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i':num`; `j':num`; `g:B->complex`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `e / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_INTERS] THEN
  X_GEN_TAC `c1:(((B->complex)->complex)^2^2)->bool` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c1:(((B->complex)->complex)^2^2)->bool`;
                                `e / &2`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o BETA_RULE) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM ACCEPT_TAC) in
  let cinv_near529 = prove
 (`!a b c d:complex e.
     ~(a * d - b * c = Cx(&0)) /\ &0 < e
     ==> ?k. &0 < k /\
             !a' b' c' d'.
               norm(a' - a) < k /\ norm(b' - b) < k /\
               norm(c' - c) < k /\ norm(d' - d) < k
               ==> ~(a' * d' - b' * c' = Cx(&0)) /\
                   !w w'. norm(w' - w) < k /\
                          norm w <= norm a + norm b + norm c + norm d
                          ==> norm(w' / (a' * d' - b' * c') -
                                   w / (a * d - b * c)) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = norm(a * d - b * c:complex)` THEN
  ABBREV_TAC `s = norm(a:complex) + norm(b:complex) + norm(c:complex) +
                  norm(d:complex)` THEN
  SUBGOAL_THEN `&0 < (n:real)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (s:real)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    MAP_EVERY (fun t -> MP_TAC(ISPEC t NORM_POS_LE))
     [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (n:real) + s * (s + &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?k. &0 < k /\ k <= &1 /\ k * (&4 * ((s:real) + &2)) <= n /\
                    k * (&4 * (n + s * (s + &2))) <= e * n * n`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `min (&1) (min (n / (&4 * (s + &2)))
                     (e * n * n / (&4 * (n + s * (s + &2)))))` THEN
    SUBGOAL_THEN `&0 < &4 * (s + &2) /\ &0 < &4 * ((n:real) + s * (s + &2))`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ; REAL_LT_MIN; REAL_LT_01; REAL_LT_DIV;
                 REAL_LT_MUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `k:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a':complex`; `b':complex`; `c':complex`; `d':complex`]
      THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `norm((a' * d' - b' * c') - (a * d - b * c):complex) <= k * (s + &2)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(a' * d' - b' * c') - (a * d - b * c):complex =
      ((a' - a) * d' + a * (d' - d)) - ((b' - b) * c' + b * (c' - c))`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(a' - a:complex) * norm(d':complex) +
                norm(a:complex) * norm(d' - d:complex) +
                norm(b' - b:complex) * norm(c':complex) +
                norm(b:complex) * norm(c' - c:complex)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN CONV_TAC NORM_ARITH; ALL_TAC] THEN
    SUBGOAL_THEN `norm(d':complex) <= norm(d:complex) + &1 /\
                  norm(c':complex) <= norm(c:complex) + &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(NORM_ARITH
       `norm(x' - x:complex) < k /\ k <= &1 ==> norm x' <= norm x + &1`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(a' - a:complex) * norm(d':complex) <= k * (norm(d:complex) + &1) /\
      norm(a:complex) * norm(d' - d:complex) <= norm a * k /\
      norm(b' - b:complex) * norm(c':complex) <= k * (norm(c:complex) + &1) /\
      norm(b:complex) * norm(c' - c:complex) <= norm b * k`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_REFL; REAL_LT_IMP_LE];
      EXPAND_TAC "s" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 * n / &4 <= norm(a' * d' - b' * c':complex)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a' * d' - b' * c':complex`; `a * d - b * c:complex`]
      (NORM_ARITH `!x y:complex. norm y - norm(x - y) <= norm x`)) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w:complex`; `w':complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `w' / (a' * d' - b' * c') - w / (a * d - b * c):complex =
    ((w' - w) * (a * d - b * c) -
     w * ((a' * d' - b' * c') - (a * d - b * c))) /
    ((a' * d' - b' * c') * (a * d - b * c))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(a' * d' - b' * c' = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(a * d - b * c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(a' * d' - b' * c':complex)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; REAL_LT_LDIV_EQ;
               REAL_LT_MUL] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `(k:real) * (n + s * (s + &2))` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(w' - w) * (a * d - b * c):complex`;
                   `w * ((a' * d' - b' * c') - (a * d - b * c)):complex`]
      (NORM_ARITH `!p q:complex. norm(p - q) <= norm p + norm q`)) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH `(y:real) <= z ==> x <= y ==> x <= z`) THEN
    SUBGOAL_THEN
     `norm(w' - w:complex) * n <= k * n /\
      norm(w:complex) *
      norm((a' * d' - b' * c') - (a * d - b * c):complex) <=
      s * (k * (s + &2))`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_REFL; REAL_LT_IMP_LE];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `e * (&3 * n / &4) * n <= e * norm(a' * d' - b' * c':complex) * n`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (e:real) * n * n` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC) in
  let gl_near529 =
    let ent = prove
   (`!(k:B ring) z w.
       z IN ring_carrier(infinite_adele_ring k) /\
       w IN ring_carrier(infinite_adele_ring k)
       ==> RESTRICTION (complex_embeddings k) (\g. z g + w g)
           IN ring_carrier(infinite_adele_ring k)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_UNIV; RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_ADD]) in
  let ylam =
   `(lambda i j. RESTRICTION (complex_embeddings (l:B ring))
       (\g. ((x:((B->complex)->complex)^2^2)$i$j) g +
            ((z:((B->complex)->complex)^2^2)$i$j) g))
    :((B->complex)->complex)^2^2` in
  let xs = map (fun s -> parse_term ("((x:((B->complex)->complex)^2^2)$" ^ s ^
                                     ") (g:B->complex)"))
               ["1$1"; "1$2"; "2$1"; "2$2"] in
  let fin_tac =
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN REWRITE_TAC[GSYM complex_div] THEN
    REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`;
                COMPLEX_RING `--(a + b) - --a:complex = --b`] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ARITH; NORM_NEG];
      USE_THEN "cg" (MATCH_MP_TAC o CONJUNCT2 o
        C MP (ASSUME `(g:B->complex) IN complex_embeddings (l:B ring)`) o
        SPEC `g:B->complex`) THEN
      REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`;
                  COMPLEX_RING `--(a + b) - --a:complex = --b`; NORM_NEG] THEN
      ASM_SIMP_TAC[ARITH] THEN
      MAP_EVERY (fun t -> MP_TAC(ISPEC t NORM_POS_LE)) xs THEN
      REAL_ARITH_TAC] in
  prove
 (`!(l:B ring) (U:(((B->complex)->complex)^2^2)->bool)
    (x:((B->complex)->complex)^2^2).
     number_field l /\
     open_in (general_linear_topology (infinite_adele_ring l)
                (infinite_adele_topology l)) U /\
     x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     x IN U
     ==> ?d. &0 < d /\
             !z:((B->complex)->complex)^2^2.
                (!i j. z$i$j IN ring_carrier(infinite_adele_ring l)) /\
                (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                         g IN complex_embeddings l
                         ==> norm((z$i$j) g) < d)
                ==> ((lambda i j. RESTRICTION (complex_embeddings l)
                        (\g. (x$i$j) g + (z$i$j) g))
                     :((B->complex)->complex)^2^2) IN U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `U:(((B->complex)->complex)^2^2)->bool`;
                 `x:((B->complex)->complex)^2^2`] gl_box529) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "box"))) THEN
  MP_TAC(ISPECL
   [`complex_embeddings (l:B ring)`;
    `\(g:B->complex) (t:real).
       !a' b' c' d'.
         norm(a' - ((x:((B->complex)->complex)^2^2)$1$1) g) < abs t /\
         norm(b' - (x$1$2) g) < abs t /\
         norm(c' - (x$2$1) g) < abs t /\ norm(d' - (x$2$2) g) < abs t
         ==> ~(a' * d' - b' * c' = Cx(&0)) /\
             !w w'. norm(w' - w) < abs t /\
                    norm w <= norm((x$1$1) g) + norm((x$1$2) g) +
                              norm((x$2$1) g) + norm((x$2$2) g)
                    ==> norm(w' / (a' * d' - b' * c') -
                             w / ((x$1$1) g * (x$2$2) g -
                                  (x$1$2) g * (x$2$1) g)) < e`]
   FINITE_UNIFORM_EPSILON) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
                   `g:B->complex`] GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (xs @ [`e:real`]) cinv_near529) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`a1:complex`; `b1:complex`; `c1:complex`; `d1:complex`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`a1:complex`; `b1:complex`; `c1:complex`; `d1:complex`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`w:complex`; `w1:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unif"))) THEN
  EXISTS_TAC `min (k / &2) e` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC;
                  ALL_TAC] THEN
  X_GEN_TAC `z:((B->complex)->complex)^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zb0")) THEN
  SUBGOAL_THEN
   `!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
            g IN complex_embeddings (l:B ring)
            ==> norm(((z:((B->complex)->complex)^2^2)$i$j) g) < k / &2 /\
                norm((z$i$j) g) < e`
  (LABEL_TAC "zb") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "zb0" (MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings (l:B ring)
        ==> ~((((x:((B->complex)->complex)^2^2)$1$1) g +
               ((z:((B->complex)->complex)^2^2)$1$1) g) *
              ((x$2$2) g + (z$2$2) g) -
              ((x$1$2) g + (z$1$2) g) * ((x$2$1) g + (z$2$1) g) = Cx(&0)) /\
            !w w'. norm(w' - w) < k / &2 /\
                   norm w <= norm((x$1$1) g) + norm((x$1$2) g) +
                             norm((x$2$1) g) + norm((x$2$2) g)
                   ==> norm(w' / (((x$1$1) g + (z$1$1) g) *
                                  ((x$2$2) g + (z$2$2) g) -
                                  ((x$1$2) g + (z$1$2) g) *
                                  ((x$2$1) g + (z$2$1) g)) -
                            w / ((x$1$1) g * (x$2$2) g -
                                 (x$1$2) g * (x$2$1) g)) < e`
  (LABEL_TAC "cg") THENL
   [X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    USE_THEN "unif" (MP_TAC o SPECL [`g:B->complex`; `k / &2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs(k / &2) = k / &2` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     (map (fun s -> parse_term
       ("((x:((B->complex)->complex)^2^2)$" ^ s ^ ") (g:B->complex) + " ^
        "((z:((B->complex)->complex)^2^2)$" ^ s ^ ") (g:B->complex)"))
      ["1$1"; "1$2"; "2$1"; "2$2"])) THEN
    REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((lambda i j. RESTRICTION (complex_embeddings l)
       (\g. ((x:((B->complex)->complex)^2^2)$i$j) g +
            ((z:((B->complex)->complex)^2^2)$i$j) g))
     :((B->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(x:((B->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (infinite_adele_ring l)
       ((lambda i j. RESTRICTION (complex_embeddings l)
          (\g. ((x:((B->complex)->complex)^2^2)$i$j) g +
               ((z:((B->complex)->complex)^2^2)$i$j) g))
        :((B->complex)->complex)^2^2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `(x:((B->complex)->complex)^2^2)$i$j`;
                     `(z:((B->complex)->complex)^2^2)$i$j`] ent) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_UNIT_INFINITE_ADELE; RING_MATRIX_DET] THEN
    X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; ring_sub; INFINITE_ADELE_RING;
                 RESTRICTION; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    USE_THEN "cg" (MP_TAC o CONJUNCT1 o
      C MP (ASSUME `(g:B->complex) IN complex_embeddings (l:B ring)`) o
      SPEC `g:B->complex`) THEN
    REWRITE_TAC[complex_sub];
    ALL_TAC] THEN
  USE_THEN "box" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `g:B->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`l:B ring`; ylam; `g:B->complex`]
      GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
  MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
                 `g:B->complex`] GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RESTRICTION] THEN
  REPEAT DISCH_TAC THEN fin_tac) in
  let mvt530 = prove
 (`!(f:real^1->complex) (D:real->complex) B c.
     (!s. abs s <= abs c ==> (f has_vector_derivative D s) (at (lift s))) /\
     (!s. abs s <= abs c ==> norm(D s) <= B)
     ==> norm(f(lift c) - f(lift(&0))) <= B * abs c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. a <= b /\ abs a <= abs c /\ abs b <= abs c
          ==> norm((f:real^1->complex)(lift b) - f(lift a)) <= B * (b - a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `a:real = b` THENL
     [ASM_REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_SUB_REFL; REAL_MUL_RZERO;
                      REAL_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:real^1->complex`;
                   `\t:real^1. \h:real^1. drop h % (D:real->complex)(drop t)`;
                   `lift a`; `lift b`] MVT_GENERAL) THEN
    BETA_TAC THEN REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
        REWRITE_TAC[FORALL_LIFT; IN_INTERVAL_1; LIFT_DROP] THEN
        X_GEN_TAC `s:real` THEN STRIP_TAC THEN
        MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
        REWRITE_TAC[differentiable] THEN
        EXISTS_TAC `\h:real^1. drop h % (D:real->complex) s` THEN
        REWRITE_TAC[GSYM has_vector_derivative] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[FORALL_LIFT; IN_INTERVAL_1; LIFT_DROP] THEN
        X_GEN_TAC `s:real` THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM has_vector_derivative] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_LIFT; IN_INTERVAL_1; LIFT_DROP] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `x <= (y:real) ==> y <= z ==> x <= z`)) THEN
    REWRITE_TAC[GSYM LIFT_SUB; LIFT_DROP; NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
    CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= (c:real)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`&0:real`; `c:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= (c:real) ==> abs c = c`; REAL_SUB_RZERO];
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:real`; `&0:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `~(&0 <= (c:real)) ==> abs c = --c`; REAL_SUB_LZERO]
        THEN
    REWRITE_TAC[NORM_SUB]]) in
  let shift530 = prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex)
    (p:((B->complex)->complex)^2^2) (m:((B->complex)->complex)^2^2) s0.
     (\t:real^1. q((lambda i j. RESTRICTION (complex_embeddings l)
        (\e. (((lambda i j. RESTRICTION (complex_embeddings l)
                 (\e. (p$i$j) e + Cx s0 * (m$i$j) e))
               :((B->complex)->complex)^2^2)$i$j) e +
             Cx(drop t) * (m$i$j) e)):((B->complex)->complex)^2^2))
       differentiable (at (lift(&0)))
     ==> ((\t:real^1. q((lambda i j. RESTRICTION (complex_embeddings l)
             (\e. (p$i$j) e + Cx(drop t) * (m$i$j) e))
            :((B->complex)->complex)^2^2)) has_vector_derivative
          vector_derivative
           (\t:real^1. q((lambda i j. RESTRICTION (complex_embeddings l)
              (\e. (((lambda i j. RESTRICTION (complex_embeddings l)
                       (\e. (p$i$j) e + Cx s0 * (m$i$j) e))
                     :((B->complex)->complex)^2^2)$i$j) e +
                   Cx(drop t) * (m$i$j) e)):((B->complex)->complex)^2^2))
           (at (lift(&0))))
         (at (lift s0))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!t. ((lambda i j. RESTRICTION (complex_embeddings l)
          (\e. (((lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. ((p:((B->complex)->complex)^2^2)$i$j) e +
                        Cx s0 * ((m:((B->complex)->complex)^2^2)$i$j) e))
                 :((B->complex)->complex)^2^2)$i$j) e +
               Cx t * (m$i$j) e)):((B->complex)->complex)^2^2) =
        (lambda i j. RESTRICTION (complex_embeddings (l:B ring))
          (\e. (p$i$j) e + Cx(s0 + t) * (m$i$j) e))`
  ASSUME_TAC THENL
   [GEN_TAC THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; CX_ADD] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `g = \t:real^1. (q:((B->complex)->complex)^2^2->complex)
          ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
             (\e. ((p:((B->complex)->complex)^2^2)$i$j) e +
                  Cx(s0 + drop t) * ((m:((B->complex)->complex)^2^2)$i$j) e))
           :((B->complex)->complex)^2^2)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. (q:((B->complex)->complex)^2^2->complex)
       ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
          (\e. ((p:((B->complex)->complex)^2^2)$i$j) e +
               Cx(drop t) * ((m:((B->complex)->complex)^2^2)$i$j) e))
        :((B->complex)->complex)^2^2)) =
    (g:real^1->complex) o (\t. t - lift s0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[DROP_SUB; LIFT_DROP; REAL_ARITH `(s0:real) + (t - s0) = t`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:real^1. t - lift s0`; `g:real^1->complex`;
                 `vec 1:real^1`;
                 `vector_derivative (g:real^1->complex) (at (lift(&0)))`;
                 `lift s0`] VECTOR_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[DROP_VEC; VECTOR_MUL_LID; VECTOR_SUB_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM VECTOR_SUB_RZERO] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST];
    REWRITE_TAC[GSYM LIFT_NUM; GSYM VECTOR_DERIVATIVE_WORKS] THEN
    ASM_REWRITE_TAC[]]) in
  let seg530 = prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex)
    (p:((B->complex)->complex)^2^2) (m:((B->complex)->complex)^2^2)
    (V:(((B->complex)->complex)^2^2)->bool) B c.
     (!s. abs s <= abs c
          ==> ((lambda i j. RESTRICTION (complex_embeddings l)
                 (\e. (p$i$j) e + Cx s * (m$i$j) e))
               :((B->complex)->complex)^2^2) IN V) /\
     (!y. y IN V
          ==> (\t:real^1. q((lambda i j. RESTRICTION (complex_embeddings l)
                 (\e. (y$i$j) e + Cx(drop t) * (m$i$j) e))
                :((B->complex)->complex)^2^2)) differentiable (at (lift(&0))) /\
              norm(vector_derivative
                (\t:real^1. q((lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (y$i$j) e + Cx(drop t) * (m$i$j) e))
                  :((B->complex)->complex)^2^2)) (at (lift(&0)))) <= B)
     ==> norm(q((lambda i j. RESTRICTION (complex_embeddings l)
                  (\e. (p$i$j) e + Cx c * (m$i$j) e))
                :((B->complex)->complex)^2^2) -
              q((lambda i j. RESTRICTION (complex_embeddings l)
                  (\e. (p$i$j) e + Cx(&0) * (m$i$j) e))
                :((B->complex)->complex)^2^2)) <= B * abs c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. (q:((B->complex)->complex)^2^2->complex)
       ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
          (\e. ((p:((B->complex)->complex)^2^2)$i$j) e +
               Cx(drop t) * ((m:((B->complex)->complex)^2^2)$i$j) e))
        :((B->complex)->complex)^2^2)`;
    `\s. vector_derivative
          (\t:real^1. (q:((B->complex)->complex)^2^2->complex)
            ((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
              (\e. (((lambda i j. RESTRICTION (complex_embeddings l)
                       (\e. ((p:((B->complex)->complex)^2^2)$i$j) e +
                            Cx s * ((m:((B->complex)->complex)^2^2)$i$j) e))
                     :((B->complex)->complex)^2^2)$i$j) e +
                   Cx(drop t) * (m$i$j) e))
             :((B->complex)->complex)^2^2)) (at (lift(&0)))`;
    `B:real`; `c:real`] mvt530) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `s:real` THEN DISCH_TAC THENL
   [MATCH_MP_TAC shift530;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(lambda i j. RESTRICTION (complex_embeddings (l:B ring))
      (\e. ((p:((B->complex)->complex)^2^2)$i$j) e +
           Cx s * ((m:((B->complex)->complex)^2^2)$i$j) e))
    :((B->complex)->complex)^2^2`) THEN
  ASM_SIMP_TAC[]) in
  let tele530 =
    let ent2 = prove
   (`!(k:B ring) z w t.
       z IN ring_carrier(infinite_adele_ring k) /\
       w IN ring_carrier(infinite_adele_ring k)
       ==> RESTRICTION (complex_embeddings k) (\g. z g + Cx t * w g)
           IN ring_carrier(infinite_adele_ring k)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_UNIV; RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_ADD; CNJ_MUL;
                 CNJ_CX]) in
  let zs_tm = `((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
         (\g. ((z0:((B->complex)->complex)^2^2)$i$j) g +
              Cx s * (((m:K->((B->complex)->complex)^2^2) k)$i$j) g))
       :((B->complex)->complex)^2^2)` in
  let p_tm = `((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
        (\g. ((x:((B->complex)->complex)^2^2)$i$j) g +
             ((z0:((B->complex)->complex)^2^2)$i$j) g))
      :((B->complex)->complex)^2^2)` in
  prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex)
    (x:((B->complex)->complex)^2^2) (V:(((B->complex)->complex)^2^2)->bool)
    (m:K->((B->complex)->complex)^2^2) (c:K->real) B M d (FF:K->bool).
     FINITE FF /\ &0 <= M /\
     (!k i j. k IN FF ==> (m k)$i$j IN ring_carrier(infinite_adele_ring l)) /\
     (!k i j g. k IN FF /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                g IN complex_embeddings l ==> norm(((m k)$i$j) g) <= M) /\
     (!z:((B->complex)->complex)^2^2.
          (!i j. z$i$j IN ring_carrier(infinite_adele_ring l)) /\
          (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                   g IN complex_embeddings l ==> norm((z$i$j) g) < d)
          ==> ((lambda i j. RESTRICTION (complex_embeddings l)
                 (\g. (x$i$j) g + (z$i$j) g))
               :((B->complex)->complex)^2^2) IN V) /\
     (!k y. k IN FF /\ y IN V
            ==> (\t:real^1. q((lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (y$i$j) e + Cx(drop t) * ((m k)$i$j) e))
                  :((B->complex)->complex)^2^2))
                differentiable (at (lift(&0))) /\
                norm(vector_derivative
                  (\t:real^1. q((lambda i j. RESTRICTION (complex_embeddings l)
                     (\e. (y$i$j) e + Cx(drop t) * ((m k)$i$j) e))
                    :((B->complex)->complex)^2^2)) (at (lift(&0)))) <= B)
     ==> !z0:((B->complex)->complex)^2^2.
              (!i j. z0$i$j IN ring_carrier(infinite_adele_ring l)) /\
              (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                       g IN complex_embeddings l
                       ==> norm((z0$i$j) g) + M * sum FF (\k. abs(c k)) < d)
              ==> norm(q((lambda i j. RESTRICTION (complex_embeddings l)
                         (\g. (x$i$j) g + (z0$i$j) g +
                              vsum FF (\k. Cx(c k) * ((m k)$i$j) g)))
                        :((B->complex)->complex)^2^2) -
                       q((lambda i j. RESTRICTION (complex_embeddings l)
                         (\g. (x$i$j) g + (z0$i$j) g))
                        :((B->complex)->complex)^2^2))
                  <= B * sum FF (\k. abs(c k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!TT. FINITE TT
        ==> TT SUBSET (FF:K->bool)
            ==> !z0:((B->complex)->complex)^2^2.
              (!i j. z0$i$j IN ring_carrier(infinite_adele_ring l)) /\
              (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                       g IN complex_embeddings l
                       ==> norm((z0$i$j) g) + M * sum TT (\k. abs(c k)) < d)
              ==> norm((q:((B->complex)->complex)^2^2->complex)
                        ((lambda i j. RESTRICTION (complex_embeddings l)
                         (\g. ((x:((B->complex)->complex)^2^2)$i$j) g +
                              (z0$i$j) g +
                              vsum TT (\k. Cx(c k) *
                                (((m:K->((B->complex)->complex)^2^2) k)$i$j)
                        g)))
                        :((B->complex)->complex)^2^2) -
                       q((lambda i j. RESTRICTION (complex_embeddings l)
                         (\g. (x$i$j) g + (z0$i$j) g))
                        :((B->complex)->complex)^2^2))
                  <= B * sum TT (\k. abs(c k))`
  (fun th -> MP_TAC(SPEC `FF:K->bool` th) THEN ASM_REWRITE_TAC[SUBSET_REFL])
      THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[SUM_CLAUSES; VSUM_CLAUSES; COMPLEX_VEC_0; COMPLEX_ADD_RID;
                COMPLEX_SUB_REFL; COMPLEX_NORM_CX; REAL_ABS_NUM;
                REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:K`; `TT:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  ASM_SIMP_TAC[SUM_CLAUSES; VSUM_CLAUSES] THEN
  X_GEN_TAC `z0:((B->complex)->complex)^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z0b")) THEN
  SUBGOAL_THEN `&0 <= sum TT (\k:K. abs(c k))` ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. abs s <= abs(c(k:K))
        ==> (!i j. (((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
         (\g. ((z0:((B->complex)->complex)^2^2)$i$j) g +
              Cx s * (((m:K->((B->complex)->complex)^2^2) k)$i$j) g))
       :((B->complex)->complex)^2^2))$i$j IN ring_carrier(infinite_adele_ring
           l)) /\
            (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                     g IN complex_embeddings l
                     ==> norm(((((lambda i j. RESTRICTION (complex_embeddings (
                        l:B ring))
         (\g. ((z0:((B->complex)->complex)^2^2)$i$j) g +
              Cx s * (((m:K->((B->complex)->complex)^2^2) k)$i$j) g))
       :((B->complex)->complex)^2^2))$i$j) g) <=
                         norm((z0$i$j) g) + abs(c k) * M)`
  (LABEL_TAC "zs") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_COMPONENT_IN_CARRIER THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `(z0:((B->complex)->complex)^2^2)$i$j`;
        `((m:K->((B->complex)->complex)^2^2) k)$i$j`; `s:real`] ent2) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INFINITE_ADELE_MATRIX_ENTRY] THEN
      MATCH_MP_TAC(NORM_ARITH
       `norm(w:complex) <= b ==> norm(z + w) <= norm z + b`) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `q:((B->complex)->complex)^2^2->complex`;
                 p_tm; `(m:K->((B->complex)->complex)^2^2) k`;
                 `V:(((B->complex)->complex)^2^2)->bool`; `B:real`;
                 `(c:K->real) k`] seg530) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((lambda i j. RESTRICTION (complex_embeddings l)
         (\e. ((((lambda i j. RESTRICTION (complex_embeddings (l:B ring))
        (\g. ((x:((B->complex)->complex)^2^2)$i$j) g +
             ((z0:((B->complex)->complex)^2^2)$i$j) g))
      :((B->complex)->complex)^2^2))$i$j) e + Cx s *
              (((m:K->((B->complex)->complex)^2^2) k)$i$j) e))
       :((B->complex)->complex)^2^2) =
      (lambda i j. RESTRICTION (complex_embeddings l)
         (\g. ((x:((B->complex)->complex)^2^2)$i$j) g + ((((lambda i j.
             RESTRICTION (complex_embeddings (l:B ring))
         (\g. ((z0:((B->complex)->complex)^2^2)$i$j) g +
              Cx s * (((m:K->((B->complex)->complex)^2^2) k)$i$j) g))
       :((B->complex)->complex)^2^2))$i$j) g))`
    SUBST1_TAC THENL
     [REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN
         SIMP_TAC[INFINITE_ADELE_MATRIX_ENTRY] THEN
      REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "zs" (MP_TAC o C MP (ASSUME `abs (s:real) <= abs(c(k:K))`) o
                   SPEC `s:real`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zsb")) THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `g:B->complex`] THEN STRIP_TAC THEN
    USE_THEN "zsb" (MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "z0b" (MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[REAL_ADD_LDISTRIB] THEN DISCH_TAC] THEN
    SUBGOAL_THEN `&0 <= M * sum TT (\k:K. abs(c k))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPEC (subst [`(c:K->real) k`,`s:real`] zs_tm)) THEN
  ANTS_TAC THENL
   [USE_THEN "zs" (MP_TAC o C MP (SPEC `abs((c:K->real)(k:K))` REAL_LE_REFL) o
                   SPEC `(c:K->real) k`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zsb")) THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `g:B->complex`] THEN STRIP_TAC THEN
    USE_THEN "zsb" (MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "z0b" (MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[REAL_ADD_LDISTRIB] THEN DISCH_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB] THEN
  MATCH_MP_TAC(NORM_ARITH
   `a:complex = a' /\ b = b' /\ c = c'
    ==> norm(a - b) <= x ==> norm(b' - c') <= y ==> norm(a' - c) <= y + x`) THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN
      SIMP_TAC[INFINITE_ADELE_MATRIX_ENTRY] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING) in
  let vcross531 = prove
 (`!(s:A->bool) (t:C->bool) (f:A#C->real^N).
     FINITE s /\ FINITE t
     ==> vsum (s CROSS t) f = vsum s (\x. vsum t (\y. f(x,y)))`,
  (* Multivariate/vectors.ml *)
  ACCEPT_TAC VSUM_CROSS) in
  let ident531 =
    let entsub = prove
   (`!(k:B ring) z w.
       z IN ring_carrier(infinite_adele_ring k) /\
       w IN ring_carrier(infinite_adele_ring k)
       ==> RESTRICTION (complex_embeddings k) (\g. z g - w g)
           IN ring_carrier(infinite_adele_ring k)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_UNIV; RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_SUB]) in
  prove
 (`!(l:B ring) (h:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2) i
     j (g:B->complex).
     number_field l /\
     (!i j. h$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\ (!i j.
         w$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ g IN complex_embeddings (l:B ring)
     ==> (w$i$j) g + vsum (complex_embeddings (l:B ring) CROSS ((1..2) CROSS ((
         1..2) CROSS (1..2))))
                       (\k. Cx((\k:(B->complex)#num#num#num. if SND(SND(SND k))
                        = 1 then Re(((h:((B->complex)->complex)^2^2)$FST(SND
                        k)$FST(SND(SND k))) (FST k) - ((w:((
                        B->complex)->complex)^2^2)$FST(SND k)$FST(SND(SND k))) (
                        FST k)) / &2 else Im(((h:((
                        B->complex)->complex)^2^2)$FST(SND k)$FST(SND(SND k))) (
                        FST k) - ((w:((B->complex)->complex)^2^2)$FST(SND
                        k)$FST(SND(SND k))) (FST k)) / &2) k) * (((\k:(
                        B->complex)#num#num#num. (lambda i j. if i = FST(SND k)
                        /\ j = FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then
                        (RESTRICTION (complex_embeddings l) (\g:B->complex. (if
                        (FST k) = g then Cx(&1) else Cx(&0)) + (if RESTRICTION (
                        ring_carrier l) (cnj o (FST k)) = g then Cx(&1) else Cx(
                        &0)))) else (RESTRICTION (complex_embeddings l) (
                        \g:B->complex. ii * ((if (FST k) = g then Cx(&1) else
                        Cx(&0)) - (if RESTRICTION (ring_carrier l) (cnj o (FST
                        k)) = g then Cx(&1) else Cx(&0)))))) else (RESTRICTION (
                        complex_embeddings l) (\g:B->complex. Cx(&0)))):((
                        B->complex)->complex)^2^2) k)$i$j) g) = (h$i$j) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`;
    `RESTRICTION (complex_embeddings l)
       (\g:B->complex. ((h:((B->complex)->complex)^2^2)$i$j) g - ((w:((
           B->complex)->complex)^2^2)$i$j) g)`]
    INFINITE_ADELE_REAL_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC entsub THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `g:B->complex` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `w + s:complex = h <=> s = h - w`] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_SIMP_TAC[vcross531; FINITE_COMPLEX_EMBEDDINGS; FINITE_CROSS;
               FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (SUBGOAL_THEN `i = 1 \/ i = 2` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)]) THEN
  (SUBGOAL_THEN `j = 1 \/ j = 2` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)]) THEN
  REWRITE_TAC[VSUM_2; FST; SND; ARITH_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_REWRITE_TAC[RESTRICTION; COMPLEX_VEC_0; COMPLEX_MUL_RZERO;
                  COMPLEX_ADD_RID; COMPLEX_ADD_LID; ARITH_EQ]) in
  let mcar531 =
    let za = prove
   (`!k:B ring. RESTRICTION (complex_embeddings k) (\g:B->complex. Cx(&0))
                IN ring_carrier(infinite_adele_ring k)`,
    GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_UNIV; RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_CX]) in
  prove
 (`!(l:B ring) (k:(B->complex)#num#num#num) i j.
     number_field l /\ FST k IN complex_embeddings (l:B ring)
     ==> (((\k:(B->complex)#num#num#num. (lambda i j. if i = FST(SND k) /\ j =
         FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then (RESTRICTION (
             complex_embeddings l) (\g:B->complex. (if (FST k) = g then Cx(&1)
                 else Cx(&0)) + (if RESTRICTION (ring_carrier l) (cnj o (FST k))
                     = g then Cx(&1) else Cx(&0)))) else (RESTRICTION (
                        complex_embeddings l) (\g:B->complex. ii * ((if (FST k)
                        = g then Cx(&1) else Cx(&0)) - (if RESTRICTION (
                        ring_carrier l) (cnj o (FST k)) = g then Cx(&1) else Cx(
                        &0)))))) else (RESTRICTION (complex_embeddings l) (
                        \g:B->complex. Cx(&0)))):((B->complex)->complex)^2^2)
                        k)$i$j) IN ring_carrier(infinite_adele_ring (l:B
                        ring))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`;
                 `RESTRICTION (complex_embeddings l) (\g:B->complex. Cx(&0))`]
                INFINITE_ADELE_REAL_SPAN) THEN
  ASM_REWRITE_TAC[za] THEN
  DISCH_THEN(MP_TAC o SPEC `FST(k:(B->complex)#num#num#num)` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE [`:((B->complex)->complex)^2`,`:A`;
                                   `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `j:num` (INST_TYPE [`:(B->complex)->complex`,`:A`;
                                   `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[za]) in
  let mnorm531 = prove
 (`!(l:B ring) (k:(B->complex)#num#num#num) i j (g:B->complex).
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ g IN complex_embeddings (l:B ring)
     ==> norm((((\k:(B->complex)#num#num#num. (lambda i j. if i = FST(SND k) /\
         j = FST(SND(SND k)) then (if SND(SND(SND k)) = 1 then (RESTRICTION (
             complex_embeddings l) (\g:B->complex. (if (FST k) = g then Cx(&1)
                 else Cx(&0)) + (if RESTRICTION (ring_carrier l) (cnj o (FST k))
                     = g then Cx(&1) else Cx(&0)))) else (RESTRICTION (
                        complex_embeddings l) (\g:B->complex. ii * ((if (FST k)
                        = g then Cx(&1) else Cx(&0)) - (if RESTRICTION (
                        ring_carrier l) (cnj o (FST k)) = g then Cx(&1) else Cx(
                        &0)))))) else (RESTRICTION (complex_embeddings l) (
                        \g:B->complex. Cx(&0)))):((B->complex)->complex)^2^2)
                        k)$i$j) g) <= &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[GSYM CX_ADD; GSYM CX_SUB; COMPLEX_NORM_MUL; COMPLEX_NORM_II;
              COMPLEX_NORM_CX] THEN
  REAL_ARITH_TAC) in
  let reim = prove
   (`!z:complex. abs(Re z) <= norm z /\ abs(Im z) <= norm z`,
    REWRITE_TAC[RE_DEF; IM_DEF; COMPONENT_LE_NORM]) in
  let nsub = (NORM_ARITH `!a b:complex. norm(a - b) <= norm a + norm b`) in
  prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex) (x:((
     B->complex)->complex)^2^2).
     number_field l /\ x IN group_carrier(general_linear_group(
         infinite_adele_ring (l:B ring))) /\
     (!u:((B->complex)->complex)^2^2.
        (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring)))
        ==> (!y:((B->complex)->complex)^2^2. y IN group_carrier(
            general_linear_group(infinite_adele_ring (l:B ring)))
                 ==> (\t:real^1. q(((lambda i j. RESTRICTION (complex_embeddings
                     l) (\e. ((y:((B->complex)->complex)^2^2)$i$j) e + Cx(drop
                        t) * ((u:((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) differentiable (at (lift(
                        &0)))) /\
            continuous_map ((general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology l)),euclidean)
              (\y:((B->complex)->complex)^2^2. vector_derivative (\t:real^1. q((
                  (lambda i j. RESTRICTION (complex_embeddings l) (\e. ((y:((
                      B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((u:((
                        B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0)))))
     ==> ?d B. &0 < d /\ &0 <= B /\
               !(h:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2)
                   (r:real).
                 (!i j. h$i$j IN ring_carrier(infinite_adele_ring (l:B ring)))
                     /\ (!i j. w$i$j IN ring_carrier(infinite_adele_ring (l:B
                        ring))) /\
                 (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ g IN
                     complex_embeddings (l:B ring)
                          ==> norm((h$i$j) g) < d /\ norm((w$i$j) g) < d /\
                              norm((h$i$j) g - (w$i$j) g) <= r)
                 ==> norm(q(((lambda i j. RESTRICTION (complex_embeddings l) (
                     \g. ((x:((B->complex)->complex)^2^2)$i$j) g + ((h:((
                        B->complex)->complex)^2^2)$i$j) g)):((
                        B->complex)->complex)^2^2)) - q(((lambda i j.
                        RESTRICTION (complex_embeddings l) (\g. ((x:((
                        B->complex)->complex)^2^2)$i$j) g + ((w:((
                        B->complex)->complex)^2^2)$i$j) g)):((
                        B->complex)->complex)^2^2))) <= B * r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dq"))) THEN
  ABBREV_TAC `(m:(B->complex)#num#num#num->((B->complex)->complex)^2^2) = (\k:(
      B->complex)#num#num#num. (lambda i j. if i = FST(SND k) /\ j = FST(SND(SND
          k)) then (if SND(SND(SND k)) = 1 then (RESTRICTION (complex_embeddings
              l) (\g:B->complex. (if (FST k) = g then Cx(&1) else Cx(&0)) + (if
                  RESTRICTION (ring_carrier l) (cnj o (FST k)) = g then Cx(&1)
                      else Cx(&0)))) else (RESTRICTION (complex_embeddings l) (
                        \g:B->complex. ii * ((if (FST k) = g then Cx(&1) else
                        Cx(&0)) - (if RESTRICTION (ring_carrier l) (cnj o (FST
                        k)) = g then Cx(&1) else Cx(&0)))))) else (RESTRICTION (
                        complex_embeddings l) (\g:B->complex. Cx(&0)))):((
                        B->complex)->complex)^2^2)` THEN
  ABBREV_TAC `FF = complex_embeddings (l:B ring) CROSS ((1..2) CROSS ((1..2)
      CROSS (1..2)))` THEN
  SUBGOAL_THEN `FINITE(FF:(B->complex)#num#num#num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "FF" THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_COMPLEX_EMBEDDINGS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:(B->complex)#num#num#num. k IN FF
            ==> FST k IN complex_embeddings (l:B ring) /\ 1 <= FST(SND k) /\
                FST(SND k) <= 2 /\
                1 <= FST(SND(SND k)) /\ FST(SND(SND k)) <= 2`
  (LABEL_TAC "kff") THENL
   [EXPAND_TAC "FF" THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(k:(B->complex)#num#num#num) i j. k IN FF ==> (((m:(
      B->complex)#num#num#num->((B->complex)->complex)^2^2) k)$i$j) IN
          ring_carrier(infinite_adele_ring (l:B ring))`
  (LABEL_TAC "mcar") THENL
   [EXPAND_TAC "m" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE mcar531) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(k:(B->complex)#num#num#num) i j g. k IN FF /\ 1 <= i /\ i <= 2 /\ 1 <= j
       /\ j <= 2 /\
                    g IN complex_embeddings (l:B ring) ==> norm((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k)$i$j) g) <= &2`
  (LABEL_TAC "mnorm") THENL
   [EXPAND_TAC "m" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE mnorm531) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `topspace ((general_linear_topology (
      infinite_adele_ring (l:B ring)) (infinite_adele_topology l)):(((
          B->complex)->complex)^2^2)topology)`; `x:((B->complex)->complex)^2^2`]
    gl_near529) THEN
  ASM_REWRITE_TAC[OPEN_IN_TOPSPACE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1"))) THEN
  SUBGOAL_THEN
   `!k:(B->complex)#num#num#num. k IN FF
            ==> ?dk. &0 < dk /\
                     !z:((B->complex)->complex)^2^2. (!i j. z$i$j IN
                        ring_carrier(infinite_adele_ring (l:B ring))) /\
                             (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                                      g IN complex_embeddings (l:B ring) ==>
                        norm((z$i$j) g) < dk)
                             ==> vector_derivative (\t:real^1. (q:((
                        B->complex)->complex)^2^2->complex)(((lambda i j.
                        RESTRICTION (complex_embeddings l) (\e. ((((lambda i j.
                        RESTRICTION (complex_embeddings l) (\g. ((x:((
                        B->complex)->complex)^2^2)$i$j) g + ((z:((
                        B->complex)->complex)^2^2)$i$j) g)):((
                        B->complex)->complex)^2^2):((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))) IN ball(
                        vector_derivative (\t:real^1. (q:((
                        B->complex)->complex)^2^2->complex)(((lambda i j.
                        RESTRICTION (complex_embeddings l) (\e. ((x:((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))),&1)`
  (LABEL_TAC "nbk") THENL
   [X_GEN_TAC `k:(B->complex)#num#num#num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`;
      `{y:((B->complex)->complex)^2^2 | y IN topspace ((general_linear_topology
          (infinite_adele_ring (l:B ring)) (infinite_adele_topology l)):(((
              B->complex)->complex)^2^2)topology) /\
                vector_derivative (\t:real^1. (q:((
                    B->complex)->complex)^2^2->complex)(((lambda i j.
                        RESTRICTION (complex_embeddings l) (\e. ((y:((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))) IN ball(
                        vector_derivative (\t:real^1. (q:((
                        B->complex)->complex)^2^2->complex)(((lambda i j.
                        RESTRICTION (complex_embeddings l) (\e. ((x:((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))),&1)}`;
      `x:((B->complex)->complex)^2^2`] gl_near529) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\y:((B->complex)->complex)^2^2. vector_derivative (
           \t:real^1. (q:((B->complex)->complex)^2^2->complex)(((lambda i j.
               RESTRICTION (complex_embeddings l) (\e. ((y:((
                   B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                       B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0)))`; `(
                        general_linear_topology (infinite_adele_ring (l:B ring))
                        (infinite_adele_topology l)):(((
                        B->complex)->complex)^2^2)topology`;
                       `euclidean:(complex)topology`;
                       `ball(vector_derivative (\t:real^1. (q:((
                        B->complex)->complex)^2^2->complex)(((lambda i j.
                        RESTRICTION (complex_embeddings l) (\e. ((x:((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))),&1)`]
                OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
        REWRITE_TAC[OPEN_IN_EUCLIDEAN; OPEN_BALL] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        USE_THEN "dq" (MP_TAC o SPEC `(m:(B->complex)#num#num#num->((
            B->complex)->complex)^2^2) k`) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                    CENTRE_IN_BALL; REAL_LT_01] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `dk:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `dk:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:((B->complex)->complex)^2^2`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FF:(B->complex)#num#num#num->bool`;
    `\(k:(B->complex)#num#num#num) (t:real). !z:((B->complex)->complex)^2^2. (!i
        j. z$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\
        (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ g IN complex_embeddings
            (l:B ring)
                 ==> norm((z$i$j) g) < abs t)
        ==> vector_derivative (\t:real^1. (q:((
            B->complex)->complex)^2^2->complex)(((lambda i j. RESTRICTION (
                complex_embeddings l) (\e. ((((lambda i j. RESTRICTION (
                    complex_embeddings l) (\g. ((x:((
                        B->complex)->complex)^2^2)$i$j) g + ((z:((
                        B->complex)->complex)^2^2)$i$j) g)):((
                        B->complex)->complex)^2^2):((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))) IN ball(
                        vector_derivative (\t:real^1. (q:((
                        B->complex)->complex)^2^2->complex)(((lambda i j.
                        RESTRICTION (complex_embeddings l) (\e. ((x:((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))),&1)`]
                        FINITE_UNIFORM_EPSILON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:(B->complex)#num#num#num` THEN DISCH_TAC
       THEN
    USE_THEN "nbk" (MP_TAC o C MATCH_MP (ASSUME `(k:(B->complex)#num#num#num) IN
        FF`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `dk:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `dk:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    X_GEN_TAC `z:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LTE_TRANS `abs (t:real)` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ue" o BETA_RULE))) THEN
  SUBGOAL_THEN
   `?d0. &0 < d0 /\
         !z:((B->complex)->complex)^2^2. (!i j. z$i$j IN ring_carrier(
             infinite_adele_ring (l:B ring))) /\
                 (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                          g IN complex_embeddings (l:B ring) ==> norm((z$i$j) g)
                        < d0)
                 ==> ((lambda i j. RESTRICTION (complex_embeddings l) (\g. ((x:(
                     (B->complex)->complex)^2^2)$i$j) g + ((z:((
                        B->complex)->complex)^2^2)$i$j) g)):((
                        B->complex)->complex)^2^2) IN group_carrier(
                        general_linear_group(infinite_adele_ring (l:B ring))) /\
                     !k. k IN FF ==> vector_derivative (\t:real^1. (q:((
                        B->complex)->complex)^2^2->complex)(((lambda i j.
                        RESTRICTION (complex_embeddings l) (\e. ((((lambda i j.
                        RESTRICTION (complex_embeddings l) (\g. ((x:((
                        B->complex)->complex)^2^2)$i$j) g + ((z:((
                        B->complex)->complex)^2^2)$i$j) g)):((
                        B->complex)->complex)^2^2):((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))) IN ball(
                        vector_derivative (\t:real^1. (q:((
                        B->complex)->complex)^2^2->complex)(((lambda i j.
                        RESTRICTION (complex_embeddings l) (\e. ((x:((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))),&1)`
  (X_CHOOSE_THEN `d0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d0")))
  THENL
   [EXISTS_TAC `min d1 (e / &2)` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; REAL_HALF] THEN
    X_GEN_TAC `z:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "d1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      X_GEN_TAC `k:(B->complex)#num#num#num` THEN DISCH_TAC THEN
      USE_THEN "ue" (MP_TAC o SPECL [`k:(B->complex)#num#num#num`; `e / &2`])
          THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\k:(B->complex)#num#num#num. norm(vector_derivative (
      \t:real^1. (q:((B->complex)->complex)^2^2->complex)(((lambda i j.
          RESTRICTION (complex_embeddings l) (\e. ((x:((
              B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                  B->complex)#num#num#num->((B->complex)->complex)^2^2) k):((
                      B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0)))) + &1`;
                        `FF:(B->complex)#num#num#num->bool`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:real` (LABEL_TAC "ab"))
      THEN
  ABBREV_TAC `dd = d0 / (&1 + &2 * &(CARD(FF:(B->complex)#num#num#num->bool)))`
      THEN
  SUBGOAL_THEN `&0 < (dd:real) /\ dd + &2 * (&(CARD(FF:(
      B->complex)#num#num#num->bool))
      * dd) = d0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dd" THEN MP_TAC(SPEC `CARD(FF:(B->complex)#num#num#num->bool)`
       REAL_POS) THEN
    UNDISCH_TAC `&0 < (d0:real)` THEN
    REWRITE_TAC[IMP_IMP] THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`dd:real`; `abs a * &(CARD(FF:(
      B->complex)#num#num#num->bool)) / &2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:((B->complex)->complex)^2^2`; `w:((
      B->complex)->complex)^2^2`; `r:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hw"))) THEN
  ABBREV_TAC `(c:(B->complex)#num#num#num->real) = (\k:(B->complex)#num#num#num.
      if SND(SND(SND k)) = 1 then Re(((h:((B->complex)->complex)^2^2)$FST(SND
          k)$FST(SND(SND k))) (FST k) - ((w:((B->complex)->complex)^2^2)$FST(SND
              k)$FST(SND(SND k))) (FST k)) / &2 else Im(((h:((
                  B->complex)->complex)^2^2)$FST(SND k)$FST(SND(SND k))) (FST k)
                      - ((w:((B->complex)->complex)^2^2)$FST(SND k)$FST(SND(SND
                        k))) (FST k)) / &2)` THEN
  SUBGOAL_THEN
   `!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ g IN complex_embeddings (l:B
       ring)
            ==> ((w:((B->complex)->complex)^2^2)$i$j) g + vsum (FF:(
                B->complex)#num#num#num->bool) (\k. Cx((c:(
                    B->complex)#num#num#num->real) k) * (((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k)$i$j) g) =
                ((h:((B->complex)->complex)^2^2)$i$j) g`
  (LABEL_TAC "ident") THENL
   [MAP_EVERY EXPAND_TAC ["m"; "c"; "FF"] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE ident531) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k:(B->complex)#num#num#num. k IN FF ==> abs(c k) <= dd /\ abs(c
      k) <= r / &2`
  (LABEL_TAC "cb") THENL
   [EXPAND_TAC "c" THEN X_GEN_TAC `k:(B->complex)#num#num#num` THEN DISCH_TAC
       THEN
    USE_THEN "kff" (MP_TAC o C MATCH_MP (ASSUME `(k:(B->complex)#num#num#num) IN
        FF`)) THEN
    STRIP_TAC THEN
    USE_THEN "hw" (MP_TAC o SPECL
      [`FST(SND(k:(B->complex)#num#num#num))`; `FST(SND(SND(k:(
          B->complex)#num#num#num)))`; `FST(k:(B->complex)#num#num#num)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC `((h:((B->complex)->complex)^2^2)$FST(SND(k:(
        B->complex)#num#num#num))$FST(SND(SND k))) (FST k) -
                  ((w:((B->complex)->complex)^2^2)$FST(SND k)$FST(SND(SND k))) (
                      FST k)` reim) THEN
    MP_TAC(ISPECL [`((h:((B->complex)->complex)^2^2)$FST(SND(k:(
        B->complex)#num#num#num))$FST(SND(SND k))) (FST k)`;
                   `((w:((B->complex)->complex)^2^2)$FST(SND(k:(
                       B->complex)#num#num#num))$FST(SND(SND k))) (FST k)`]
           nsub) THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `q:((B->complex)->complex)^2^2->complex`; `x:((
      B->complex)->complex)^2^2`;
    `{y:((B->complex)->complex)^2^2 | y IN group_carrier(general_linear_group(
        infinite_adele_ring (l:B ring))) /\ !k. k IN FF ==> vector_derivative (
            \t:real^1. (q:((B->complex)->complex)^2^2->complex)(((lambda i j.
                RESTRICTION (complex_embeddings l) (\e. ((y:((
                    B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))) IN ball(
                        vector_derivative (\t:real^1. (q:((
                        B->complex)->complex)^2^2->complex)(((lambda i j.
                        RESTRICTION (complex_embeddings l) (\e. ((x:((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((((m:(
                        B->complex)#num#num#num->((B->complex)->complex)^2^2)
                        k):((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))),&1)}`;
    `m:(B->complex)#num#num#num->((B->complex)->complex)^2^2`; `c:(
        B->complex)#num#num#num->real`; `abs (a:real)`; `&2:real`; `d0:real`;
            `FF:(
            B->complex)#num#num#num->bool`]
    tele530) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_POS];
      USE_THEN "mcar" ACCEPT_TAC;
      USE_THEN "mnorm" ACCEPT_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:((B->complex)->complex)^2^2`
          THEN STRIP_TAC THEN
      USE_THEN "d0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`k:(B->complex)#num#num#num`; `y:((
          B->complex)->complex)^2^2`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "dq" (MP_TAC o SPEC `(m:(B->complex)#num#num#num->((
           B->complex)->complex)^2^2) k`) THEN ASM_SIMP_TAC[];
        FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(k:(B->complex)#num#num#num)
            IN FF`)) THEN
        USE_THEN "ab" (MP_TAC o C MATCH_MP (ASSUME `(k:(B->complex)#num#num#num)
            IN FF`)) THEN
        REWRITE_TAC[IN_BALL] THEN CONV_TAC NORM_ARITH]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:((B->complex)->complex)^2^2`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`FF:(B->complex)#num#num#num->bool`; `\k:(
        B->complex)#num#num#num. abs((c:(B->real^2)#num#num#num->real) k)`;
            `dd:real`] SUM_BOUND) THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "hw" (MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((lambda i j. RESTRICTION (complex_embeddings l) (\g. ((x:((
      B->complex)->complex)^2^2)$i$j) g + ((w:((B->complex)->complex)^2^2)$i$j)
          g + vsum (FF:(B->complex)#num#num#num->bool) (\k. Cx((c:(
              B->complex)#num#num#num->real) k) * (((m:(
                  B->complex)#num#num#num->((B->complex)->complex)^2^2) k)$i$j)
                      g))):((B->complex)->complex)^2^2) = ((lambda i j.
                        RESTRICTION (complex_embeddings l) (\g. ((x:((
                        B->complex)->complex)^2^2)$i$j) g + ((h:((
                        B->complex)->complex)^2^2)$i$j) g)):((
                        B->complex)->complex)^2^2)` SUBST1_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN REPEAT STRIP_TAC THEN
    USE_THEN "ident" (MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `(y:real) <= z ==> x <= y ==> x <= z`) THEN
  TRANS_TAC REAL_LE_TRANS
    `abs a * (&(CARD(FF:(B->complex)#num#num#num->bool)) * (r / &2))` THEN
        CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC SUM_BOUND THEN ASM_SIMP_TAC[];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Derivative at 0 along a curve x + t v + t^2 R(t) with R bounded.          *)
(* ------------------------------------------------------------------------- *)

let ARCH_LINE_DERIV_CURVE_CHAIN =
  let arith531 = prove
 (`!t a b c e d:real.
     abs t < &1 /\ &0 <= a /\ a <= c /\ &0 <= b /\ b <= e /\
     abs t * (c + e) < d
     ==> abs t * a + abs(t pow 2) * b < d /\ abs t * a < d /\
         abs(t pow 2) * b <= e * t pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((t:real) pow 2) = abs t * abs t /\ t pow 2 = abs t * abs t`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[REAL_POW_2; REAL_ABS_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `t:real` REAL_ABS_POS) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`abs (t:real)`; `a:real`; `c:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`abs (t:real)`; `b:real`; `e:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`abs (t:real) * abs t`; `b:real`; `e:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`abs (t:real)`; `&1:real`; `abs (t:real) * b`] REAL_LE_RMUL)
      THEN
  MP_TAC(SPECL [`abs (t:real)`; `abs (t:real)`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`abs (t:real)`; `b:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`abs (t:real)`; `a:real`] REAL_LE_MUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC) in
  let kb531 =
    let lamcar = prove
   (`!(l:B ring) (F:num->num->(B->complex)->complex).
       (!i j. RESTRICTION (complex_embeddings l) (F i j) IN ring_carrier(
           infinite_adele_ring (l:B ring)))
       ==> !i j. (((lambda i j. RESTRICTION (complex_embeddings l) (F i j))
                  :((B->complex)->complex)^2^2)$i$j) IN ring_carrier(
                      infinite_adele_ring (l:B ring))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `i:num` (INST_TYPE [`:((B->complex)->complex)^2`,`:A`;
                                     `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
    DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `j:num` (INST_TYPE [`:(B->complex)->complex`,`:A`;
                                     `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
    DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2]) in
  let ent3 = prove
   (`!(k:B ring) z w a b.
       z IN ring_carrier(infinite_adele_ring k) /\
       w IN ring_carrier(infinite_adele_ring k)
       ==> RESTRICTION (complex_embeddings k) (\g. Cx a * z g + Cx b * w g)
           IN ring_carrier(infinite_adele_ring k) /\
           RESTRICTION (complex_embeddings k) (\g. Cx a * z g)
           IN ring_carrier(infinite_adele_ring k)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_UNIV; RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_ADD; CNJ_MUL;
                 CNJ_CX]) in
  prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex) (x:((
     B->complex)->complex)^2^2) (v:((B->complex)->complex)^2^2) (R:real->((
         B->complex)->complex)^2^2)
    d0 bd d B mv t.
     (!(h:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2) (r:real).
        (!i j. h$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\ (!i j.
            w$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\
        (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ g IN complex_embeddings
            (l:B ring)
                 ==> norm((h$i$j) g) < d /\ norm((w$i$j) g) < d /\
                     norm((h$i$j) g - (w$i$j) g) <= r)
        ==> norm(q(((lambda i j. RESTRICTION (complex_embeddings l) (\g. ((x:((
            B->complex)->complex)^2^2)$i$j) g + ((h:((
                B->complex)->complex)^2^2)$i$j) g)):((
                    B->complex)->complex)^2^2)) - q(((lambda i j. RESTRICTION (
                        complex_embeddings l) (\g. ((x:((
                        B->complex)->complex)^2^2)$i$j) g + ((w:((
                        B->complex)->complex)^2^2)$i$j) g)):((
                        B->complex)->complex)^2^2))) <= B * r) /\
     (!i j. v$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\
     (!t i j. abs t < d0 ==> ((R t)$i$j) IN ring_carrier(infinite_adele_ring (
         l:B ring))) /\
     (!t i j g. abs t < d0 /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                g IN complex_embeddings (l:B ring) ==> norm(((R t)$i$j) g) <=
                    bd) /\
     (!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ g IN complex_embeddings (
         l:B ring)
              ==> norm((v$i$j) g) <= mv) /\
     abs t < d0 /\ abs t < &1 /\ abs t * (abs mv + abs bd) < d
     ==> norm(q((lambda i j. RESTRICTION (complex_embeddings l)
                  (\g. (x$i$j) g + Cx t * (v$i$j) g +
                       Cx(t pow 2) * ((R t)$i$j) g)):((
                        B->complex)->complex)^2^2) -
              q((lambda i j. RESTRICTION (complex_embeddings l)
                  (\e. (x$i$j) e + Cx t * (v$i$j) e)):((
                      B->complex)->complex)^2^2))
         <= B * (abs bd * t pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(lambda i j. RESTRICTION (complex_embeddings l)
       (\g. Cx t * ((v:((B->complex)->complex)^2^2)$i$j) g + Cx(t pow 2) * (((
           R:real->((B->complex)->complex)^2^2) t)$i$j) g)):((
               B->complex)->complex)^2^2`;
    `(lambda i j. RESTRICTION (complex_embeddings l)
       (\g. Cx t * ((v:((B->complex)->complex)^2^2)$i$j) g)):((
           B->complex)->complex)^2^2`;
    `abs (bd:real) * t pow 2`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC lamcar THEN REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `(v:((B->complex)->complex)^2^2)$i$j`; `((
          R:real->((B->complex)->complex)^2^2) t)$i$j`;
                     `t:real`; `(t:real) pow 2`] ent3) THEN
      ASM_SIMP_TAC[ETA_AX];
      MATCH_MP_TAC lamcar THEN REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `(v:((B->complex)->complex)^2^2)$i$j`; `(v:((
          B->complex)->complex)^2^2)$i$j`;
                     `t:real`; `(t:real) pow 2`] ent3) THEN
      ASM_SIMP_TAC[ETA_AX];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
          ASM_SIMP_TAC[INFINITE_ADELE_MATRIX_ENTRY] THEN
      REWRITE_TAC[COMPLEX_ADD_SUB] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`; `g:B->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`t:real`; `i:num`; `j:num`; `g:B->complex`])
          THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(ISPECL [`Cx t * ((v:((B->complex)->complex)^2^2)$i$j) g`;
                     `Cx(t pow 2) * (((R:real->((B->complex)->complex)^2^2)
                        t)$i$j) g`] NORM_TRIANGLE) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MP_TAC(SPECL [`t:real`; `norm(((v:((B->complex)->complex)^2^2)$i$j) g)`;
                    `norm((((R:real->((B->complex)->complex)^2^2) t)$i$j) g)`;
                        `abs (mv:real)`; `abs (bd:real)`;
                    `d:real`] arith531) THEN
      ANTS_TAC THENL [REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC;
                      REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> a <= c ==> b <= c`) THEN
  AP_TERM_TAC THEN BINOP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[INFINITE_ADELE_MATRIX_ENTRY]) in
  let arith = prove
   (`!t B b e:real. abs t * (abs B * abs b) <= e
                    ==> B * (abs b * t pow 2) <= e * abs t`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(t:real) pow 2 = abs t * abs t` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`B:real`; `abs (B:real)`; `abs (b:real) * abs t * abs t`]
        REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`abs (t:real) * (abs B * abs b)`; `e:real`; `abs (t:real)`]
        REAL_LE_RMUL)
        THEN
    MP_TAC(SPECL [`abs (b:real)`; `abs (t:real) * abs t`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`abs (t:real)`; `abs (t:real)`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_ABS_LE] THEN ASM_SIMP_TAC[] THEN
    REAL_ARITH_TAC) in
  let nfin = (NORM_ARITH
   `!a b:complex X Y:real. norm b <= &0 ==> norm a <= X ==> X <= Y
                           ==> norm(a - b) <= Y`) in
  prove
 (`!(l:B ring) (q:((B->complex)->complex)^2^2->complex) (x:((
     B->complex)->complex)^2^2) (v:((B->complex)->complex)^2^2) (R:real->((
         B->complex)->complex)^2^2) d0 bd.
     number_field l /\ x IN group_carrier(general_linear_group(
         infinite_adele_ring (l:B ring))) /\
     (!u:((B->complex)->complex)^2^2.
        (!i j. u$i$j IN ring_carrier(infinite_adele_ring (l:B ring)))
        ==> (!y:((B->complex)->complex)^2^2. y IN group_carrier(
            general_linear_group(infinite_adele_ring (l:B ring)))
                 ==> (\t:real^1. q(((lambda i j. RESTRICTION (complex_embeddings
                     l) (\e. ((y:((B->complex)->complex)^2^2)$i$j) e + Cx(drop
                        t) * ((u:((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) differentiable (at (lift(
                        &0)))) /\
            continuous_map ((general_linear_topology (infinite_adele_ring (l:B
                ring)) (infinite_adele_topology l)),euclidean)
              (\y:((B->complex)->complex)^2^2. vector_derivative (\t:real^1. q((
                  (lambda i j. RESTRICTION (complex_embeddings l) (\e. ((y:((
                      B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((u:((
                        B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) (at (lift(&0))))) /\
     (!i j. v$i$j IN ring_carrier(infinite_adele_ring (l:B ring))) /\ &0 < d0 /\
     (!t i j. abs t < d0 ==> ((R t)$i$j) IN ring_carrier(infinite_adele_ring (
         l:B ring))) /\
     (!t i j g. abs t < d0 /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                g IN complex_embeddings (l:B ring) ==> norm(((R t)$i$j) g) <=
                    bd)
     ==> ((\t:real^1. q(((lambda i j. RESTRICTION (complex_embeddings l) (\g. ((
         x:((B->complex)->complex)^2^2)$i$j) g + Cx(drop t) * ((v:((
             B->complex)->complex)^2^2)$i$j) g + Cx(drop t pow 2) * (((R:real->(
                 (B->complex)->complex)^2^2) (drop t))$i$j) g)):((
                     B->complex)->complex)^2^2))) has_vector_derivative
          vector_derivative (\t:real^1. q(((lambda i j. RESTRICTION (
              complex_embeddings l) (\e. ((x:((B->complex)->complex)^2^2)$i$j) e
                  + Cx(drop t) * ((v:((B->complex)->complex)^2^2)$i$j) e)):((
                      B->complex)->complex)^2^2))) (at (lift(&0))))
         (at (lift(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dq") STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`l:B ring`; `q:((B->complex)->complex)^2^2->complex`; `x:((
      B->complex)->complex)^2^2`]
    ARCH_LINE_DERIV_LOCAL_LIPSCHITZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (X_CHOOSE_THEN `B:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`\p:num#num#(B->complex). norm((((v:((B->complex)->complex)^2^2)$FST p)$FST(
       SND p)) (SND(SND p)))`;
    `(1..2) CROSS ((1..2) CROSS complex_embeddings (l:B ring))`]
        UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_COMPLEX_EMBEDDINGS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mv:real` ASSUME_TAC) THEN
  SUBGOAL_THEN `!i j g. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ g IN
      complex_embeddings (l:B ring)
                        ==> norm(((v:((B->complex)->complex)^2^2)$i$j) g) <= mv`
                        ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(i:num,j:num,g:B->complex)`) THEN
    ASM_REWRITE_TAC[IN_CROSS; IN_NUMSEG];
    ALL_TAC] THEN
  USE_THEN "dq" (MP_TAC o C MATCH_MP
    (ASSUME `!i j. ((v:((B->complex)->complex)^2^2)$i$j) IN ring_carrier(
        infinite_adele_ring (l:B ring))`)) THEN
  DISCH_THEN(MP_TAC o SPEC `x:((B->complex)->complex)^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[VECTOR_DERIVATIVE_WORKS] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\t:real^1. q(((lambda i j. RESTRICTION (complex_embeddings l) (\g. ((x:((
       B->complex)->complex)^2^2)$i$j) g + Cx(drop t) * ((v:((
           B->complex)->complex)^2^2)$i$j) g + Cx(drop t pow 2) * (((R:real->((
               B->complex)->complex)^2^2) (drop t))$i$j) g)):((
                   B->complex)->complex)^2^2)) - q(((lambda i j. RESTRICTION (
                       complex_embeddings l) (\e. ((x:((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((v:((
                        B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))) has_vector_derivative
     vec 0) (at (lift(&0)))` ASSUME_TAC THENL
   [REWRITE_TAC[has_vector_derivative; HAS_DERIVATIVE_AT_ALT;
                VECTOR_MUL_RZERO; LINEAR_ZERO; VECTOR_SUB_RZERO] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    EXISTS_TAC `min (min d0 (&1))
                    (min (d / (abs mv + abs bd + &1))
                         (e / (abs B * abs bd + &1)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_LT_MIN] THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC REAL_LT_DIV) THEN
      MP_TAC(SPEC `mv:real` REAL_ABS_POS) THEN
      MP_TAC(SPEC `bd:real` REAL_ABS_POS) THEN
      MP_TAC(SPEC `B:real` REAL_ABS_POS) THEN
      MP_TAC(SPECL [`abs (B:real)`; `abs (bd:real)`] REAL_LE_MUL) THEN
      REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_LIFT; GSYM LIFT_SUB; NORM_LIFT; LIFT_DROP;
                REAL_SUB_RZERO] THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs t * (abs (mv:real) + abs bd) < d /\
                  abs t * (abs B * abs bd) <= e` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [TRANS_TAC REAL_LET_TRANS `abs (t:real) * (abs mv + abs bd + &1)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
          REAL_ARITH_TAC;
          ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ;
                       REAL_ARITH `&0 < abs (a:real) + abs b + &1`]];
        TRANS_TAC REAL_LE_TRANS `abs (t:real) * (abs B * abs bd + &1)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
          REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LT_IMP_LE THEN
          ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ; REAL_LE_MUL; REAL_ABS_POS;
                       REAL_ARITH `&0 <= (x:real) ==> &0 < x + &1`]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `q:((B->complex)->complex)^2^2->complex`; `x:((
        B->complex)->complex)^2^2`; `v:((B->complex)->complex)^2^2`;
                   `R:real->((B->complex)->complex)^2^2`; `d0:real`; `bd:real`;
                       `d:real`; `B:real`;
                   `mv:real`; `t:real`] kb531) THEN
    MP_TAC(ISPECL [`l:B ring`; `q:((B->complex)->complex)^2^2->complex`; `x:((
        B->complex)->complex)^2^2`; `v:((B->complex)->complex)^2^2`;
                   `R:real->((B->complex)->complex)^2^2`; `d0:real`; `bd:real`;
                       `d:real`; `B:real`;
                   `mv:real`; `&0:real`] kb531) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`t:real`; `B:real`; `bd:real`; `e:real`] arith) THEN
    ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_MUL_RZERO] THEN
    MATCH_ACCEPT_TAC nfin;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:real^1. (q:((B->complex)->complex)^2^2->complex)(((lambda i
      j. RESTRICTION (complex_embeddings l) (\e. ((x:((
          B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((v:((
              B->complex)->complex)^2^2)$i$j) e)):((
                  B->complex)->complex)^2^2))`;
                 `vector_derivative (\t:real^1. (q:((
                     B->complex)->complex)^2^2->complex)(((lambda i j.
                        RESTRICTION (complex_embeddings l) (\e. ((x:((
                        B->complex)->complex)^2^2)$i$j) e + Cx(drop t) * ((v:((
                        B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2)))
                    (at (lift(&0)))`;
                 `\t:real^1. (q:((B->complex)->complex)^2^2->complex)(((lambda i
                     j. RESTRICTION (complex_embeddings l) (\g. ((x:((
                        B->complex)->complex)^2^2)$i$j) g + Cx(drop t) * ((v:((
                        B->complex)->complex)^2^2)$i$j) g + Cx(drop t pow 2) * (
                        ((R:real->((B->complex)->complex)^2^2) (drop t))$i$j)
                        g)):((B->complex)->complex)^2^2)) -
                             q(((lambda i j. RESTRICTION (complex_embeddings l)
                        (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx(drop
                        t) * ((v:((B->complex)->complex)^2^2)$i$j) e)):((
                        B->complex)->complex)^2^2))`;
                 `vec 0:complex`; `at (lift(&0))`]
    HAS_VECTOR_DERIVATIVE_ADD) THEN
  ASM_REWRITE_TAC[VECTOR_ADD_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;
