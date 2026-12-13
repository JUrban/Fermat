(* ========================================================================= *)
(* Langlands-Tunnell at 3, the global elliptic comparison: the adelic torus  *)
(* of an elliptic element. For a number field k and an elliptic c in GL2(k)  *)
(* (gl2_elliptic_cell k: the characteristic polynomial of c has no root in   *)
(* k) let L = mat2_algebra k c be the quadratic field k + k c                *)
(* (Library/mat2_algebra.ml). The centralizer of the image c' of c in GL2 of *)
(* the adeles of k is, as a topological group, the idele group of L; so it   *)
(* has a Haar measure, and the bands of its fundamental domains modulo the   *)
(* rational centralizer have finite measure.                                 *)
(*                                                                           *)
(*   ADELE_GL2_CENTRALIZER_IDELE_ISOMORPHISM                                 *)
(*       there is an isomorphism of groups and homeomorphism psi from the    *)
(*       centralizer (subspace topology of GL2 of the adeles) onto the       *)
(*       ideles of L (idele_topology L) that takes rational points to        *)
(*       principal ideles, scalars to base changes, and the idele norm of    *)
(*       the determinant to the idele norm of L                              *)
(*   ADELE_GL2_CENTRALIZER_HAAR_EXISTS                                       *)
(*       the centralizer has a Haar measure                                  *)
(*   ADELE_GL2_CENTRALIZER_BAND_POS_FINITE                                   *)
(*       for a Haar measure nu of the centralizer and 0 < a < b: there is a  *)
(*       fundamental domain of the rational centralizer (the image of the    *)
(*       centralizer of c in GL2(k), acting by left products), and for every *)
(*       such domain the part where a <= |det| <= b has finite and positive  *)
(*       measure                                                             *)
(*   ORBTI_ADELE_RING_ISOMORPHISM                                            *)
(*       the ring isomorphism psi behind them, from mat2_algebra             *)
(*       (adele_ring k) c' (the commutant of c' in the 2 x 2 matrices over   *)
(*       the adeles) onto adele_ring L, psi(a 1 + b c') = T a + T b * c with *)
(*       T = adele_transport (k,L) (ring_matrix_scalar k) the base change    *)
(*                                                                           *)
(* Method. psi is a ring homomorphism by the universal property of r + r c   *)
(* (RING_HOMOMORPHISM_MAT2_ALGEBRA: c * c = tr(c) c - det(c)). With the      *)
(* conjugation s of L over k and sg = adele_transport (L,L) s: T a + T b c   *)
(* = 0 gives T b (c - s c) = 0 after applying sg, so psi is injective; for   *)
(* an adele z of L the adeles y = (z - sg z) / (c - s c) and x = z - y c are *)
(* fixed by sg, and a fixed adele is a base change (ADELE_BASECHANGE_FIXED   *)
(* of FLT/cbd_orb_normclass.ml: Galois descent for adeles), so psi is        *)
(* onto. A ring isomorphism maps units onto units. psi is continuous into    *)
(* the ideles because it and its inverse are continuous into the adeles      *)
(* (the entries of a matrix and of its inverse are continuous on GL2), and   *)
(* a continuous bijective homomorphism of locally compact Hausdorff second   *)
(* countable groups is open (OPEN_MAP_SIGMA_COMPACT_GROUP_EPIMORPHISM). The  *)
(* Haar measure of the ideles of L (EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD)  *)
(* is carried back along psi (HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM).         *)
(* The norm: y * sg y = T (idelic norm of y) (IDELE_GALOIS_NORM) and         *)
(* (T a + T b c)(T a + T b (s c)) = T (det (a 1 + b c')), T is injective,    *)
(* and the idele norm of L is that of k after the idelic norm                *)
(* (IDELE_NORM_IDELIC_NORM). The bands: psi takes the rational centralizer   *)
(* onto the principal ideles of L and a Haar measure nu to a Haar measure    *)
(* of the ideles, so fundamental domains correspond                          *)
(* (FUNDAMENTAL_DOMAIN_IMAGE_GROUP_ISOMORPHISM in both directions), and the  *)
(* band of the image is the image of the band; then                          *)
(* IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE and                         *)
(* EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE for L.              *)
(*                                                                           *)
(* The general lemmas have no prefix; the theorems that only this file uses  *)
(* are named ORBTI_; three of them are copies of lemmas of                   *)
(* FLT/thetalift.ml (continuity into the ideles). Loading: the needs         *)
(* lines below in this order; type_invention_error is off around them and    *)
(* on for the text.                                                          *)
(* FLT/adelichaar.ml and the five files after it set no numeral              *)
(* priorities: each is read here under the order of the priorities of a      *)
(* load that ran (complex, real, num, int for the first three:               *)
(* adelichaar.ml loaded alone, the other two in the chain of                 *)
(* FLT/cbd_defs.ml; num, complex, real, int for the last three:              *)
(* ideleclass_haar.ml in that chain, the other two loaded alone). The file   *)
(* pins the numeral priorities after its needs lines and restores the        *)
(* interface at its end.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 46 theorems of this file are kept.  *)

let cbd_orb_torus_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_orb_normclass.ml";;
type_invention_error := false;;
needs "FLT/cbd_orb_matalgebra.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/adelichaar.ml";;
type_invention_error := false;;
needs "FLT/exactfundomain.ml";;
type_invention_error := false;;
needs "FLT/idelenormone.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ideleclass_haar.ml";;
type_invention_error := false;;
needs "FLT/idele_haarexist.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := true;;

let cbd_orb_torus_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The matrices a 1 + b c of mat2_algebra r c: sums, the unit matrix, the    *)
(* entries.                                                                  *)
(* ------------------------------------------------------------------------- *)

let MAT2_ALGEBRA_ADD = prove
 (`!(r:A ring) (c:A^2^2) a1 b1 a2 b2.
        ring_matrix r c /\
        a1 IN ring_carrier r /\ b1 IN ring_carrier r /\
        a2 IN ring_carrier r /\ b2 IN ring_carrier r
        ==> ring_matrix_add r
              (ring_matrix_add r (ring_matrix_scalar r a1)
                 (ring_matrix_mul r (ring_matrix_scalar r b1) c))
              (ring_matrix_add r (ring_matrix_scalar r a2)
                 (ring_matrix_mul r (ring_matrix_scalar r b2) c)) =
            ring_matrix_add r (ring_matrix_scalar r (ring_add r a1 a2))
              (ring_matrix_mul r (ring_matrix_scalar r (ring_add r b1 b2))
                 c)`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT STRIP_TAC THEN
  RING_MAT2_EQ_TAC);;

let MAT2_ALGEBRA_SPAN_ONE = prove
 (`!(r:A ring) (c:A^2^2).
        ring_matrix r c
        ==> ring_matrix_add r (ring_matrix_scalar r (ring_1 r))
              (ring_matrix_mul r (ring_matrix_scalar r (ring_0 r)) c) =
            ring_matrix_1 r`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT STRIP_TAC THEN
  RING_MAT2_EQ_TAC);;

let MAT2_ALGEBRA_COMPONENT = prove
 (`!(r:A ring) (c:A^2^2) a b.
        ring_matrix r c /\ a IN ring_carrier r /\ b IN ring_carrier r
        ==> (ring_matrix_add r (ring_matrix_scalar r a)
               (ring_matrix_mul r (ring_matrix_scalar r b) c))$1$1 =
            ring_add r a (ring_mul r b (c$1$1)) /\
            (ring_matrix_add r (ring_matrix_scalar r a)
               (ring_matrix_mul r (ring_matrix_scalar r b) c))$1$2 =
            ring_mul r b (c$1$2) /\
            (ring_matrix_add r (ring_matrix_scalar r a)
               (ring_matrix_mul r (ring_matrix_scalar r b) c))$2$1 =
            ring_mul r b (c$2$1) /\
            (ring_matrix_add r (ring_matrix_scalar r a)
               (ring_matrix_mul r (ring_matrix_scalar r b) c))$2$2 =
            ring_add r a (ring_mul r b (c$2$2))`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT STRIP_TAC THEN
  RING_MAT2_NORM_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The universal property of r + r c: a ring homomorphism f from r to r' and *)
(* a root e in r' of the characteristic polynomial of c (the image under f   *)
(* of X^2 - tr(c) X + det(c)) give the ring homomorphism a 1 + b c |->       *)
(* f(a) + f(b) e, when that is a function of the matrix a 1 + b c.           *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_MAT2_ALGEBRA = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (c:A^2^2) (e:B) (psi:A^2^2->B).
        ring_homomorphism (r,r') f /\ ring_matrix r c /\
        e IN ring_carrier r' /\
        ring_mul r' e e =
        ring_sub r' (ring_mul r' (f(ring_matrix_trace r c)) e)
                    (f(ring_matrix_det r c)) /\
        (!a b. a IN ring_carrier r /\ b IN ring_carrier r
               ==> psi(ring_matrix_add r (ring_matrix_scalar r a)
                         (ring_matrix_mul r (ring_matrix_scalar r b) c)) =
                   ring_add r' (f a) (ring_mul r' (f b) e))
        ==> ring_homomorphism (mat2_algebra r c,r') psi`,
  let lemma_add = RING_RULE
   `!(s:B ring) e x1 y1 x2 y2.
        e IN ring_carrier s /\
        x1 IN ring_carrier s /\ y1 IN ring_carrier s /\
        x2 IN ring_carrier s /\ y2 IN ring_carrier s
        ==> ring_add s (ring_add s x1 x2)
                       (ring_mul s (ring_add s y1 y2) e) =
            ring_add s (ring_add s x1 (ring_mul s y1 e))
                       (ring_add s x2 (ring_mul s y2 e))`
  and lemma_mul = RING_RULE
   `!(s:B ring) e t d x1 y1 x2 y2.
        e IN ring_carrier s /\ t IN ring_carrier s /\ d IN ring_carrier s /\
        x1 IN ring_carrier s /\ y1 IN ring_carrier s /\
        x2 IN ring_carrier s /\ y2 IN ring_carrier s /\
        ring_mul s e e = ring_sub s (ring_mul s t e) d
        ==> ring_add s
              (ring_sub s (ring_mul s x1 x2)
                          (ring_mul s (ring_mul s y1 y2) d))
              (ring_mul s
                (ring_add s (ring_add s (ring_mul s x1 y2) (ring_mul s x2 y1))
                            (ring_mul s (ring_mul s y1 y2) t)) e) =
            ring_mul s (ring_add s x1 (ring_mul s y1 e))
                       (ring_add s x2 (ring_mul s y2 e))` in
  let intro (x,a,b) =
    X_GEN_TAC x THEN
    DISCH_THEN(X_CHOOSE_THEN a (X_CHOOSE_THEN b
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) in
  let i1 = intro (`x:A^2^2`,`a1:A`,`b1:A`)
  and i2 = intro (`y:A^2^2`,`a2:A`,`b2:A`)
  and curry = REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier r ==> (f:A->B) x IN ring_carrier r') /\
    ring_matrix_trace r (c:A^2^2) IN ring_carrier r /\
    ring_matrix_det r c IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                  IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [i1 THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
    MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA_SPAN_ONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_0; RING_1] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                  MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_1];
    curry THEN i1 THEN i2 THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`; `a1:A`; `b1:A`; `a2:A`; `b2:A`]
      MAT2_ALGEBRA_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    MATCH_MP_TAC lemma_add THEN ASM_SIMP_TAC[];
    curry THEN i1 THEN i2 THEN
    SUBGOAL_THEN
     `ring_mul r (b1:A) b2 IN ring_carrier r /\
      ring_sub r (ring_mul r a1 a2)
        (ring_mul r (ring_mul r b1 b2) (ring_matrix_det r (c:A^2^2)))
      IN ring_carrier r /\
      ring_add r (ring_add r (ring_mul r a1 b2) (ring_mul r a2 b1))
        (ring_mul r (ring_mul r b1 b2) (ring_matrix_trace r c))
      IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`; `a1:A`; `b1:A`; `a2:A`; `b2:A`]
      MAT2_ALGEBRA_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   RING_ADD; RING_SUB; RING_MUL]) THEN
    MATCH_MP_TAC lemma_mul THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness in the universal property: two ring homomorphisms on r + r c   *)
(* that agree on the scalar matrices and at c are equal.                     *)
(* ------------------------------------------------------------------------- *)

let MAT2_ALGEBRA_HOMOMORPHISMS_EQ = prove
 (`!(r:A ring) (r':B ring) (c:A^2^2) (f:A^2^2->B) (f':A^2^2->B).
        ring_matrix r c /\
        ring_homomorphism (mat2_algebra r c,r') f /\
        ring_homomorphism (mat2_algebra r c,r') f' /\
        (!a. a IN ring_carrier r
             ==> f(ring_matrix_scalar r a) = f'(ring_matrix_scalar r a)) /\
        f c = f' c
        ==> !x. x IN ring_carrier(mat2_algebra r c) ==> f x = f' x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP MAT2_ALGEBRA_IN_CARRIER th]) THEN
  X_GEN_TAC `x:A^2^2` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  SUBGOAL_THEN
   `ring_matrix_scalar r (a:A) IN ring_carrier(mat2_algebra r (c:A^2^2)) /\
    ring_matrix_scalar r (b:A) IN ring_carrier(mat2_algebra r c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`mat2_algebra (r:A ring) (c:A^2^2)`; `r':B ring`;
                 `f:A^2^2->B`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`mat2_algebra (r:A ring) (c:A^2^2)`; `r':B ring`;
                 `f:A^2^2->B`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`mat2_algebra (r:A ring) (c:A^2^2)`; `r':B ring`;
                 `f':A^2^2->B`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`mat2_algebra (r:A ring) (c:A^2^2)`; `r':B ring`;
                 `f':A^2^2->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The coordinates of a 1 + b c when the lower left entry of c is a unit     *)
(* with inverse u: b = (a 1 + b c)$2$1 * u and a = (a 1 + b c)$1$1 -         *)
(* b * c$1$1.                                                                *)
(* ------------------------------------------------------------------------- *)

let MAT2_ALGEBRA_COORDINATES = prove
 (`!(r:A ring) (c:A^2^2) u a b.
        ring_matrix r c /\ u IN ring_carrier r /\
        ring_mul r (c$2$1) u = ring_1 r /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_mul r
              ((ring_matrix_add r (ring_matrix_scalar r a)
                  (ring_matrix_mul r (ring_matrix_scalar r b) c))$2$1) u =
            b /\
            ring_sub r
              ((ring_matrix_add r (ring_matrix_scalar r a)
                  (ring_matrix_mul r (ring_matrix_scalar r b) c))$1$1)
              (ring_mul r
                (ring_mul r
                  ((ring_matrix_add r (ring_matrix_scalar r a)
                      (ring_matrix_mul r (ring_matrix_scalar r b) c))$2$1)
                  u)
                (c$1$1)) =
            a`,
  let lemma1 = RING_RULE
   `!(r:A ring) c21 u b.
        c21 IN ring_carrier r /\ u IN ring_carrier r /\
        b IN ring_carrier r /\ ring_mul r c21 u = ring_1 r
        ==> ring_mul r (ring_mul r b c21) u = b`
  and lemma2 = RING_RULE
   `!(r:A ring) c11 c21 u a b.
        c11 IN ring_carrier r /\ c21 IN ring_carrier r /\
        u IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_mul r c21 u = ring_1 r
        ==> ring_sub r (ring_add r a (ring_mul r b c11))
                       (ring_mul r (ring_mul r (ring_mul r b c21) u) c11) =
            a` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:A^2^2)$1$1 IN ring_carrier r /\ c$2$1 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix r (c:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MAT2_ALGEBRA_COMPONENT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cayley and Hamilton in the ring r + r c: c * c = tr(c) c - det(c).        *)
(* ------------------------------------------------------------------------- *)

let MAT2_ALGEBRA_CAYLEY_HAMILTON = prove
 (`!(r:A ring) (c:A^2^2).
        ring_matrix r c
        ==> ring_mul (mat2_algebra r c) c c =
            ring_sub (mat2_algebra r c)
              (ring_mul (mat2_algebra r c)
                 (ring_matrix_scalar r (ring_matrix_trace r c)) c)
              (ring_matrix_scalar r (ring_matrix_det r c))`,
  let lemma = prove
   (`!(r:A ring) (c:A^2^2).
        ring_matrix r c
        ==> ring_matrix_mul r c c =
            ring_matrix_add r
              (ring_matrix_mul r
                 (ring_matrix_scalar r (ring_matrix_trace r c)) c)
              (ring_matrix_map (ring_neg r)
                 (ring_matrix_scalar r (ring_matrix_det r c)))`,
    GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
    REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT STRIP_TAC THEN
    RING_MAT2_EQ_TAC) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[ring_sub] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of a unit of r + r c is its inverse as a matrix.              *)
(* ------------------------------------------------------------------------- *)

let MAT2_ALGEBRA_INV = prove
 (`!(r:A ring) (c:A^2^2) x.
        ring_matrix r c /\ ring_unit (mat2_algebra r c) x
        ==> ring_inv (mat2_algebra r c) x = ring_matrix_inv r x`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN
   `(x:A^2^2) IN group_carrier(general_linear_group r) /\
    ring_inv (mat2_algebra r c) x IN group_carrier(general_linear_group r)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_MESON_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (r:A ring):(A^2^2)group`; `x:A^2^2`;
    `ring_inv (mat2_algebra r c) (x:A^2^2)`] GROUP_LINV_EQ) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`mat2_algebra (r:A ring) (c:A^2^2)`; `x:A^2^2`]
    RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Descent for an involution. Let f be a ring monomorphism from r to r' and  *)
(* sg a ring endomorphism of r' that fixes the image of f, and let e in r'   *)
(* be such that e - sg(e) is a unit. Then f(a) + f(b) e = 0 only for a = b   *)
(* = 0 (RING_INVOLUTION_SPAN_EQ_0); and if moreover sg is an involution      *)
(* whose fixed points are the image of f, every element of r' is f(a) +      *)
(* f(b) e (RING_INVOLUTION_SPAN): r' is free over r with the basis 1, e.     *)
(* ------------------------------------------------------------------------- *)

let RING_INVOLUTION_SPAN_EQ_0 = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (sg:B->B) (e:B) a b.
        ring_monomorphism (r,r') f /\ ring_homomorphism (r',r') sg /\
        (!x. x IN ring_carrier r ==> sg(f x) = f x) /\
        e IN ring_carrier r' /\ ring_unit r' (ring_sub r' e (sg e)) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_add r' (f a) (ring_mul r' (f b) e) = ring_0 r'
        ==> a = ring_0 r /\ b = ring_0 r`,
  let lemma_conj = prove
   (`!(r:A ring) (r':B ring) (f:A->B) (sg:B->B) (e:B) a b.
        ring_homomorphism (r,r') f /\ ring_homomorphism (r',r') sg /\
        (!x. x IN ring_carrier r ==> sg(f x) = f x) /\
        e IN ring_carrier r' /\ a IN ring_carrier r /\ b IN ring_carrier r
        ==> sg(ring_add r' (f a) (ring_mul r' (f b) e)) =
            ring_add r' (f a) (ring_mul r' (f b) (sg e))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:A->B) a IN ring_carrier r' /\ f b IN ring_carrier r'`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL;
      MATCH_MP RING_HOMOMORPHISM_ADD
       (ASSUME `ring_homomorphism (r':B ring,r') (sg:B->B)`);
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (r':B ring,r') (sg:B->B)`)])
  and lemma_a = RING_RULE
   `!(s:B ring) ta tb e e' d'.
        ta IN ring_carrier s /\ tb IN ring_carrier s /\
        e IN ring_carrier s /\ e' IN ring_carrier s /\
        d' IN ring_carrier s /\
        ring_add s ta (ring_mul s tb e) = ring_0 s /\
        ring_add s ta (ring_mul s tb e') = ring_0 s /\
        ring_mul s (ring_sub s e e') d' = ring_1 s
        ==> ta = ring_0 s`
  and lemma_b = RING_RULE
   `!(s:B ring) ta tb e e' d'.
        ta IN ring_carrier s /\ tb IN ring_carrier s /\
        e IN ring_carrier s /\ e' IN ring_carrier s /\
        d' IN ring_carrier s /\
        ring_add s ta (ring_mul s tb e) = ring_0 s /\
        ring_add s ta (ring_mul s tb e') = ring_0 s /\
        ring_mul s (ring_sub s e e') d' = ring_1 s
        ==> tb = ring_0 s` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [RING_MONOMORPHISM_ALT]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `d':B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(f:A->B) a IN ring_carrier r' /\ f b IN ring_carrier r' /\
    (sg:B->B) e IN ring_carrier r'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `f:A->B`; `sg:B->B`; `e:B`; `a:A`; `b:A`]
   lemma_conj) THEN
  ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
   (ASSUME `ring_homomorphism (r':B ring,r') (sg:B->B)`)] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `(f:A->B) a = ring_0 r' /\ f b = ring_0 r'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC lemma_a THEN
      MAP_EVERY EXISTS_TAC [`(f:A->B) b`; `e:B`; `(sg:B->B) e`; `d':B`];
      MATCH_MP_TAC lemma_b THEN
      MAP_EVERY EXISTS_TAC [`(f:A->B) a`; `e:B`; `(sg:B->B) e`; `d':B`]] THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

let RING_INVOLUTION_SPAN = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (sg:B->B) (e:B) z.
        ring_homomorphism (r',r') sg /\
        (!x. x IN ring_carrier r' ==> sg(sg x) = x) /\
        (!x. x IN ring_carrier r' /\ sg x = x
             ==> ?w. w IN ring_carrier r /\ f w = x) /\
        e IN ring_carrier r' /\ ring_unit r' (ring_sub r' e (sg e)) /\
        z IN ring_carrier r'
        ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                  z = ring_add r' (f a) (ring_mul r' (f b) e)`,
  let lemma_y = RING_RULE
   `!(s:B ring) z sz e se d' sd'.
        z IN ring_carrier s /\ sz IN ring_carrier s /\
        e IN ring_carrier s /\ se IN ring_carrier s /\
        d' IN ring_carrier s /\ sd' IN ring_carrier s /\
        ring_mul s (ring_sub s e se) d' = ring_1 s /\
        ring_mul s (ring_sub s se e) sd' = ring_1 s
        ==> ring_mul s (ring_sub s sz z) sd' =
            ring_mul s (ring_sub s z sz) d'`
  and lemma_x = RING_RULE
   `!(s:B ring) z sz e se d' sd'.
        z IN ring_carrier s /\ sz IN ring_carrier s /\
        e IN ring_carrier s /\ se IN ring_carrier s /\
        d' IN ring_carrier s /\ sd' IN ring_carrier s /\
        ring_mul s (ring_sub s e se) d' = ring_1 s /\
        ring_mul s (ring_sub s se e) sd' = ring_1 s
        ==> ring_sub s sz
              (ring_mul s (ring_mul s (ring_sub s sz z) sd') se) =
            ring_sub s z
              (ring_mul s (ring_mul s (ring_sub s z sz) d') e)`
  and lemma_z = RING_RULE
   `!(s:B ring) z w.
        z IN ring_carrier s /\ w IN ring_carrier s
        ==> z = ring_add s (ring_sub s z w) w`
  and hs = ASSUME `ring_homomorphism (r':B ring,r') (sg:B->B)`
  and ytm = `ring_mul r' (ring_sub r' z ((sg:B->B) z)) d'`
  and xtm =
   `ring_sub r' z
      (ring_mul r' (ring_mul r' (ring_sub r' z ((sg:B->B) z)) d') e)` in
  let hsub = MATCH_MP RING_HOMOMORPHISM_SUB hs
  and hmul = MATCH_MP RING_HOMOMORPHISM_MUL hs
  and hone = MATCH_MP RING_HOMOMORPHISM_1 hs in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2 (LABEL_TAC "desc")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))))) THEN
  GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d':B`
   (CONJUNCTS_THEN2 ASSUME_TAC (fun h1 ->
      SUBGOAL_THEN
       `(sg:B->B) e IN ring_carrier r' /\ sg z IN ring_carrier r' /\
        sg d' IN ring_carrier r'`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(AP_TERM `sg:B->B` h1) THEN
      ASM_SIMP_TAC[hsub; hmul; hone; RING_SUB] THEN DISCH_TAC THEN
      ASSUME_TAC h1)))) THEN
  SUBGOAL_THEN
   `ring_sub r' z ((sg:B->B) z) IN ring_carrier r' /\
    ring_mul r' (ring_sub r' z (sg z)) d' IN ring_carrier r' /\
    ring_mul r' (ring_mul r' (ring_sub r' z (sg z)) d') e IN ring_carrier r'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_conj(mk_eq(mk_comb(`sg:B->B`,ytm),ytm),
            mk_eq(mk_comb(`sg:B->B`,xtm),xtm)))
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[hsub; hmul; RING_SUB; RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC lemma_y THEN
      MAP_EVERY EXISTS_TAC [`e:B`; `(sg:B->B) e`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC lemma_x THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "desc" (MP_TAC o SPEC xtm) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  USE_THEN "desc" (MP_TAC o SPEC ytm) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC lemma_z THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Two roots x, y of X^2 - t X + d in a commutative ring whose difference    *)
(* is a unit have the sum t and the product d.                               *)
(* ------------------------------------------------------------------------- *)

let RING_QUADRATIC_ROOTS_VIETA = prove
 (`!(r:A ring) t d x y.
        t IN ring_carrier r /\ d IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r x x = ring_sub r (ring_mul r t x) d /\
        ring_mul r y y = ring_sub r (ring_mul r t y) d /\
        ring_unit r (ring_sub r x y)
        ==> ring_add r x y = t /\ ring_mul r x y = d`,
  let l1 = RING_RULE
   `!(r:A ring) t d x y u.
        t IN ring_carrier r /\ d IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ u IN ring_carrier r /\
        ring_mul r x x = ring_sub r (ring_mul r t x) d /\
        ring_mul r y y = ring_sub r (ring_mul r t y) d /\
        ring_mul r (ring_sub r x y) u = ring_1 r
        ==> ring_add r x y = t`
  and l2 = RING_RULE
   `!(r:A ring) t d x y u.
        t IN ring_carrier r /\ d IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ u IN ring_carrier r /\
        ring_mul r x x = ring_sub r (ring_mul r t x) d /\
        ring_mul r y y = ring_sub r (ring_mul r t y) d /\
        ring_mul r (ring_sub r x y) u = ring_1 r
        ==> ring_mul r x y = d` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC l1 THEN MAP_EVERY EXISTS_TAC [`d:A`; `u:A`];
    MATCH_MP_TAC l2 THEN MAP_EVERY EXISTS_TAC [`t:A`; `u:A`]] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Topological groups. A continuous isomorphism of a locally compact         *)
(* Hausdorff second countable group onto a locally compact Hausdorff group   *)
(* is a homeomorphism (the open mapping theorem                              *)
(* OPEN_MAP_SIGMA_COMPACT_GROUP_EPIMORPHISM of FLT/haarmeasure.ml); a        *)
(* group that is isomorphic, as a topological group, to a group with a Haar  *)
(* measure has a Haar measure (HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM of       *)
(* FLT/haarconstruct.ml along the inverse).                                  *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_GROUP_ISOMORPHISM_HOMEOMORPHIC_MAP = prove
 (`!(G:A group) (top:A topology) (H:B group) (top':B topology) (f:A->B).
        topological_group G top /\ topological_group H top' /\
        locally_compact_space top /\ hausdorff_space top /\
        second_countable top /\
        locally_compact_space top' /\ hausdorff_space top' /\
        group_isomorphism (G,H) f /\ continuous_map (top,top') f
        ==> homeomorphic_map (top,top') f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `top:A topology`
    LOCALLY_COMPACT_SECOND_COUNTABLE_IMP_SIGMA_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `H:B group`; `top':B topology`;
    `f:A->B`] OPEN_MAP_SIGMA_COMPACT_GROUP_EPIMORPHISM) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  MATCH_MP_TAC BIJECTIVE_OPEN_IMP_HOMEOMORPHIC_MAP THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `topspace top = group_carrier (G:A group) /\
    topspace top' = group_carrier (H:B group)`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HAAR_MEASURE_ISOMORPHISM_EXISTS = prove
 (`!(G:A group) (H:B group) (top:A topology) (top':B topology) (f:A->B).
        group_isomorphism (G,H) f /\ homeomorphic_map (top,top') f /\
        topspace top = group_carrier G /\
        (?m. haar_measure H top' m)
        ==> ?m. haar_measure G top m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `m:B measure_space`)))) THEN
  SUBGOAL_THEN `topspace top' = group_carrier (H:B group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; topological_group]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `q:B->A` o
    GEN_REWRITE_RULE I [group_isomorphism]) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `q':B->A` o
    GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS]) THEN
  SUBGOAL_THEN `homeomorphic_maps (top,top') ((f:A->B),(q:B->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOMEOMORPHIC_MAPS_EQ THEN
    MAP_EVERY EXISTS_TAC [`f:A->B`; `q':B->A`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    UNDISCH_TAC `group_isomorphisms (G,H) ((f:A->B),(q:B->A))` THEN
    UNDISCH_TAC `homeomorphic_maps (top,top') ((f:A->B),(q':B->A))` THEN
    ASM_REWRITE_TAC[group_isomorphisms; homeomorphic_maps;
                    GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `pushforward_measure (q:B->A) (group_carrier (G:A group))
                        (m:B measure_space)` THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC [`H:B group`; `top':B topology`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM_ALT];
    ASM_SMT_TAC[HOMEOMORPHIC_MAPS_MAP]]);;

(* ------------------------------------------------------------------------- *)
(* A fundamental domain depends on the action only through its values on the *)
(* group and the carrier of the measure.                                     *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_ACTION_EQ = prove
 (`!(h:B->bool) (act:B->A->A) act' (m:A measure_space) s.
        (!z x. z IN h /\ x IN measure_carrier m ==> act' z x = act z x) /\
        fundamental_domain h act m s
        ==> fundamental_domain h act' m s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fundamental_domain] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:A. ?z:B. z IN h /\ (act:B->A->A) z x IN s` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE ((act':B->A->A) z) s = IMAGE (act z) s /\
      IMAGE (act' w) s = IMAGE (act w) s`
     (fun th -> REWRITE_TAC[th])
    THENL
     [CONJ_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN ASM SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The converse transport: a fundamental domain for the image measure        *)
(* under an isomorphism e comes from one for the measure itself, namely      *)
(* its image under the inverse of e                                          *)
(* (FUNDAMENTAL_DOMAIN_IMAGE_GROUP_ISOMORPHISM for the inverse, the image    *)
(* measure of the image measure being the measure).                          *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_PREIMAGE_GROUP_ISOMORPHISM = prove
 (`!(G:A group) (G':B group) (e:A->B) (h:A->bool) (h':B->bool)
     (m:A measure_space) (d':B->bool).
       group_isomorphism (G,G') e /\ h subgroup_of G /\ h' subgroup_of G' /\
       (!x. x IN group_carrier G ==> (e x IN h' <=> x IN h)) /\
       measure_carrier m = group_carrier G /\
       fundamental_domain h' (\z y. group_mul G' y z)
         (pushforward_measure e (group_carrier G') m) d'
       ==> ?d. fundamental_domain h (\z x. group_mul G x z) m d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "mc") ASSUME_TAC))))) THEN
  REWRITE_TAC[group_isomorphism; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `f:B->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP GROUP_ISOMORPHISMS_IMP_ISOMORPHISM_ALT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [group_isomorphisms]) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (e:A->B) x IN group_carrier G') /\
    (!y. y IN group_carrier G' ==> (f:B->A) y IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [group_homomorphism])) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`e:A->B`; `group_carrier (G':B group)`; `m:A measure_space`]
   PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [USE_THEN "mc" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `pushforward_measure (f:B->A) (group_carrier G)
      (pushforward_measure (e:A->B) (group_carrier G') m) = m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`e:A->B`; `f:B->A`; `\x:A. x`; `group_carrier (G':B group)`;
      `group_carrier (G:A group)`; `m:A measure_space`]
     PUSHFORWARD_MEASURE_COMPOSE) THEN
    ANTS_TAC THENL
     [USE_THEN "mc" SUBST1_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "mc" (SUBST1_TAC o SYM) THEN
    MATCH_ACCEPT_TAC PUSHFORWARD_MEASURE_ID;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G':B group`; `G:A group`; `f:B->A`; `h':B->bool`; `h:A->bool`;
    `pushforward_measure (e:A->B) (group_carrier G') m`; `d':B->bool`]
   FUNDAMENTAL_DOMAIN_IMAGE_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `IMAGE (f:B->A) d'` THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Maps into the ideles: a map into a restricted product of unit groups,     *)
(* into the finite ideles and into the ideles is continuous when it and its  *)
(* pointwise inverse are continuous into the restricted product of the rings *)
(* (the finite adeles, the adeles). COPIES, with their proofs, of            *)
(* CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNITS,                                  *)
(* CONTINUOUS_MAP_INTO_FINITE_IDELE_TOPOLOGY and                             *)
(* CONTINUOUS_MAP_INTO_IDELE_TOPOLOGY of FLT/thetalift.ml.                   *)
(* ------------------------------------------------------------------------- *)

let ORBTI_CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNITS = prove
 (`!k (tops:K->A topology) (R:K->A ring) (s:K->A->bool) (top:B topology)
     (f:B->K->A) (h:B->K->A).
        (!i. i IN k
             ==> topspace(tops i) = ring_carrier(R i) /\
                 open_in (tops i) (s i) /\ s i subring_of R i /\
                 open_in (subtopology (tops i) {x | ring_unit (R i) x})
                         {y | ring_unit (subring_generated (R i) (s i)) y}) /\
        continuous_map (top,restricted_product_topology k tops s) f /\
        continuous_map (top,restricted_product_topology k tops s) h /\
        (!x i. x IN topspace top /\ i IN k
               ==> ring_mul (R i) (f x i) (h x i) = ring_1 (R i))
        ==> continuous_map
             (top,restricted_product_topology k
                   (\i. subtopology (tops i) {x | ring_unit (R i) x})
                   (\i. {y | ring_unit (subring_generated (R i) (s i)) y}))
             f`,
  (REPEAT GEN_TAC THEN
    REWRITE_TAC[FORALL_AND_THM;
                TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
    STRIP_TAC) THEN
    (SUBGOAL_THEN
     `!i y:A. (i:K) IN k
              ==> (ring_unit (subring_generated ((R:K->A ring) i) (s i)) y <=>
                   y IN s i /\ ?z. z IN s i /\ ring_mul (R i) y z = ring_1 (R
                     i))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_unit] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `!i:K. i IN k ==> (s:K->A->bool) i SUBSET ring_carrier(R i)`
    ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC]) THEN
    (SUBGOAL_THEN
     `!x. x IN topspace top
          ==> (f:B->K->A) x IN topspace(restricted_product_topology k tops s)
            /\
              (h:B->K->A) x IN topspace(restricted_product_topology k tops s)`
    MP_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[continuous_map]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; cartesian_product;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC) THEN
    (REWRITE_TAC[continuous_map; TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY;
                cartesian_product; IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY;
                IN_INTER] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:B) IN topspace top`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[ring_unit] THEN
        ASM_SMT_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{i | i IN k /\ ~((f:B->K->A) x i IN s i)} UNION
                    {i | i IN k /\ ~((h:B->K->A) x i IN s i)}` THEN
        ASM_REWRITE_TAC[FINITE_UNION] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN ASM_SMT_TAC[]];
      ALL_TAC]) THEN
    (X_GEN_TAC `u:(K->A)->bool` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY o
      lhand o snd) THEN
    ANTS_TAC THENL [BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
      SUBST1_TAC] THEN
    BETA_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x0:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f:B->K->A) x0`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:K->A->bool`
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[OPEN_IN_SUBTOPOLOGY;
      RIGHT_IMP_EXISTS_THM;
                                     SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `w:K->A->bool`)) THEN
    (EXISTS_TAC
     `{x | x IN topspace top /\
           (f:B->K->A) x IN
           cartesian_product k
            (\i. if v i = {y | ring_unit (subring_generated ((R:K->A ring) i)
                                            (s i)) y}
                 then s i else w i)} INTER
      {x | x IN topspace top /\
           (h:B->K->A) x IN
           cartesian_product k
            (\i. if v i = {y | ring_unit (subring_generated ((R:K->A ring) i)
                                            (s i)) y}
                 then s i else topspace((tops:K->A topology) i))}` THEN
    REPEAT CONJ_TAC) THENL
    [MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
      (MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `restricted_product_topology k (tops:K->A topology) s` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
      BETA_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[OPEN_IN_TOPSPACE];
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          FINITE_SUBSET)) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
        COND_CASES_TAC THEN ASM_SMT_TAC[]]);
     RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM]) THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; cartesian_product] THEN
      REWRITE_TAC[COND_RAND; COND_EXPAND] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[EXTENSION; IN_ELIM_THM; IN_INTER]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
      REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_RINV_UNIQUE; SUBSET;
        ring_unit];
     (REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:B) IN topspace top`)) THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        free_in `x:B` (concl th) && is_comb(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "cartesian_product"
                                 with Failure _ -> false)) (concl th)))) THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
    (RULE_ASSUM_TAC(fun th -> try MP (SPEC `i:K` th) (ASSUME `(i:K) IN k`)
                              with Failure _ -> th) THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_comb(concl th) && is_cond(rand(concl th))))) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THENL
    [FIRST_ASSUM(fun th -> if is_conj(concl th) && is_eq(rand(concl th)) &&
        lhs(rand(concl th)) = `(v:K->A->bool) i`
        then SUBST1_TAC(SYM(CONJUNCT2 th)) else failwith "no") THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `(v:K->A->bool) i`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC `(h:B->K->A) x i` THEN ASM_SIMP_TAC[];
     REWRITE_TAC[IN_INTER; IN_ELIM_THM; ring_unit] THEN REPEAT DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `(h:B->K->A) x i` THEN
        ASM_SIMP_TAC[]]]);;

let ORBTI_CONTINUOUS_MAP_INTO_FINITE_IDELE_TOPOLOGY = prove
 (`!(r:A ring) (top:B topology) f.
        dedekind_domain r /\
        continuous_map (top,finite_adele_topology r) f /\
        continuous_map (top,finite_adele_topology r)
                       (\x. ring_inv (finite_adele_ring r) (f x)) /\
        (!x. x IN topspace top ==> ring_unit (finite_adele_ring r) (f x))
        ==> continuous_map (top,finite_idele_topology r) f`,
  (REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})}`;
      `adic_completion_field_topology (r:A ring)`;
      `\P. fraction_ring(adic_completion_ring (r:A ring) P)`;
      `\P:A->bool. IMAGE (ring_fractionate (adic_completion_ring (r:A ring) P)
                           {a | ring_regular (adic_completion_ring r P) a})
                          (ring_carrier(adic_completion_ring r P))`;
      `top:B topology`;
      `f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `\x:B. ring_inv (finite_adele_ring (r:A ring))
              ((f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool) x)`]
     ORBTI_CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNITS) THEN
    BETA_TAC THEN
    REWRITE_TAC[GSYM finite_adele_topology; GSYM finite_idele_topology] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC) THENL
    [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY)
        THEN
      ASM_REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS;
                   SUBRING_ADIC_COMPLETION_INTEGERS];
     FIRST_ASSUM ACCEPT_TAC;
     FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `P:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_unit (finite_adele_ring r)
         ((f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool) x)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
      REWRITE_TAC[FINITE_ADELE_RING] THEN BETA_TAC THEN
      DISCH_THEN(MP_TAC o C AP_THM `P:A->bool`) THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM]]);;

let ORBTI_CONTINUOUS_MAP_INTO_IDELE_TOPOLOGY = prove
 (`!(k:A ring) (top:B topology)
    (f:B->(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))).
        number_field k /\
        continuous_map (top,adele_topology k) f /\
        continuous_map (top,adele_topology k)
                       (\x. ring_inv (adele_ring k) (f x)) /\
        (!x. x IN topspace top ==> ring_unit (adele_ring k) (f x))
        ==> continuous_map (top,idele_topology k) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN topspace top
          ==> ring_unit (infinite_adele_ring (k:A ring)) (FST(f x)) /\
              ring_unit (finite_adele_ring (ring_of_integers k)) (SND(f x)) /\
              ring_inv (finite_adele_ring (ring_of_integers k)) (SND(f x)) =
              SND(ring_inv (adele_ring k) (f x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[ADELE_RING_UNIT_FST; ADELE_RING_UNIT_SND] THEN
    MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                   `finite_adele_ring (ring_of_integers (k:A ring))`]
                  RING_HOMOMORPHISM_SND) THEN
    REWRITE_TAC[GSYM adele_ring] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRWISE] THEN CONJ_TAC THENL
   [REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST];
    MATCH_MP_TAC ORBTI_CONTINUOUS_MAP_INTO_FINITE_IDELE_TOPOLOGY THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `SND o (\x:B. ring_inv (adele_ring (k:A ring)) (f x))` THEN
      ASM_SIMP_TAC[o_THM] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND]]]);;

(* ========================================================================= *)
(* The quadratic field L = mat2_algebra k c of an elliptic c over a number   *)
(* field k and its conjugation.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* L is a number field, Galois over k along the scalar matrices, with the    *)
(* group {I,s}, s not I; the conjugation s moves c, and c - s(c) is a unit   *)
(* of L.                                                                     *)
(* ------------------------------------------------------------------------- *)

let ORBTI_QUADRATIC_SETUP = prove
 (`!(k:A ring) (c:A^2^2).
        number_field k /\ c IN gl2_elliptic_cell k
        ==> ring_matrix k c /\
            number_field (mat2_algebra k c) /\
            ring_monomorphism (k,mat2_algebra k c) (ring_matrix_scalar k) /\
            galois_extension (k,mat2_algebra k c) (ring_matrix_scalar k) /\
            ?s. group_carrier(galois_group (k,mat2_algebra k c)
                                (ring_matrix_scalar k)) = {I,s} /\
                s o s = I /\ ~(s = I) /\
                ring_unit (mat2_algebra k c)
                          (ring_sub (mat2_algebra k c) c (s c))`,
  let jtm = `ring_matrix_scalar (k:A ring):A->A^2^2`
  and ltm = `mat2_algebra (k:A ring) (c:A^2^2)` in
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ ring_matrix k (c:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA_NUMBER_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA_FREE_BASIS) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; ltm; jtm]
    NUMBER_FIELD_QUADRATIC_IMP_GALOIS_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?s:A^2^2->A^2^2.
        s IN group_carrier(galois_group (k,mat2_algebra k (c:A^2^2))
                             (ring_matrix_scalar k)) /\
        ~(s = I)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [jtm; `k:A ring`; ltm] GALOIS_GROUP_I) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "HAS_SIZE"))
          (concl th))) THEN
    CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`s1:A^2^2->A^2^2`; `s2:A^2^2->A^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [jtm; `k:A ring`; ltm; `s:A^2^2->A^2^2`]
    GALOIS_GROUP_QUADRATIC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_SEPARABLE_EXTENSION]; STRIP_TAC] THEN
  EXISTS_TAC `s:A^2^2->A^2^2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field (mat2_algebra (k:A ring) (c:A^2^2))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 6 o CONJUNCTS) THEN
  SUBGOAL_THEN `(s:A^2^2->A^2^2) c IN ring_carrier(mat2_algebra k c)`
  ASSUME_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_SUB_EQ_0] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  UNDISCH_TAC `~(s:A^2^2->A^2^2 = I)` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [jtm; `s:A^2^2->A^2^2`; `I:A^2^2->A^2^2`; `k:A ring`; ltm]
    GALOIS_GROUP_EQ) THEN
  ASM_REWRITE_TAC[GALOIS_GROUP_I] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC MAT2_ALGEBRA_HOMOMORPHISMS_EQ THEN EXISTS_TAC ltm THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN
  ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; GALOIS_GROUP_FIXES]);;

(* ========================================================================= *)
(* The map psi from the commutant of the image of c in the 2 x 2 matrices    *)
(* over the adeles of k to the adeles of L = mat2_algebra k c.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The data of psi: the image of c is a matrix over the adeles of k, the     *)
(* base change T is a ring monomorphism, the principal adele of c in L is a  *)
(* root of the characteristic polynomial of the image of c (transported by   *)
(* T), and the lower left entry of the image of c is a unit of the adeles.   *)
(* ------------------------------------------------------------------------- *)

let ORBTI_ADELE_SETUP = prove
 (`!(k:A ring) (c:A^2^2).
        number_field k /\ c IN gl2_elliptic_cell k
        ==> ring_matrix (adele_ring k) (ring_matrix_map (adele_map k) c) /\
            ring_monomorphism (adele_ring k,adele_ring(mat2_algebra k c))
              (adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)) /\
            adele_map (mat2_algebra k c) c IN
            ring_carrier(adele_ring(mat2_algebra k c)) /\
            ring_mul (adele_ring(mat2_algebra k c))
              (adele_map (mat2_algebra k c) c)
              (adele_map (mat2_algebra k c) c) =
            ring_sub (adele_ring(mat2_algebra k c))
              (ring_mul (adele_ring(mat2_algebra k c))
                 (adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)
                    (ring_matrix_trace (adele_ring k)
                       (ring_matrix_map (adele_map k) c)))
                 (adele_map (mat2_algebra k c) c))
              (adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)
                 (ring_matrix_det (adele_ring k)
                    (ring_matrix_map (adele_map k) c))) /\
            adele_map k (ring_inv k (c$2$1)) IN ring_carrier(adele_ring k) /\
            ring_mul (adele_ring k)
              ((ring_matrix_map (adele_map k) c)$2$1)
              (adele_map k (ring_inv k (c$2$1))) =
            ring_1 (adele_ring k)`,
  let ltm = `mat2_algebra (k:A ring) (c:A^2^2)` in
  let altm = `adele_ring(mat2_algebra (k:A ring) (c:A^2^2))`
  and amtm = `adele_map(mat2_algebra (k:A ring) (c:A^2^2))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 6 o CONJUNCTS) THEN
  MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  MP_TAC(ISPEC ltm RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; ltm; `ring_matrix_scalar (k:A ring):A->A^2^2`]
    ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `(c:A^2^2)$2$1 IN ring_carrier k /\ ring_unit k (c$2$1) /\
    ring_matrix_trace k c IN ring_carrier k /\
    ring_matrix_det k c IN ring_carrier k /\
    ring_matrix_scalar k (ring_matrix_trace k c) IN
    ring_carrier(mat2_algebra k c) /\
    ring_matrix_scalar k (ring_matrix_det k c) IN
    ring_carrier(mat2_algebra k c)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
    MATCH_MP_TAC(TAUT
     `p /\ (p ==> q) /\ r /\ r' ==> p /\ q /\ r /\ r'`) THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ring_matrix k (c:A^2^2)` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
      DISCH_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD] THEN
      ASM_MESON_TAC[ORBN_ELLIPTIC_OFFDIAGONAL];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MATRIX_TRACE_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MATRIX_DET]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MP_TAC(ISPECL [`k:A ring`; `adele_ring (k:A ring)`;
                   `adele_map (k:A ring)`; `c:A^2^2`]
      RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`k:A ring`; `adele_ring (k:A ring)`;
                   `adele_map (k:A ring)`; `c:A^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [ltm; altm; amtm] RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [ltm; altm; amtm] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA_CAYLEY_HAMILTON) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM amtm) THEN
    ASM_SIMP_TAC[RING_MUL];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV];
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    MP_TAC(ISPECL [`k:A ring`; `adele_ring (k:A ring)`;
                   `adele_map (k:A ring)`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(c:A^2^2)$2$1`; `ring_inv k ((c:A^2^2)$2$1)`]) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RINV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1]]);;

(* ------------------------------------------------------------------------- *)
(* The conjugation of the adeles of L over the adeles of k: the transport sg *)
(* of the conjugation s of L over k is a ring endomorphism of the adeles of  *)
(* L and an involution, it fixes the base changes, an adele fixed by it is a *)
(* base change (ADELE_BASECHANGE_FIXED of FLT/cbd_orb_normclass.ml),         *)
(* and c - sg(c) is a unit (c the principal adele of c).                     *)
(* ------------------------------------------------------------------------- *)

let ORBTI_ADELE_CONJUGATION = prove
 (`!(k:A ring) (c:A^2^2).
        number_field k /\ c IN gl2_elliptic_cell k
        ==> ?sg. ring_homomorphism
                  (adele_ring(mat2_algebra k c),adele_ring(mat2_algebra k c))
                  sg /\
                 (!x. x IN ring_carrier(adele_ring k)
                      ==> sg(adele_transport (k,mat2_algebra k c)
                               (ring_matrix_scalar k) x) =
                          adele_transport (k,mat2_algebra k c)
                               (ring_matrix_scalar k) x) /\
                 (!z. z IN ring_carrier(adele_ring(mat2_algebra k c))
                      ==> sg(sg z) = z) /\
                 (!z. z IN ring_carrier(adele_ring(mat2_algebra k c)) /\
                      sg z = z
                      ==> ?w. w IN ring_carrier(adele_ring k) /\
                              adele_transport (k,mat2_algebra k c)
                                (ring_matrix_scalar k) w = z) /\
                 ring_unit (adele_ring(mat2_algebra k c))
                   (ring_sub (adele_ring(mat2_algebra k c))
                      (adele_map (mat2_algebra k c) c)
                      (sg(adele_map (mat2_algebra k c) c)))`,
  let ltm = `mat2_algebra (k:A ring) (c:A^2^2)`
  and jtm = `ring_matrix_scalar (k:A ring):A->A^2^2`
  and stm = `s:A^2^2->A^2^2`
  and ztm = `z:((A^2^2->complex)->complex)#
               ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN stm STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC
   `adele_transport (mat2_algebra (k:A ring) (c:A^2^2),mat2_algebra k c)
                    (s:A^2^2->A^2^2)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(s:A^2^2->A^2^2) IN
    group_carrier(galois_group (k,mat2_algebra k c) (ring_matrix_scalar k)) /\
    (!f. f IN group_carrier(galois_group (k,mat2_algebra k (c:A^2^2))
                              (ring_matrix_scalar k))
         ==> f = I \/ f = s)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cases")) THENL
   [ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let t = concl th in
    is_eq t && is_comb(lhs t) && is_const(rator(lhs t)) &&
    fst(dest_const(rator(lhs t))) = "group_carrier")) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 6 o CONJUNCTS) THEN
  SUBGOAL_THEN `(s:A^2^2->A^2^2) c IN ring_carrier(mat2_algebra k c)`
  ASSUME_TAC THENL [ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPEC ltm RING_MONOMORPHISM_ADELE_MAP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; ltm; jtm] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "aid") (LABEL_TAC "amul")))
   (MP_TAC o SPEC stm)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; ltm; jtm] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC stm o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC ztm THEN DISCH_TAC THEN
    USE_THEN "amul" (MP_TAC o SPECL [stm; stm; ztm]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC ztm THEN STRIP_TAC THEN
    MATCH_MP_TAC ADELE_BASECHANGE_FIXED THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:A^2^2->A^2^2` THEN DISCH_TAC THEN
    USE_THEN "cases" (MP_TAC o SPEC `f:A^2^2->A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [ltm; `adele_ring(mat2_algebra (k:A ring) (c:A^2^2))`;
      `adele_map(mat2_algebra (k:A ring) (c:A^2^2))`]
     RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:A^2^2`; `(s:A^2^2->A^2^2) c`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A map psi with psi(a 1 + b c') = T a + T b * c on the commutant of the    *)
(* image c' of c (a, b adeles of k; T the base change; c on the right the    *)
(* principal adele of c in L) is a ring isomorphism onto the adeles of L.    *)
(* ------------------------------------------------------------------------- *)

let ORBTI_PSI_ISOMORPHISM = prove
 (`!(k:A ring) (c:A^2^2) psi.
        number_field k /\ c IN gl2_elliptic_cell k /\
        (!a b. a IN ring_carrier(adele_ring k) /\
               b IN ring_carrier(adele_ring k)
               ==> psi(ring_matrix_add (adele_ring k)
                         (ring_matrix_scalar (adele_ring k) a)
                         (ring_matrix_mul (adele_ring k)
                            (ring_matrix_scalar (adele_ring k) b)
                            (ring_matrix_map (adele_map k) c))) =
                   ring_add (adele_ring(mat2_algebra k c))
                     (adele_transport (k,mat2_algebra k c)
                        (ring_matrix_scalar k) a)
                     (ring_mul (adele_ring(mat2_algebra k c))
                        (adele_transport (k,mat2_algebra k c)
                           (ring_matrix_scalar k) b)
                        (adele_map (mat2_algebra k c) c)))
        ==> ring_isomorphism
              (mat2_algebra (adele_ring k) (ring_matrix_map (adele_map k) c),
               adele_ring(mat2_algebra k c)) psi`,
  let akty = `:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  and alty = `:((A^2^2->complex)->complex)#
               ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)` in
  let atm = mk_var("a",akty) and btm = mk_var("b",akty)
  and ztm = mk_var("z",alty) and sgtm = mk_var("sg",mk_fun_ty alty alty)
  and ttm = `adele_transport (k:A ring,mat2_algebra k (c:A^2^2))
                             (ring_matrix_scalar k)`
  and etm = `adele_map (mat2_algebra (k:A ring) (c:A^2^2)) c`
  and rtm = `adele_ring (k:A ring)`
  and ltm = `adele_ring (mat2_algebra (k:A ring) (c:A^2^2))`
  and ctm = `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)` in
  let xtm = mk_var("x",type_of ctm) in
  let spantm =
   `ring_matrix_add (adele_ring (k:A ring))
      (ring_matrix_scalar (adele_ring k) a)
      (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) b)
         (ring_matrix_map (adele_map k) (c:A^2^2)))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_ADELE_SETUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_ADELE_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN sgtm STRIP_ASSUME_TAC) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (mat2_algebra (adele_ring (k:A ring))
                   (ring_matrix_map (adele_map k) (c:A^2^2)),
      adele_ring(mat2_algebra k c)) psi`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_MAT2_ALGEBRA THEN
    MAP_EVERY EXISTS_TAC [ttm; etm] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM_ALT; RING_MONOMORPHISM_ALT] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [rtm; ctm] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [rtm; ctm] MAT2_ALGEBRA_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SUBSET; IN_IMAGE; th]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC xtm THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN atm (X_CHOOSE_THEN btm STRIP_ASSUME_TAC))
     ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)))) THEN
    MP_TAC(ISPECL [rtm; ltm; ttm; sgtm; etm; atm; btm]
      RING_INVOLUTION_SPAN_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "span" (MP_TAC o SPECL [atm; btm]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
      ASM_SIMP_TAC[MAT2_ALGEBRA_SPAN_CLAUSES]];
    X_GEN_TAC ztm THEN DISCH_TAC THEN
    MP_TAC(ISPECL [rtm; ltm; ttm; sgtm; etm; ztm] RING_INVOLUTION_SPAN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN atm (X_CHOOSE_THEN btm STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC spantm THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MAP_EVERY EXISTS_TAC [atm; btm] THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The ring isomorphism psi, with its values on the a 1 + b c' and as a      *)
(* formula in the entries of the matrix (the coordinates of                  *)
(* MAT2_ALGEBRA_COORDINATES: the lower left entry of c' is a unit).          *)
(* ------------------------------------------------------------------------- *)

let ORBTI_ADELE_RING_ISOMORPHISM = prove
 (`!(k:A ring) (c:A^2^2).
        number_field k /\ c IN gl2_elliptic_cell k
        ==> ?psi. ring_isomorphism
                    (mat2_algebra (adele_ring k)
                                  (ring_matrix_map (adele_map k) c),
                     adele_ring(mat2_algebra k c)) psi /\
                  (!a b. a IN ring_carrier(adele_ring k) /\
                         b IN ring_carrier(adele_ring k)
                         ==> psi(ring_matrix_add (adele_ring k)
                                   (ring_matrix_scalar (adele_ring k) a)
                                   (ring_matrix_mul (adele_ring k)
                                      (ring_matrix_scalar (adele_ring k) b)
                                      (ring_matrix_map (adele_map k) c))) =
                             ring_add (adele_ring(mat2_algebra k c))
                               (adele_transport (k,mat2_algebra k c)
                                  (ring_matrix_scalar k) a)
                               (ring_mul (adele_ring(mat2_algebra k c))
                                  (adele_transport (k,mat2_algebra k c)
                                     (ring_matrix_scalar k) b)
                                  (adele_map (mat2_algebra k c) c))) /\
                  (!x. psi x =
                       ring_add (adele_ring(mat2_algebra k c))
                         (adele_transport (k,mat2_algebra k c)
                            (ring_matrix_scalar k)
                            (ring_sub (adele_ring k) (x$1$1)
                               (ring_mul (adele_ring k)
                                  (ring_mul (adele_ring k) (x$2$1)
                                     (adele_map k (ring_inv k (c$2$1))))
                                  ((ring_matrix_map (adele_map k) c)$1$1))))
                         (ring_mul (adele_ring(mat2_algebra k c))
                            (adele_transport (k,mat2_algebra k c)
                               (ring_matrix_scalar k)
                               (ring_mul (adele_ring k) (x$2$1)
                                  (adele_map k (ring_inv k (c$2$1)))))
                            (adele_map (mat2_algebra k c) c)))`,
  let akty = `:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` in
  let atm = mk_var("a",akty) and btm = mk_var("b",akty) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_ADELE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(fun (asl,w) ->
      let c3 = rand(rand(snd(dest_exists w))) in
      let x,eq = dest_forall c3 in
      EXISTS_TAC(mk_abs(x,rand eq))) THEN
  MATCH_MP_TAC(TAUT `(q ==> p) /\ q /\ r ==> p /\ q /\ r`) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC ORBTI_PSI_ISOMORPHISM THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [atm; btm] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`;
      `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`;
      `adele_map (k:A ring) (ring_inv k ((c:A^2^2)$2$1))`; atm; btm]
     MAT2_ALGEBRA_COORDINATES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]]);;

(* ========================================================================= *)
(* The centralizer of the image of c in GL2 of the adeles of k.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* It is the unit group of the ring mat2_algebra (adele_ring k) c' (c' the   *)
(* image of c): the discriminant of c' is a unit of the adeles, so the ring  *)
(* is the commutant of c' (MAT2_ALGEBRA_CENTRALIZER), and its units are its  *)
(* elements in GL2 (MAT2_ALGEBRA_UNIT).                                      *)
(* ------------------------------------------------------------------------- *)

let ORBTI_CENTRALIZER_UNITS = prove
 (`!(k:A ring) (c:A^2^2).
        number_field k /\ c IN gl2_elliptic_cell k
        ==> ring_matrix_map (adele_map k) c IN
            group_carrier(general_linear_group(adele_ring k)) /\
            group_centralizer (general_linear_group(adele_ring k))
                              {ring_matrix_map (adele_map k) c} =
            {x | ring_unit (mat2_algebra (adele_ring k)
                              (ring_matrix_map (adele_map k) c)) x}`,
  let ctm = `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)` in
  let xtm = mk_var("x",type_of ctm) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_ADELE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [IN_GL2_ELLIPTIC_CELL]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [IN_GENERAL_LINEAR_GROUP]) THEN
  SUBGOAL_THEN `ring_homomorphism (k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_MONOMORPHISM_ADELE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k)
     (ring_sub (adele_ring k)
       (ring_pow (adele_ring k)
         (ring_matrix_trace (adele_ring k)
            (ring_matrix_map (adele_map (k:A ring)) (c:A^2^2))) 2)
       (ring_mul (adele_ring k) (ring_of_num (adele_ring k) 4)
         (ring_matrix_det (adele_ring k)
            (ring_matrix_map (adele_map k) c))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `adele_ring (k:A ring)`;
                   `adele_map (k:A ring)`; `c:A^2^2`]
      GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP) THEN
    REWRITE_TAC[gl2_regular_semisimple] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GL2_ELLIPTIC_REGULAR_SEMISIMPLE THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [number_field]) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
    MP_TAC(ISPECL [`k:A ring`; `adele_ring (k:A ring)`;
                   `adele_map (k:A ring)`; `c:A^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC xtm THEN
    ASM_SIMP_TAC[IN_GROUP_CENTRALIZER_SING; MAT2_ALGEBRA_UNIT;
                 MAT2_ALGEBRA_CENTRALIZER] THEN
    REWRITE_TAC[IN_ELIM_THM; GENERAL_LINEAR_GROUP] THEN CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* The centralizer as a topological group: closed in GL2 of the adeles (the  *)
(* twisted centralizer of FLT/twistedtopology.ml for the identity), so       *)
(* a locally compact Hausdorff second countable topological group.           *)
(* ------------------------------------------------------------------------- *)

let ORBTI_CENTRALIZER_TOPOLOGY = prove
 (`!(k:A ring) (c:A^2^2).
        number_field k /\ c IN gl2_elliptic_cell k
        ==> topological_group
              (subgroup_generated (general_linear_group(adele_ring k))
                 (group_centralizer (general_linear_group(adele_ring k))
                                    {ring_matrix_map (adele_map k) c}))
              (subtopology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (group_centralizer (general_linear_group(adele_ring k))
                                    {ring_matrix_map (adele_map k) c})) /\
            locally_compact_space
              (subtopology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (group_centralizer (general_linear_group(adele_ring k))
                                    {ring_matrix_map (adele_map k) c})) /\
            hausdorff_space
              (subtopology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (group_centralizer (general_linear_group(adele_ring k))
                                    {ring_matrix_map (adele_map k) c})) /\
            second_countable
              (subtopology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (group_centralizer (general_linear_group(adele_ring k))
                                    {ring_matrix_map (adele_map k) c})) /\
            topspace
              (subtopology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (group_centralizer (general_linear_group(adele_ring k))
                                    {ring_matrix_map (adele_map k) c})) =
            group_centralizer (general_linear_group(adele_ring k))
                              {ring_matrix_map (adele_map k) c}`,
  let lemma_comm = GROUP_RULE
   `!G (x:A) d.
        x IN group_carrier G /\ d IN group_carrier G
        ==> (group_mul G (group_mul G (group_inv G x) d) x = d <=>
             group_mul G x d = group_mul G d x)`
  and ctm = `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)` in
  let xtm = mk_var("x",type_of ctm) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_CENTRALIZER_UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN
   `closed_in (general_linear_topology (adele_ring k) (adele_topology k))
      (group_centralizer (general_linear_group(adele_ring k))
                         {ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)})`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_centralizer (general_linear_group(adele_ring k))
                        {ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)} =
      {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
           ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k)
                (ring_matrix_inv (adele_ring k) x)
                (ring_matrix_map (adele_map k) c))
             (ring_matrix_map (\a. a) x) =
           ring_matrix_map (adele_map k) c}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; RING_MATRIX_MAP_ID] THEN
      X_GEN_TAC xtm THEN ASM_SIMP_TAC[IN_GROUP_CENTRALIZER_SING] THEN
      MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
      DISCH_TAC THEN
      REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP));
                  GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC lemma_comm THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CLOSED_IN_GENERAL_LINEAR_TWISTED_CENTRALIZER THEN
      ASM_SIMP_TAC[HAUSDORFF_SPACE_ADELE_TOPOLOGY; RING_HOMOMORPHISM_ID;
                   CONTINUOUS_MAP_ID]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_SUBGROUP THEN
    REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN
    MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LOCALLY_COMPACT_SPACE_CLOSED_SUBSET THEN
    ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY];
    MATCH_MP_TAC HAUSDORFF_SPACE_SUBTOPOLOGY THEN
    ASM_SIMP_TAC[HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY];
    MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY];
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET u ==> u INTER s = s`) THEN
    REWRITE_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER]]);;

(* ========================================================================= *)
(* psi on the centralizer: an isomorphism of groups and a homeomorphism onto *)
(* the ideles of L.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The formula of psi with continuous maps p, q into the adeles of k in the  *)
(* place of the two entries is continuous into the adeles of L: the base     *)
(* change is continuous (CONTINUOUS_MAP_ADELE_BASECHANGE) and the adele      *)
(* rings are topological rings.                                              *)
(* ------------------------------------------------------------------------- *)

let ORBTI_CONTINUOUS_MAP_FORMULA = prove
 (`!(k:A ring) (c:A^2^2) (top:C topology) p q.
        number_field k /\ c IN gl2_elliptic_cell k /\
        continuous_map (top,adele_topology k) p /\
        continuous_map (top,adele_topology k) q
        ==> continuous_map (top,adele_topology(mat2_algebra k c))
             (\x. ring_add (adele_ring(mat2_algebra k c))
                   (adele_transport (k,mat2_algebra k c)
                      (ring_matrix_scalar k)
                      (ring_sub (adele_ring k) (p x)
                         (ring_mul (adele_ring k)
                            (ring_mul (adele_ring k) (q x)
                               (adele_map k (ring_inv k (c$2$1))))
                            ((ring_matrix_map (adele_map k) c)$1$1))))
                   (ring_mul (adele_ring(mat2_algebra k c))
                      (adele_transport (k,mat2_algebra k c)
                         (ring_matrix_scalar k)
                         (ring_mul (adele_ring k) (q x)
                            (adele_map k (ring_inv k (c$2$1)))))
                      (adele_map (mat2_algebra k c) c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
     (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_ADELE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_ring (adele_ring k) (adele_topology (k:A ring)) /\
    topological_ring (adele_ring(mat2_algebra k (c:A^2^2)))
                     (adele_topology(mat2_algebra k c)) /\
    continuous_map (adele_topology k,adele_topology(mat2_algebra k c))
      (adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)) /\
    adele_map k (ring_inv k (c$2$1)) IN topspace(adele_topology k) /\
    (ring_matrix_map (adele_map k) c)$1$1 IN topspace(adele_topology k) /\
    adele_map (mat2_algebra k c) c IN
    topspace(adele_topology(mat2_algebra k c))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; TOPSPACE_ADELE_TOPOLOGY;
                 CONTINUOUS_MAP_ADELE_BASECHANGE] THEN
    UNDISCH_TAC
     `ring_matrix (adele_ring k)
        (ring_matrix_map (adele_map (k:A ring)) (c:A^2^2))` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* A ring isomorphism of mat2_algebra (adele_ring k) c' onto the adeles of L *)
(* is an isomorphism of the centralizer (a subgroup of GL2 of the adeles of  *)
(* k) onto the idele group of L: it maps units onto units                    *)
(* (RING_ISOMORPHISM_IMAGE_UNITS).                                           *)
(* ------------------------------------------------------------------------- *)

let ORBTI_PSI_GROUP_ISOMORPHISM = prove
 (`!(k:A ring) (c:A^2^2) psi.
        number_field k /\ c IN gl2_elliptic_cell k /\
        ring_isomorphism
          (mat2_algebra (adele_ring k) (ring_matrix_map (adele_map k) c),
           adele_ring(mat2_algebra k c)) psi
        ==> group_isomorphism
              (subgroup_generated (general_linear_group(adele_ring k))
                 (group_centralizer (general_linear_group(adele_ring k))
                                    {ring_matrix_map (adele_map k) c}),
               unit_group(adele_ring(mat2_algebra k c))) psi`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_ADELE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMAGE_UNITS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           SUBGROUP_GROUP_CENTRALIZER] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_CENTRALIZER_UNITS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP;
                  GENERAL_LINEAR_GROUP; SUBSET_REFL; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o el 5 o CONJUNCTS) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_UNIT_IN_CARRIER];
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* psi is a homeomorphism of the centralizer onto the ideles of L. It is     *)
(* continuous into the ideles because it and x |-> psi(x)^-1 = psi(x^-1) are *)
(* continuous into the adeles of L (the entries of x and of x^-1 are         *)
(* continuous on GL2: CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY), and a continuous *)
(* isomorphism of such groups is open.                                       *)
(* ------------------------------------------------------------------------- *)

let ORBTI_PSI_HOMEOMORPHISM = prove
 (`!(k:A ring) (c:A^2^2) psi.
        number_field k /\ c IN gl2_elliptic_cell k /\
        ring_isomorphism
          (mat2_algebra (adele_ring k) (ring_matrix_map (adele_map k) c),
           adele_ring(mat2_algebra k c)) psi /\
        (!x. psi x =
             ring_add (adele_ring(mat2_algebra k c))
               (adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)
                  (ring_sub (adele_ring k) (x$1$1)
                     (ring_mul (adele_ring k)
                        (ring_mul (adele_ring k) (x$2$1)
                           (adele_map k (ring_inv k (c$2$1))))
                        ((ring_matrix_map (adele_map k) c)$1$1))))
               (ring_mul (adele_ring(mat2_algebra k c))
                  (adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)
                     (ring_mul (adele_ring k) (x$2$1)
                        (adele_map k (ring_inv k (c$2$1)))))
                  (adele_map (mat2_algebra k c) c)))
        ==> homeomorphic_map
              (subtopology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (group_centralizer (general_linear_group(adele_ring k))
                                    {ring_matrix_map (adele_map k) c}),
               idele_topology(mat2_algebra k c)) psi`,
  let ctm = `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`
  and rtm = `adele_ring (k:A ring)`
  and ttm = `adele_topology (k:A ring)`
  and alty = `:((A^2^2->complex)->complex)#
               ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)` in
  let xtm = mk_var("x",type_of ctm) in
  let psitm = mk_var("psi",mk_fun_ty (type_of ctm) alty)
  and invx = mk_icomb(mk_icomb(`ring_matrix_inv:A ring->A^N^N->A^N^N`,rtm),
                      xtm)
  and gle = INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY
  and stm =
   `subgroup_generated (general_linear_group(adele_ring (k:A ring)))
      (group_centralizer (general_linear_group(adele_ring k))
                         {ring_matrix_map (adele_map k) (c:A^2^2)})`
  and utm = `unit_group(adele_ring(mat2_algebra (k:A ring) (c:A^2^2)))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; psitm]
    ORBTI_PSI_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_CENTRALIZER_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_centralizer (general_linear_group(adele_ring (k:A ring)))
                               {ring_matrix_map (adele_map k) (c:A^2^2)}
        ==> ring_unit (mat2_algebra (adele_ring k)
                         (ring_matrix_map (adele_map k) c)) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_CENTRALIZER_UNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_ADELE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. ring_unit (mat2_algebra (adele_ring (k:A ring))
                     (ring_matrix_map (adele_map k) (c:A^2^2))) x
        ==> ring_inv (adele_ring(mat2_algebra k c)) (psi x) =
            psi (ring_matrix_inv (adele_ring k) x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_INV; MAT2_ALGEBRA_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [rtm; ttm; `1`; `1`] gle) THEN
  MP_TAC(ISPECL [rtm; ttm; `2`; `1`] gle) THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(fun def ->
    let x,eq = dest_forall(concl def) in
    let lam = mk_abs(x,rand eq)
    and laminv = mk_abs(x,subst [invx,x] (rand eq))
    and subtac =
      CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      ASM_REWRITE_TAC[] in
    MATCH_MP_TAC TOPOLOGICAL_GROUP_ISOMORPHISM_HOMEOMORPHIC_MAP THEN
    MAP_EVERY EXISTS_TAC [stm; utm] THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; HAUSDORFF_SPACE_IDELE_TOPOLOGY;
                 LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY] THEN
    MATCH_MP_TAC ORBTI_CONTINUOUS_MAP_INTO_IDELE_TOPOLOGY THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC lam THEN
      REWRITE_TAC[def] THEN
      MATCH_MP_TAC ORBTI_CONTINUOUS_MAP_FORMULA THEN ASM_REWRITE_TAC[] THEN
      subtac;
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC laminv THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC xtm THEN DISCH_TAC THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[def];
        MATCH_MP_TAC ORBTI_CONTINUOUS_MAP_FORMULA THEN
        ASM_REWRITE_TAC[] THEN subtac];
      ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]]));;

(* ========================================================================= *)
(* The Haar measure of the centralizer.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The centralizer has a Haar measure: the Haar measure of the ideles of L   *)
(* (EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD) carried back along psi.          *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_CENTRALIZER_HAAR_EXISTS = prove
 (`!(k:A ring) (c:A^2^2).
        number_field k /\ c IN gl2_elliptic_cell k
        ==> ?nu. haar_measure
                  (subgroup_generated (general_linear_group(adele_ring k))
                     (group_centralizer (general_linear_group(adele_ring k))
                                        {ring_matrix_map (adele_map k) c}))
                  (subtopology
                     (general_linear_topology (adele_ring k)
                                              (adele_topology k))
                     (group_centralizer (general_linear_group(adele_ring k))
                                        {ring_matrix_map (adele_map k) c}))
                  nu`,
  let ctm = `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`
  and alty = `:((A^2^2->complex)->complex)#
               ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)` in
  let psitm = mk_var("psi",mk_fun_ty (type_of ctm) alty) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_ADELE_RING_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN psitm (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  MATCH_MP_TAC(INST_TYPE [type_of ctm,`:A`; alty,`:B`]
    HAAR_MEASURE_ISOMORPHISM_EXISTS) THEN
  MAP_EVERY EXISTS_TAC
   [`unit_group(adele_ring(mat2_algebra (k:A ring) (c:A^2^2)))`;
    `idele_topology(mat2_algebra (k:A ring) (c:A^2^2))`; psitm] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ORBTI_PSI_GROUP_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBTI_PSI_HOMEOMORPHISM THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_CENTRALIZER_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             SUBGROUP_GROUP_CENTRALIZER];
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)]);;

(* ========================================================================= *)
(* The norm: the idele norm of psi(t) is the idele norm of the determinant   *)
(* of t.                                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The conjugate of c in L: c + s(c) = tr(c) and c * s(c) = det(c) (s(c) is  *)
(* the other root of the characteristic polynomial of c).                    *)
(* ------------------------------------------------------------------------- *)

let ORBTI_CONJUGATE_ROOT = prove
 (`!(k:A ring) (c:A^2^2) s.
        number_field k /\ c IN gl2_elliptic_cell k /\
        s IN group_carrier(galois_group (k,mat2_algebra k c)
                             (ring_matrix_scalar k)) /\
        ring_unit (mat2_algebra k c) (ring_sub (mat2_algebra k c) c (s c))
        ==> ring_add (mat2_algebra k c) c (s c) =
            ring_matrix_scalar k (ring_matrix_trace k c) /\
            ring_mul (mat2_algebra k c) c (s c) =
            ring_matrix_scalar k (ring_matrix_det k c)`,
  let hs = ASSUME
   `ring_homomorphism (mat2_algebra k c,mat2_algebra k c)
                      (s:A^2^2->A^2^2)` in
  let hmul = MATCH_MP RING_HOMOMORPHISM_MUL hs
  and hsub = MATCH_MP RING_HOMOMORPHISM_SUB hs in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
     (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 6 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `ring_homomorphism (mat2_algebra k c,mat2_algebra k c)
                      (s:A^2^2->A^2^2) /\
    s c IN ring_carrier(mat2_algebra k c) /\
    ring_matrix_scalar k (ring_matrix_trace k (c:A^2^2)) IN
    ring_carrier(mat2_algebra k c) /\
    ring_matrix_scalar k (ring_matrix_det k c) IN
    ring_carrier(mat2_algebra k c) /\
    s(ring_matrix_scalar k (ring_matrix_trace k c)) =
    ring_matrix_scalar k (ring_matrix_trace k c) /\
    s(ring_matrix_scalar k (ring_matrix_det k c)) =
    ring_matrix_scalar k (ring_matrix_det k c)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; GALOIS_GROUP_IN_CARRIER;
                  GALOIS_GROUP_FIXES; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_QUADRATIC_ROOTS_VIETA THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA_CAYLEY_HAMILTON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun ch ->
    REWRITE_TAC[ch] THEN MP_TAC(AP_TERM `s:A^2^2->A^2^2` ch)) THEN
  ASM_SIMP_TAC[hmul; hsub; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The same for the principal adele of c and its conjugate under the         *)
(* transport of s: their sum and product are the base changes of the trace   *)
(* and the determinant of the image of c.                                    *)
(* ------------------------------------------------------------------------- *)

let ORBTI_ADELE_CONJUGATE_ROOT = prove
 (`!(k:A ring) (c:A^2^2) s.
        number_field k /\ c IN gl2_elliptic_cell k /\
        s IN group_carrier(galois_group (k,mat2_algebra k c)
                             (ring_matrix_scalar k)) /\
        ring_unit (mat2_algebra k c) (ring_sub (mat2_algebra k c) c (s c))
        ==> ring_add (adele_ring(mat2_algebra k c))
              (adele_map (mat2_algebra k c) c)
              (adele_transport (mat2_algebra k c,mat2_algebra k c) s
                 (adele_map (mat2_algebra k c) c)) =
            adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)
              (ring_matrix_trace (adele_ring k)
                 (ring_matrix_map (adele_map k) c)) /\
            ring_mul (adele_ring(mat2_algebra k c))
              (adele_map (mat2_algebra k c) c)
              (adele_transport (mat2_algebra k c,mat2_algebra k c) s
                 (adele_map (mat2_algebra k c) c)) =
            adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)
              (ring_matrix_det (adele_ring k)
                 (ring_matrix_map (adele_map k) c))`,
  let ltm = `mat2_algebra (k:A ring) (c:A^2^2)`
  and jtm = `ring_matrix_scalar (k:A ring):A->A^2^2`
  and altm = `adele_ring(mat2_algebra (k:A ring) (c:A^2^2))`
  and amtm = `adele_map(mat2_algebra (k:A ring) (c:A^2^2))`
  and stm = `s:A^2^2->A^2^2` in
  let ktms = [`k:A ring`; `adele_ring (k:A ring)`; `adele_map (k:A ring)`;
              `c:A^2^2`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
     (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 6 o CONJUNCTS) THEN
  SUBGOAL_THEN `(s:A^2^2->A^2^2) c IN ring_carrier(mat2_algebra k c)`
  ASSUME_TAC THENL [ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  MP_TAC(ISPEC ltm RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; ltm; jtm] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC stm o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; ltm; jtm] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL ktms RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL ktms RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; stm] ORBTI_CONJUGATE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [ltm; altm; amtm] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [ltm; altm; amtm] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A^2^2`; `(s:A^2^2->A^2^2) c`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A^2^2`; `(s:A^2^2->A^2^2) c`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For an idele y of L the product of y and its conjugate is the base change *)
(* of the idelic norm of y: IDELE_GALOIS_NORM (FLT/first_inequality.ml)      *)
(* for the group {I,s}. (FLT/quadideles.ml has this as                       *)
(* IDELIC_NORM_QUADRATIC.)                                                   *)
(* ------------------------------------------------------------------------- *)

let ORBTI_IDELE_NORM_PRODUCT = prove
 (`!(k:A ring) (c:A^2^2) s y.
        number_field k /\ c IN gl2_elliptic_cell k /\
        group_carrier(galois_group (k,mat2_algebra k c)
                        (ring_matrix_scalar k)) = {I,s} /\
        ~(s = I) /\
        ring_unit (adele_ring(mat2_algebra k c)) y
        ==> ring_mul (adele_ring(mat2_algebra k c)) y
              (adele_transport (mat2_algebra k c,mat2_algebra k c) s y) =
            adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)
              (idelic_norm (k,mat2_algebra k c) (ring_matrix_scalar k) y)`,
  let alty = `:((A^2^2->complex)->complex)#
               ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)`
  and ltm = `mat2_algebra (k:A ring) (c:A^2^2)`
  and jtm = `ring_matrix_scalar (k:A ring):A->A^2^2`
  and stm = `s:A^2^2->A^2^2`
  and utm = `unit_group(adele_ring(mat2_algebra (k:A ring) (c:A^2^2)))` in
  let ytm = mk_var("y",alty) in
  let ftm = mk_abs(`h:A^2^2->A^2^2`,
    mk_comb(mk_comb(
     `adele_transport (mat2_algebra (k:A ring) (c:A^2^2),mat2_algebra k c)`,
     `h:A^2^2->A^2^2`),ytm)) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
     (ASSUME_TAC o CONJUNCT1)))) THEN
  SUBGOAL_THEN
   `adele_transport (mat2_algebra (k:A ring) (c:A^2^2),mat2_algebra k c) I
      (y:((A^2^2->complex)->complex)#
         ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)) =
    y /\
    ring_unit (adele_ring(mat2_algebra k c))
      (adele_transport (mat2_algebra k c,mat2_algebra k c) s y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; ltm; jtm] ADELE_GALOIS_ACTION) THEN
    ASM_REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP; IN_INSERT;
                    NOT_IN_EMPTY] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1 o CONJUNCT2)
                               (MP_TAC o SPEC stm)) THEN
    REWRITE_TAC[] THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                  RING_UNIT_HOMOMORPHIC_IMAGE; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; ltm; jtm; ytm] IDELE_GALOIS_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[group_module_norm; FST] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [utm; `I:A^2^2->A^2^2`; `{s:A^2^2->A^2^2}`; ftm]
    ABELIAN_GROUP_SUM_CLAUSES) THEN
  REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{s:A^2^2->A^2^2}` THEN
    REWRITE_TAC[FINITE_SING] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[GROUP_SUM_SING; UNIT_GROUP; IN_ELIM_THM; IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* (T a + T b c) times its conjugate is the base change of the determinant   *)
(* of a 1 + b c' (MAT2_ALGEBRA_DET: det = a^2 + a b tr(c') + b^2 det(c')).   *)
(* ------------------------------------------------------------------------- *)

let ORBTI_SPAN_NORM_PRODUCT = prove
 (`!(k:A ring) (c:A^2^2) s a b.
        number_field k /\ c IN gl2_elliptic_cell k /\
        s IN group_carrier(galois_group (k,mat2_algebra k c)
                             (ring_matrix_scalar k)) /\
        ring_unit (mat2_algebra k c) (ring_sub (mat2_algebra k c) c (s c)) /\
        a IN ring_carrier(adele_ring k) /\ b IN ring_carrier(adele_ring k)
        ==> ring_mul (adele_ring(mat2_algebra k c))
              (ring_add (adele_ring(mat2_algebra k c))
                 (adele_transport (k,mat2_algebra k c)
                    (ring_matrix_scalar k) a)
                 (ring_mul (adele_ring(mat2_algebra k c))
                    (adele_transport (k,mat2_algebra k c)
                       (ring_matrix_scalar k) b)
                    (adele_map (mat2_algebra k c) c)))
              (adele_transport (mat2_algebra k c,mat2_algebra k c) s
                 (ring_add (adele_ring(mat2_algebra k c))
                    (adele_transport (k,mat2_algebra k c)
                       (ring_matrix_scalar k) a)
                    (ring_mul (adele_ring(mat2_algebra k c))
                       (adele_transport (k,mat2_algebra k c)
                          (ring_matrix_scalar k) b)
                       (adele_map (mat2_algebra k c) c)))) =
            adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)
              (ring_matrix_det (adele_ring k)
                 (ring_matrix_add (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) a)
                    (ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) b)
                       (ring_matrix_map (adele_map k) c))))`,
  let lemma = RING_RULE
   `!(r:B ring) x y e e' t d.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        e IN ring_carrier r /\ e' IN ring_carrier r /\
        t IN ring_carrier r /\ d IN ring_carrier r /\
        ring_add r e e' = t /\ ring_mul r e e' = d
        ==> ring_mul r (ring_add r x (ring_mul r y e))
                       (ring_add r x (ring_mul r y e')) =
            ring_add r (ring_mul r x x)
              (ring_add r (ring_mul r (ring_mul r x y) t)
                          (ring_mul r (ring_mul r y y) d))`
  and akty = `:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  and ltm = `mat2_algebra (k:A ring) (c:A^2^2)`
  and jtm = `ring_matrix_scalar (k:A ring):A->A^2^2`
  and stm = `s:A^2^2->A^2^2`
  and hs = ASSUME
   `ring_homomorphism
     (adele_ring(mat2_algebra k c),adele_ring(mat2_algebra k c))
     (adele_transport (mat2_algebra (k:A ring) (c:A^2^2),mat2_algebra k c)
                      s)`
  and ht = ASSUME
   `ring_homomorphism
     (adele_ring (k:A ring),adele_ring(mat2_algebra k (c:A^2^2)))
     (adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k))` in
  let atm = mk_var("a",akty) and btm = mk_var("b",akty) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_ADELE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
     (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; ltm; jtm] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC stm o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN (concl hs) ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; ltm; jtm] ADELE_BASECHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC stm o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; stm]
    ORBTI_ADELE_CONJUGATE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`; atm; btm]
   MAT2_ALGEBRA_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k) a IN
    ring_carrier(adele_ring(mat2_algebra (k:A ring) (c:A^2^2))) /\
    adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k) b IN
    ring_carrier(adele_ring(mat2_algebra k c)) /\
    adele_transport (mat2_algebra k c,mat2_algebra k c) s
      (adele_map (mat2_algebra k c) c) IN
    ring_carrier(adele_ring(mat2_algebra k c)) /\
    adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)
      (ring_matrix_trace (adele_ring k) (ring_matrix_map (adele_map k) c)) IN
    ring_carrier(adele_ring(mat2_algebra k c)) /\
    adele_transport (k,mat2_algebra k c) (ring_matrix_scalar k)
      (ring_matrix_det (adele_ring k) (ring_matrix_map (adele_map k) c)) IN
    ring_carrier(adele_ring(mat2_algebra k c))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace (adele_ring k)
      (ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)) IN
    ring_carrier(adele_ring k) /\
    ring_matrix_det (adele_ring k) (ring_matrix_map (adele_map k) c) IN
    ring_carrier(adele_ring k) /\
    ring_mul (adele_ring k) a a IN ring_carrier(adele_ring k) /\
    ring_mul (adele_ring k) a b IN ring_carrier(adele_ring k) /\
    ring_mul (adele_ring k) b b IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD hs;
               MATCH_MP RING_HOMOMORPHISM_MUL hs;
               MATCH_MP RING_HOMOMORPHISM_ADD ht;
               MATCH_MP RING_HOMOMORPHISM_MUL ht;
               RING_ADD; RING_MUL; RING_MATRIX_TRACE_IN_CARRIER;
               RING_MATRIX_DET] THEN
  MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The norm clause: for a unit t of the commutant, the idelic norm of psi(t) *)
(* from L to k is det(t) (the base change is injective), so the idele norm   *)
(* of psi(t) is the idele norm of det(t) (IDELE_NORM_IDELIC_NORM).           *)
(* ------------------------------------------------------------------------- *)

let ORBTI_PSI_NORM = prove
 (`!(k:A ring) (c:A^2^2) psi t.
        number_field k /\ c IN gl2_elliptic_cell k /\
        ring_isomorphism
          (mat2_algebra (adele_ring k) (ring_matrix_map (adele_map k) c),
           adele_ring(mat2_algebra k c)) psi /\
        (!a b. a IN ring_carrier(adele_ring k) /\
               b IN ring_carrier(adele_ring k)
               ==> psi(ring_matrix_add (adele_ring k)
                         (ring_matrix_scalar (adele_ring k) a)
                         (ring_matrix_mul (adele_ring k)
                            (ring_matrix_scalar (adele_ring k) b)
                            (ring_matrix_map (adele_map k) c))) =
                   ring_add (adele_ring(mat2_algebra k c))
                     (adele_transport (k,mat2_algebra k c)
                        (ring_matrix_scalar k) a)
                     (ring_mul (adele_ring(mat2_algebra k c))
                        (adele_transport (k,mat2_algebra k c)
                           (ring_matrix_scalar k) b)
                        (adele_map (mat2_algebra k c) c))) /\
        ring_unit (mat2_algebra (adele_ring k)
                     (ring_matrix_map (adele_map k) c)) t
        ==> idele_norm (mat2_algebra k c) (psi t) =
            idele_norm k (ring_matrix_det (adele_ring k) t)`,
  let akty = `:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  and alty = `:((A^2^2->complex)->complex)#
               ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)`
  and ltm = `mat2_algebra (k:A ring) (c:A^2^2)`
  and jtm = `ring_matrix_scalar (k:A ring):A->A^2^2`
  and stm = `s:A^2^2->A^2^2`
  and rtm = `adele_ring (k:A ring)`
  and ctm = `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`
  and spantm =
   `ring_matrix_add (adele_ring (k:A ring))
      (ring_matrix_scalar (adele_ring k) a)
      (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) b)
         (ring_matrix_map (adele_map k) (c:A^2^2)))` in
  let atm = mk_var("a",akty) and btm = mk_var("b",akty)
  and ttm = mk_var("t",type_of ctm)
  and psitm = mk_var("psi",mk_fun_ty (type_of ctm) alty) in
  let ptm = mk_comb(psitm,spantm) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "span") ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (X_CHOOSE_THEN stm STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `(s:A^2^2->A^2^2) IN
    group_carrier(galois_group (k,mat2_algebra k c) (ring_matrix_scalar k))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_ADELE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [rtm; ctm] MAT2_ALGEBRA_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC ttm) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN atm (X_CHOOSE_THEN btm STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  SUBGOAL_THEN
   (mk_icomb(mk_icomb(`ring_unit:A ring->A->bool`,
      `adele_ring(mat2_algebra (k:A ring) (c:A^2^2))`),ptm))
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(
     `idelic_norm (k:A ring,mat2_algebra k (c:A^2^2)) (ring_matrix_scalar k)`,
     ptm),
     mk_icomb(mk_icomb(`ring_matrix_det:A ring->A^N^N->A`,rtm),spantm)))
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; ltm; jtm]
        GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET;
                      FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
      REWRITE_TAC[RING_MATRIX_DET];
      MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; stm; ptm]
        ORBTI_IDELE_NORM_PRODUCT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; stm; atm; btm]
        ORBTI_SPAN_NORM_PRODUCT) THEN
      ASM_REWRITE_TAC[IN_INSERT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "span" (MP_TAC o SPECL [atm; btm]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; ltm; jtm; ptm] IDELE_NORM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ========================================================================= *)
(* Rational points, scalars, and the isomorphism statement.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* psi takes the image of x in L (an entrywise principal adele matrix) to    *)
(* the principal adele of x: for x = a 1 + b c both are a + b c with the     *)
(* principal adeles of a, b, c.                                              *)
(* ------------------------------------------------------------------------- *)

let ORBTI_PSI_RATIONAL = prove
 (`!(k:A ring) (c:A^2^2) psi x.
        number_field k /\ c IN gl2_elliptic_cell k /\
        (!a b. a IN ring_carrier(adele_ring k) /\
               b IN ring_carrier(adele_ring k)
               ==> psi(ring_matrix_add (adele_ring k)
                         (ring_matrix_scalar (adele_ring k) a)
                         (ring_matrix_mul (adele_ring k)
                            (ring_matrix_scalar (adele_ring k) b)
                            (ring_matrix_map (adele_map k) c))) =
                   ring_add (adele_ring(mat2_algebra k c))
                     (adele_transport (k,mat2_algebra k c)
                        (ring_matrix_scalar k) a)
                     (ring_mul (adele_ring(mat2_algebra k c))
                        (adele_transport (k,mat2_algebra k c)
                           (ring_matrix_scalar k) b)
                        (adele_map (mat2_algebra k c) c))) /\
        x IN ring_carrier(mat2_algebra k c)
        ==> psi(ring_matrix_map (adele_map k) x) =
            adele_map (mat2_algebra k c) x`,
  let ltm = `mat2_algebra (k:A ring) (c:A^2^2)`
  and jtm = `ring_matrix_scalar (k:A ring):A->A^2^2`
  and altm = `adele_ring(mat2_algebra (k:A ring) (c:A^2^2))`
  and amtm = `adele_map(mat2_algebra (k:A ring) (c:A^2^2))`
  and ktms = [`k:A ring`; `adele_ring (k:A ring)`; `adele_map (k:A ring)`]
  and hf = ASSUME
   `ring_homomorphism (k,adele_ring k) (adele_map (k:A ring))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span") MP_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
     (K ALL_TAC)))) THEN
  MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  MP_TAC(ISPEC ltm RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; ltm; jtm] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 6 o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP MAT2_ALGEBRA_IN_CARRIER th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A` (X_CHOOSE_THEN `b0:A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MP_TAC(ISPECL (ktms @
    [`ring_matrix_scalar k (a0:A):A^2^2`;
     `ring_matrix_mul k (ring_matrix_scalar k (b0:A):A^2^2) (c:A^2^2)`])
    RING_MATRIX_MAP_ADD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL (ktms @ [`ring_matrix_scalar k (b0:A):A^2^2`; `c:A^2^2`])
    RING_MATRIX_MAP_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR hf] THEN
  USE_THEN "span" (MP_TAC o SPECL
   [`adele_map k (a0:A)`; `adele_map k (b0:A)`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_scalar k (a0:A) IN ring_carrier(mat2_algebra k (c:A^2^2)) /\
    ring_matrix_scalar k (b0:A) IN ring_carrier(mat2_algebra k c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] MAT2_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM(el 4 (CONJUNCTS th)); GSYM(el 5 (CONJUNCTS th))]) THEN
  MP_TAC(ISPECL [ltm; altm; amtm] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [ltm; altm; amtm] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The centralizer of c in GL2(k) is the unit group of L.                    *)
(* ------------------------------------------------------------------------- *)

let ORBTI_RATIONAL_CENTRALIZER = prove
 (`!(k:A ring) (c:A^2^2).
        number_field k /\ c IN gl2_elliptic_cell k
        ==> group_centralizer (general_linear_group k) {c} =
            {x | ring_unit (mat2_algebra k c) x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [IN_GL2_ELLIPTIC_CELL]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [IN_GENERAL_LINEAR_GROUP]) THEN
  SUBGOAL_THEN
   `ring_unit k
     (ring_sub k (ring_pow k (ring_matrix_trace k (c:A^2^2)) 2)
                 (ring_mul k (ring_of_num k 4) (ring_matrix_det k c)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GL2_ELLIPTIC_REGULAR_SEMISIMPLE THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [number_field]) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A^2^2` THEN
  ASM_SIMP_TAC[IN_GROUP_CENTRALIZER_SING; MAT2_ALGEBRA_UNIT;
               MAT2_ALGEBRA_CENTRALIZER] THEN
  REWRITE_TAC[IN_ELIM_THM; GENERAL_LINEAR_GROUP] THEN CONV_TAC TAUT);;

(* ========================================================================= *)
(* The band: fundamental domains of the rational centralizer and the measure *)
(* of the bands of the idele norm of the determinant.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The rational centralizer (the image of the centralizer of c in GL2(k)) is *)
(* a subgroup of the adelic centralizer; the images of the units of L are    *)
(* units of the commutant.                                                   *)
(* ------------------------------------------------------------------------- *)

let ORBTI_RATIONAL_SUBGROUP = prove
 (`!(k:A ring) (c:A^2^2).
        number_field k /\ c IN gl2_elliptic_cell k
        ==> IMAGE (ring_matrix_map (adele_map k))
                  (group_centralizer (general_linear_group k) {c})
            subgroup_of
            subgroup_generated (general_linear_group(adele_ring k))
              (group_centralizer (general_linear_group(adele_ring k))
                                 {ring_matrix_map (adele_map k) c}) /\
            (!x. ring_unit (mat2_algebra k c) x
                 ==> ring_unit (mat2_algebra (adele_ring k)
                                  (ring_matrix_map (adele_map k) c))
                               (ring_matrix_map (adele_map k) x))`,
  let ztm =
   `group_centralizer (general_linear_group(adele_ring (k:A ring)))
                      {ring_matrix_map (adele_map k) (c:A^2^2)}` in
  let giktm = rand(rator ztm) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_CENTRALIZER_UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [IN_GL2_ELLIPTIC_CELL]) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group (k:A ring):(A^2^2)group,
      general_linear_group(adele_ring k))
     (ring_matrix_map (adele_map k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_MONOMORPHISM_ADELE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_map (adele_map k))
          (group_centralizer (general_linear_group k) {c:A^2^2}) SUBSET
    group_centralizer (general_linear_group(adele_ring (k:A ring)))
                      {ring_matrix_map (adele_map k) c}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A^2^2` THEN
    MP_TAC(ISPECL
     [`general_linear_group (k:A ring):(A^2^2)group`; `c:A^2^2`;
      `x:A^2^2`] IN_GROUP_CENTRALIZER_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [giktm; `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`;
      `ring_matrix_map (adele_map (k:A ring)) (x:A^2^2)`]
     IN_GROUP_CENTRALIZER_SING) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [GROUP_HOMOMORPHISM]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(GEN_ALL SUBGROUP_OF_HOMOMORPHIC_IMAGE) THEN
    EXISTS_TAC `general_linear_group (k:A ring):(A^2^2)group` THEN
    ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "SUBSET")) (concl th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_RATIONAL_CENTRALIZER) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_CENTRALIZER_UNITS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Under psi the rational centralizer corresponds to the principal ideles of *)
(* L: for t in the adelic centralizer, psi(t) is principal exactly when t is *)
(* the image of an element of the centralizer of c in GL2(k).                *)
(* ------------------------------------------------------------------------- *)

let ORBTI_PRINCIPAL_CORRESPONDENCE = prove
 (`!(k:A ring) (c:A^2^2) psi t.
        number_field k /\ c IN gl2_elliptic_cell k /\
        ring_isomorphism
          (mat2_algebra (adele_ring k) (ring_matrix_map (adele_map k) c),
           adele_ring(mat2_algebra k c)) psi /\
        (!a b. a IN ring_carrier(adele_ring k) /\
               b IN ring_carrier(adele_ring k)
               ==> psi(ring_matrix_add (adele_ring k)
                         (ring_matrix_scalar (adele_ring k) a)
                         (ring_matrix_mul (adele_ring k)
                            (ring_matrix_scalar (adele_ring k) b)
                            (ring_matrix_map (adele_map k) c))) =
                   ring_add (adele_ring(mat2_algebra k c))
                     (adele_transport (k,mat2_algebra k c)
                        (ring_matrix_scalar k) a)
                     (ring_mul (adele_ring(mat2_algebra k c))
                        (adele_transport (k,mat2_algebra k c)
                           (ring_matrix_scalar k) b)
                        (adele_map (mat2_algebra k c) c))) /\
        ring_unit (mat2_algebra (adele_ring k)
                     (ring_matrix_map (adele_map k) c)) t
        ==> (psi t IN principal_ideles (mat2_algebra k c) <=>
             t IN IMAGE (ring_matrix_map (adele_map k))
                        (group_centralizer (general_linear_group k) {c}))`,
  let ctm = `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`
  and alty = `:((A^2^2->complex)->complex)#
               ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)` in
  let psitm = mk_var("psi",mk_fun_ty (type_of ctm) alty) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "span") ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; psitm] ORBTI_PSI_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_RATIONAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
  DISCH_THEN(LABEL_TAC "inj" o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_RATIONAL_CENTRALIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:A^2^2` THEN ASM_REWRITE_TAC[] THENL
   [USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The adelic centralizer is commutative (it is the unit group of a          *)
(* commutative ring).                                                        *)
(* ------------------------------------------------------------------------- *)

let ORBTI_CENTRALIZER_ABELIAN = prove
 (`!(k:A ring) (c:A^2^2) x y.
        number_field k /\ c IN gl2_elliptic_cell k /\
        x IN group_centralizer (general_linear_group(adele_ring k))
                               {ring_matrix_map (adele_map k) c} /\
        y IN group_centralizer (general_linear_group(adele_ring k))
                               {ring_matrix_map (adele_map k) c}
        ==> ring_matrix_mul (adele_ring k) x y =
            ring_matrix_mul (adele_ring k) y x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_CENTRALIZER_UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_ADELE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`] MAT2_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o el 5 o CONJUNCTS) THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Transport to the ideles of L: the image measure of a Haar measure nu of   *)
(* the centralizer under psi is a Haar measure of the ideles of L, and psi   *)
(* takes a fundamental domain of the rational centralizer (left products)    *)
(* to a fundamental domain of the principal ideles                           *)
(* (FUNDAMENTAL_DOMAIN_IMAGE_GROUP_ISOMORPHISM; both groups are commutative, *)
(* so the left and the right actions agree).                                 *)
(* ------------------------------------------------------------------------- *)

let ORBTI_FUNDAMENTAL_DOMAIN_IMAGE = prove
 (`!(k:A ring) (c:A^2^2) psi nu dt.
        number_field k /\ c IN gl2_elliptic_cell k /\
        ring_isomorphism
          (mat2_algebra (adele_ring k) (ring_matrix_map (adele_map k) c),
           adele_ring(mat2_algebra k c)) psi /\
        (!a b. a IN ring_carrier(adele_ring k) /\
               b IN ring_carrier(adele_ring k)
               ==> psi(ring_matrix_add (adele_ring k)
                         (ring_matrix_scalar (adele_ring k) a)
                         (ring_matrix_mul (adele_ring k)
                            (ring_matrix_scalar (adele_ring k) b)
                            (ring_matrix_map (adele_map k) c))) =
                   ring_add (adele_ring(mat2_algebra k c))
                     (adele_transport (k,mat2_algebra k c)
                        (ring_matrix_scalar k) a)
                     (ring_mul (adele_ring(mat2_algebra k c))
                        (adele_transport (k,mat2_algebra k c)
                           (ring_matrix_scalar k) b)
                        (adele_map (mat2_algebra k c) c))) /\
        homeomorphic_map
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (group_centralizer (general_linear_group(adele_ring k))
                                {ring_matrix_map (adele_map k) c}),
           idele_topology(mat2_algebra k c)) psi /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (group_centralizer (general_linear_group(adele_ring k))
                                {ring_matrix_map (adele_map k) c}))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (group_centralizer (general_linear_group(adele_ring k))
                                {ring_matrix_map (adele_map k) c})) nu /\
        fundamental_domain
          (IMAGE (ring_matrix_map (adele_map k))
                 (group_centralizer (general_linear_group k) {c}))
          (\a x. ring_matrix_mul (adele_ring k) a x) nu dt
        ==> haar_measure (unit_group(adele_ring(mat2_algebra k c)))
              (idele_topology(mat2_algebra k c))
              (pushforward_measure psi
                 (group_carrier(unit_group(adele_ring(mat2_algebra k c))))
                 nu) /\
            measure_carrier nu =
            group_centralizer (general_linear_group(adele_ring k))
                              {ring_matrix_map (adele_map k) c} /\
            dt SUBSET
            group_centralizer (general_linear_group(adele_ring k))
                              {ring_matrix_map (adele_map k) c} /\
            fundamental_domain (principal_ideles (mat2_algebra k c))
              (ring_mul (adele_ring(mat2_algebra k c)))
              (pushforward_measure psi
                 (group_carrier(unit_group(adele_ring(mat2_algebra k c))))
                 nu)
              (IMAGE psi dt)`,
  let ctm = `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`
  and ltm = `mat2_algebra (k:A ring) (c:A^2^2)`
  and alty = `:((A^2^2->complex)->complex)#
               ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)`
  and head_is s th =
    try fst(dest_const(fst(strip_comb(concl th)))) = s
    with Failure _ -> false in
  let xtm = mk_var("x",type_of ctm)
  and psitm = mk_var("psi",mk_fun_ty (type_of ctm) alty) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "span")
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; psitm]
    ORBTI_PSI_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_RATIONAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_QUADRATIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated (general_linear_group(adele_ring (k:A ring)))
       (group_centralizer (general_linear_group(adele_ring k))
                          {ring_matrix_map (adele_map k) (c:A^2^2)})) =
    group_centralizer (general_linear_group(adele_ring k))
                      {ring_matrix_map (adele_map k) c}`
  ASSUME_TAC THENL
   [SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             SUBGROUP_GROUP_CENTRALIZER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier nu =
    group_centralizer (general_linear_group(adele_ring (k:A ring)))
                      {ring_matrix_map (adele_map k) (c:A^2^2)}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `dt SUBSET
    group_centralizer (general_linear_group(adele_ring (k:A ring)))
                      {ring_matrix_map (adele_map k) (c:A^2^2)}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain; MEASURE_SETS_SUBSET_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_centralizer (general_linear_group(adele_ring (k:A ring)))
                               {ring_matrix_map (adele_map k) (c:A^2^2)}
        ==> ring_unit (mat2_algebra (adele_ring k)
                         (ring_matrix_map (adele_map k) c)) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_CENTRALIZER_UNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    FIRST_ASSUM(fun th ->
      if head_is "haar_measure" th then
        MAP_EVERY EXISTS_TAC
         [rand(rator(rator(concl th))); rand(rator(concl th))]
      else failwith "haar") THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_ASSUM(fun th ->
    if head_is "haar_measure" th && is_comb(rand(concl th)) then
      ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [left_invariant_measure]
        (el 4 (CONJUNCTS(GEN_REWRITE_RULE I [haar_measure] th)))))
    else failwith "mhaar") THEN
  SUBGOAL_THEN
   `!z. z IN principal_ideles (mat2_algebra (k:A ring) (c:A^2^2))
        ==> ring_unit (adele_ring(mat2_algebra k c)) z`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC ltm PRINCIPAL_IDELES_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_ACTION_EQ THEN
  EXISTS_TAC
   `\z y. group_mul (unit_group(adele_ring(mat2_algebra (k:A ring)
                                                         (c:A^2^2)))) y z` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_IMAGE_GROUP_ISOMORPHISM THEN
  FIRST_ASSUM(fun th ->
    if head_is "subgroup_of" th then
      MAP_EVERY EXISTS_TAC
       [rand(concl th); rand(rator(concl th))]
    else failwith "subgroup") THEN
  ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP] THEN CONJ_TAC THENL
   [X_GEN_TAC xtm THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBTI_PRINCIPAL_CORRESPONDENCE THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC FUNDAMENTAL_DOMAIN_ACTION_EQ THEN
    FIRST_ASSUM(fun th ->
      if head_is "fundamental_domain" th then
        EXISTS_TAC(rand(rator(rator(concl th))))
      else failwith "fd") THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBTI_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `c:A^2^2` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The band of a fundamental domain: by the transport and                    *)
(* IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE for L, the preimage under   *)
(* psi of the band of the image domain being the band of the domain (the     *)
(* norm clause).                                                             *)
(* ------------------------------------------------------------------------- *)

let ORBTI_BAND_TRANSPORT = prove
 (`!(k:A ring) (c:A^2^2) psi nu dt a b.
        number_field k /\ c IN gl2_elliptic_cell k /\
        ring_isomorphism
          (mat2_algebra (adele_ring k) (ring_matrix_map (adele_map k) c),
           adele_ring(mat2_algebra k c)) psi /\
        (!a b. a IN ring_carrier(adele_ring k) /\
               b IN ring_carrier(adele_ring k)
               ==> psi(ring_matrix_add (adele_ring k)
                         (ring_matrix_scalar (adele_ring k) a)
                         (ring_matrix_mul (adele_ring k)
                            (ring_matrix_scalar (adele_ring k) b)
                            (ring_matrix_map (adele_map k) c))) =
                   ring_add (adele_ring(mat2_algebra k c))
                     (adele_transport (k,mat2_algebra k c)
                        (ring_matrix_scalar k) a)
                     (ring_mul (adele_ring(mat2_algebra k c))
                        (adele_transport (k,mat2_algebra k c)
                           (ring_matrix_scalar k) b)
                        (adele_map (mat2_algebra k c) c))) /\
        homeomorphic_map
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (group_centralizer (general_linear_group(adele_ring k))
                                {ring_matrix_map (adele_map k) c}),
           idele_topology(mat2_algebra k c)) psi /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (group_centralizer (general_linear_group(adele_ring k))
                                {ring_matrix_map (adele_map k) c}))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (group_centralizer (general_linear_group(adele_ring k))
                                {ring_matrix_map (adele_map k) c})) nu /\
        fundamental_domain
          (IMAGE (ring_matrix_map (adele_map k))
                 (group_centralizer (general_linear_group k) {c}))
          (\a x. ring_matrix_mul (adele_ring k) a x) nu dt /\
        &0 < a /\ a < b
        ==> dt INTER
            {t | a <= idele_norm k (ring_matrix_det (adele_ring k) t) /\
                 idele_norm k (ring_matrix_det (adele_ring k) t) <= b}
            IN measure_finite nu /\
            &0 < measure_value nu
                  (dt INTER
                   {t | a <= idele_norm k (ring_matrix_det (adele_ring k) t) /\
                        idele_norm k (ring_matrix_det (adele_ring k) t) <=
                        b})`,
  let ctm = `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`
  and alty = `:((A^2^2->complex)->complex)#
               ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)`
  and utm = `group_carrier(unit_group(adele_ring(mat2_algebra (k:A ring)
                                                               (c:A^2^2))))` in
  let xty = type_of ctm in
  let xtm = mk_var("x",xty)
  and psitm = mk_var("psi",mk_fun_ty xty alty)
  and nutm = mk_var("nu",mk_type("measure_space",[xty])) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hyp7 = end_itlist CONJ (map (fun i -> el i ths) [0;1;2;3;4;5;6]) in
    let fdis = CONJUNCTS(MATCH_MP ORBTI_FUNDAMENTAL_DOMAIN_IMAGE hyp7)
    and nfl = CONJUNCT1(CONJUNCT2(MATCH_MP ORBTI_QUADRATIC_SETUP
                (CONJ (el 0 ths) (el 1 ths)))) in
    MP_TAC(MATCH_MP IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE
            (end_itlist CONJ
              [nfl; el 0 fdis; el 3 fdis; el 7 ths; el 8 ths])) THEN
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 1 fdis; el 2 fdis] THEN
    LABEL_TAC "span" (el 3 ths)) THEN
  SUBGOAL_THEN
   `!x. x IN group_centralizer (general_linear_group(adele_ring (k:A ring)))
                               {ring_matrix_map (adele_map k) (c:A^2^2)}
        ==> ring_unit (mat2_algebra (adele_ring k)
                         (ring_matrix_map (adele_map k) c)) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_CENTRALIZER_UNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_centralizer (general_linear_group(adele_ring (k:A ring)))
                                {ring_matrix_map (adele_map k) (c:A^2^2)}
         ==> ring_unit (adele_ring(mat2_algebra k c)) (psi x)) /\
    (!x. x IN group_centralizer (general_linear_group(adele_ring k))
                                {ring_matrix_map (adele_map k) c}
         ==> idele_norm (mat2_algebra k c) (psi x) =
             idele_norm k (ring_matrix_det (adele_ring k) x)) /\
    (!x y. x IN group_centralizer (general_linear_group(adele_ring k))
                                  {ring_matrix_map (adele_map k) c} /\
           y IN group_centralizer (general_linear_group(adele_ring k))
                                  {ring_matrix_map (adele_map k) c} /\
           psi x = psi y
           ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      X_GEN_TAC xtm THEN DISCH_TAC THEN MATCH_MP_TAC ORBTI_PSI_NORM THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
      ASM_MESON_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [psitm; utm; nutm] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[el 2 (CONJUNCTS th); el 3 (CONJUNCTS th); IN_ELIM_THM]) THEN
  W(fun (asl,w) ->
    SUBGOAL_THEN (lhand(lhand(lhand w))) (fun th -> REWRITE_TAC[th])) THENL
   [REWRITE_TAC[UNIT_GROUP; SUBSET; IN_INTER; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    SUBGOAL_THEN
     (mk_eq(lhand(lhand(lhand w)),lhand(lhand(rand w)))) SUBST1_TAC) THENL
   [ALL_TAC; REWRITE_TAC[]] THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC xtm THEN EQ_TAC THEN STRIP_TAC THEN
  ASM_SMT_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Existence of a fundamental domain of the rational centralizer for a Haar  *)
(* measure of the adelic centralizer: back from one of the principal ideles  *)
(* of L for the image measure                                                *)
(* (EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE).                  *)
(* ------------------------------------------------------------------------- *)

let ORBTI_FUNDAMENTAL_DOMAIN_EXISTS = prove
 (`!(k:A ring) (c:A^2^2) nu.
        number_field k /\ c IN gl2_elliptic_cell k /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (group_centralizer (general_linear_group(adele_ring k))
                                {ring_matrix_map (adele_map k) c}))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (group_centralizer (general_linear_group(adele_ring k))
                                {ring_matrix_map (adele_map k) c})) nu
        ==> ?dt. fundamental_domain
                   (IMAGE (ring_matrix_map (adele_map k))
                          (group_centralizer (general_linear_group k) {c}))
                   (\a x. ring_matrix_mul (adele_ring k) a x) nu dt`,
  let ctm = `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`
  and utm = `unit_group(adele_ring(mat2_algebra (k:A ring) (c:A^2^2)))`
  and ptm = `principal_ideles (mat2_algebra (k:A ring) (c:A^2^2))`
  and alty = `:((A^2^2->complex)->complex)#
               ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)`
  and head_is s th =
    try fst(dest_const(fst(strip_comb(concl th)))) = s
    with Failure _ -> false in
  let xty = type_of ctm in
  let xtm = mk_var("x",xty)
  and psitm = mk_var("psi",mk_fun_ty xty alty)
  and dtm = mk_var("d",mk_fun_ty alty bool_ty)
  and dttm = mk_var("dt",mk_fun_ty xty bool_ty) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let nf = CONJUNCT1 th and cell = CONJUNCT1(CONJUNCT2 th)
    and haar = CONJUNCT2(CONJUNCT2 th) in
    let nfl = CONJUNCT1(CONJUNCT2(MATCH_MP ORBTI_QUADRATIC_SETUP
                (CONJ nf cell))) in
    MAP_EVERY ASSUME_TAC [nf; cell; haar; nfl] THEN
    X_CHOOSE_THEN psitm (fun pth ->
      let iso = CONJUNCT1 pth and span = CONJUNCT1(CONJUNCT2 pth)
      and def = CONJUNCT2(CONJUNCT2 pth) in
      let giso = MATCH_MP ORBTI_PSI_GROUP_ISOMORPHISM
                  (CONJ nf (CONJ cell iso))
      and homeo = MATCH_MP ORBTI_PSI_HOMEOMORPHISM
                   (CONJ nf (CONJ cell (CONJ iso def))) in
      let mhaar = MATCH_MP HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM
                   (CONJ haar (CONJ giso homeo)) in
      MAP_EVERY ASSUME_TAC [iso; giso; mhaar] THEN
      LABEL_TAC "span" span THEN
      X_CHOOSE_THEN dtm (ASSUME_TAC o CONJUNCT1 o CONJUNCT2)
       (MATCH_MP EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE
         (CONJ nfl mhaar)))
     (MATCH_MP ORBTI_ADELE_RING_ISOMORPHISM (CONJ nf cell))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_RATIONAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated (general_linear_group(adele_ring (k:A ring)))
       (group_centralizer (general_linear_group(adele_ring k))
                          {ring_matrix_map (adele_map k) (c:A^2^2)})) =
    group_centralizer (general_linear_group(adele_ring k))
                      {ring_matrix_map (adele_map k) c}`
  ASSUME_TAC THENL
   [SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             SUBGROUP_GROUP_CENTRALIZER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier nu =
    group_centralizer (general_linear_group(adele_ring (k:A ring)))
                      {ring_matrix_map (adele_map k) (c:A^2^2)}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_centralizer (general_linear_group(adele_ring (k:A ring)))
                               {ring_matrix_map (adele_map k) (c:A^2^2)}
        ==> ring_unit (mat2_algebra (adele_ring k)
                         (ring_matrix_map (adele_map k) c)) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBTI_CENTRALIZER_UNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if head_is "haar_measure" th && is_comb(rand(concl th)) then
      ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [left_invariant_measure]
        (el 4 (CONJUNCTS(GEN_REWRITE_RULE I [haar_measure] th)))))
    else failwith "mhaar") THEN
  SUBGOAL_THEN
   `!z. z IN principal_ideles (mat2_algebra (k:A ring) (c:A^2^2))
        ==> ring_unit (adele_ring(mat2_algebra k c)) z`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `mat2_algebra (k:A ring) (c:A^2^2)`
      PRINCIPAL_IDELES_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?dt. fundamental_domain
           (IMAGE (ring_matrix_map (adele_map (k:A ring)))
                  (group_centralizer (general_linear_group k) {c:A^2^2}))
           (\z x. group_mul
                    (subgroup_generated (general_linear_group(adele_ring k))
                       (group_centralizer
                          (general_linear_group(adele_ring k))
                          {ring_matrix_map (adele_map k) c}))
                    x z) nu dt`
  (X_CHOOSE_TAC dttm) THENL
   [MATCH_MP_TAC(INST_TYPE [xty,`:A`; alty,`:B`]
      FUNDAMENTAL_DOMAIN_PREIMAGE_GROUP_ISOMORPHISM) THEN
    MAP_EVERY EXISTS_TAC [utm; psitm; ptm; dtm] THEN
    ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP] THEN CONJ_TAC THENL
     [X_GEN_TAC xtm THEN DISCH_TAC THEN
      MATCH_MP_TAC ORBTI_PRINCIPAL_CORRESPONDENCE THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC FUNDAMENTAL_DOMAIN_ACTION_EQ THEN
      EXISTS_TAC
       `ring_mul (adele_ring(mat2_algebra (k:A ring) (c:A^2^2)))` THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  EXISTS_TAC dttm THEN MATCH_MP_TAC FUNDAMENTAL_DOMAIN_ACTION_EQ THEN
  FIRST_ASSUM(fun th ->
    if head_is "fundamental_domain" th && rand(concl th) = dttm then
      EXISTS_TAC(rand(rator(rator(concl th))))
    else failwith "fd") THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBTI_CENTRALIZER_ABELIAN THEN
  EXISTS_TAC `c:A^2^2` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The band statement.                                                       *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_CENTRALIZER_BAND_POS_FINITE = prove
 (`!(k:A ring) (c:A^2^2) nu a b.
        number_field k /\ c IN gl2_elliptic_cell k /\
        haar_measure
          (subgroup_generated (general_linear_group(adele_ring k))
             (group_centralizer (general_linear_group(adele_ring k))
                                {ring_matrix_map (adele_map k) c}))
          (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (group_centralizer (general_linear_group(adele_ring k))
                                {ring_matrix_map (adele_map k) c})) nu /\
        &0 < a /\ a < b
        ==> (?dt. fundamental_domain
                    (IMAGE (ring_matrix_map (adele_map k))
                           (group_centralizer (general_linear_group k) {c}))
                    (\a x. ring_matrix_mul (adele_ring k) a x) nu dt) /\
            (!dt. fundamental_domain
                    (IMAGE (ring_matrix_map (adele_map k))
                           (group_centralizer (general_linear_group k) {c}))
                    (\a x. ring_matrix_mul (adele_ring k) a x) nu dt
                  ==> dt INTER
                      {t | a <= idele_norm k
                                  (ring_matrix_det (adele_ring k) t) /\
                           idele_norm k
                             (ring_matrix_det (adele_ring k) t) <= b}
                      IN measure_finite nu /\
                      &0 < measure_value nu
                            (dt INTER
                             {t | a <= idele_norm k
                                         (ring_matrix_det (adele_ring k) t) /\
                                  idele_norm k
                                    (ring_matrix_det (adele_ring k) t) <=
                                  b}))`,
  let ctm = `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)`
  and alty = `:((A^2^2->complex)->complex)#
               ((A^2^2->bool)->(num->A^2^2->bool)#(num->A^2^2->bool)->bool)` in
  let xty = type_of ctm in
  let psitm = mk_var("psi",mk_fun_ty xty alty)
  and dttm = mk_var("dt",mk_fun_ty xty bool_ty) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let nf = el 0 ths and cell = el 1 ths and haar = el 2 ths in
    CONJ_TAC THENL
     [ACCEPT_TAC(MATCH_MP ORBTI_FUNDAMENTAL_DOMAIN_EXISTS
        (CONJ nf (CONJ cell haar)));
      X_GEN_TAC dttm THEN
      DISCH_THEN(fun fd ->
        X_CHOOSE_THEN psitm (fun pth ->
          let iso = CONJUNCT1 pth and span = CONJUNCT1(CONJUNCT2 pth)
          and def = CONJUNCT2(CONJUNCT2 pth) in
          let homeo = MATCH_MP ORBTI_PSI_HOMEOMORPHISM
                       (CONJ nf (CONJ cell (CONJ iso def))) in
          ACCEPT_TAC(MATCH_MP ORBTI_BAND_TRANSPORT
           (end_itlist CONJ
             [nf; cell; iso; span; homeo; haar; fd; el 3 ths; el 4 ths])))
         (MATCH_MP ORBTI_ADELE_RING_ISOMORPHISM (CONJ nf cell)))]));;

the_interface := cbd_orb_torus_saved_interface;;
type_invention_error := cbd_orb_torus_saved_tie;;
