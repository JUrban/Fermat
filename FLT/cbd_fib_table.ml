(* ========================================================================= *)
(* The conjugate of a table by a field automorphism (Langlands-Tunnell).     *)
(*                                                                           *)
(*   FIB_CONJUGATE_TABLE   for a ring automorphism sg of a number field k,   *)
(*                         with inverse sgi on the field: the conjugate of a *)
(*                         cuspidal table (a, b composed with P |-> IMAGE sg *)
(*                         P, the archimedean character composed with the    *)
(*                         cut-off transport by sgi) is cuspidal, and the    *)
(*                         spherical clause and the Casimir clause pass to   *)
(*                         it                                                *)
(*   FIBC_CASIMIR_TRANSPORT                                                  *)
(*                         the transport identity of the left Casimir        *)
(*                         operator: the hypothesis that FIBA_TABLE_MODULO_  *)
(*                         TRANSPORT of FLT/cbd_fib_conjugate.ml leaves      *)
(*                         open                                              *)
(*                                                                           *)
(* Method. M is the transport of the 2 x 2 matrices over the infinite adeles *)
(* by sgi. It is multiplicative, maps GL2 to itself, and for an infinite     *)
(* place w there is a place w1 (that of the embedding of w composed with     *)
(* sgi) such that M carries the inclusion at w1 of a complex matrix c to the *)
(* inclusion at w of c, or, at a complex place where the chosen embedding of *)
(* w1 is the conjugate one, of the conjugate of c (FIBC_TRANSPORT_FACTS,     *)
(* from FIBA_ARCH_INCL_TRANSPORT). The left Casimir operators are built from *)
(* the left derivatives ld d p z = the derivative at 0 of the function       *)
(* t |-> p(incl(d(-t)) z), or 0, along three curves d (real place) or six    *)
(* (complex place). For the cut-off q1 of q o M the function of t under the  *)
(* left derivative at w1 is the function of t under the left derivative of q *)
(* at w, taken at M z (FIBC_FLOW_TRANSPORT); so the operator at w1 of q1 is  *)
(* (the operator at w of q) o M on GL2. In the conjugate case the three      *)
(* curves with imaginary directions are reflected in t, their left           *)
(* derivatives change sign (CR_ADELIC_DERIVATIVE_OR_ZERO_REFLECT of          *)
(* FLT/cbd_real_adelic.ml, FIBC_FLOW_NEG), and the operator at w1 of q1      *)
(* is (the conjugate left Casimir operator arch_left_casimir_bar at w of q)  *)
(* o M; on the archimedean algebra of cbd_ktypes k that operator is the left *)
(* Casimir operator (ARCH_LEFT_CASIMIR_BAR_EQ_ALGEBRA of                     *)
(* FLT/cbd_split_casimir.ml).                                                *)
(*                                                                           *)
(* The operators are unfolded with a variable for the left derivative (its   *)
(* defining equation as a hypothesis: FIBC_LEFT_CASIMIR_REAL, _COMPLEX,      *)
(* _BAR_COMPLEX), and the combinations of the                                *)
(* iterated left derivatives are compared by lemmas of pure logic (FIBC_     *)
(* COMBINATION_REAL, _COMPLEX, _BAR).                                        *)
(*                                                                           *)
(* Needs FLT/cbd_fib_conjugate.ml (FIRST:                                    *)
(* its needs lines load the closure in the one order that                    *)
(* loads), FLT/archsplitorbit.ml (arch_left_casimir_bar,                     *)
(* SPM_K3_RMAT_GL) and FLT/cbd_split_casimir.ml                              *)
(* (ARCH_LEFT_CASIMIR_BAR_EQ_ALGEBRA; its needs lines load                   *)
(* FLT/cbd_real_adelic.ml, which has                                         *)
(* CR_ADELIC_DERIVATIVE_OR_ZERO_REFLECT). The loads run with                 *)
(* type_invention_error off and the text of this file with it on; the        *)
(* interface is saved before the pins of the numeral priorities; both are    *)
(* put back at the end.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

let cbd_fib_table_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_fib_conjugate.ml";;
type_invention_error := false;;
needs "FLT/archsplitorbit.ml";;
(* ARCH_LEFT_CASIMIR_BAR_EQ_ALGEBRA.                                         *)
type_invention_error := false;;
needs "FLT/cbd_split_casimir.ml";;
(* CR_ADELIC_DERIVATIVE_OR_ZERO_REFLECT (loaded by the line above already).  *)
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := true;;

let cbd_fib_table_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The type of the 2 x 2 matrices over the infinite adeles of k:A ring       *)
(* (parsing only; removed at the end of the file).                           *)

new_type_abbrev("fibc_ig",`:((A->complex)->complex)^2^2`);;

(* The six curves of the Casimir operators at a complex place (the first,    *)
(* third and fifth have real entries) and the first curve in the form of     *)
(* the real places.                                                          *)

let fibc_mh =
 `\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))`;;
let fibc_mih =
 `\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                    (cexp(--(Cx t * ii)))`;;
let fibc_me = `\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))`;;
let fibc_mie = `\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))`;;
let fibc_mf = `\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))`;;
let fibc_mif = `\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))`;;
let fibc_mhr =
 `\t:real. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t)))`;;

(* Terms shared by the proofs: GL2 of the infinite adeles, the type of the   *)
(* guarded left derivatives.                                                 *)

let fibc_gli =
 `group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))
  :fibc_ig->bool`;;
let fibc_ldty =
 `:(real->complex^2^2)->(fibc_ig->complex)->fibc_ig->complex`;;

(* "ld is the left derivative at the place w, or 0": the function            *)
(*   ld d p z = the derivative at 0 of t |-> p(incl_w(d(-t)) * z) if it      *)
(*   exists, and 0 otherwise                                                 *)
(* of the definitions of arch_left_casimir and arch_left_casimir_bar, as a   *)
(* variable with its defining equation as an assumption (by Skolem).         *)

let FIBC_LD_TAC (w:term) (ldname:string) (lab:string) : tactic =
  let tm = vsubst [w,`w:A->real`]
   `!(d:real->complex^2^2) (p:fibc_ig->complex) (z:fibc_ig).
        ?v. v =
            if (\t:real^1.
                  p(ring_matrix_mul (infinite_adele_ring (k:A ring))
                     (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
               differentiable (at (lift(&0)))
            then vector_derivative
                  (\t:real^1.
                     p(ring_matrix_mul (infinite_adele_ring k)
                        (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                  (at (lift(&0)))
            else Cx(&0)` in
  SUBGOAL_THEN tm MP_TAC THENL
   [REWRITE_TAC[EXISTS_REFL]; REWRITE_TAC[SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN (mk_var(ldname,fibc_ldty)) (LABEL_TAC lab));;

(* ========================================================================= *)
(* The guarded derivative of two functions that agree.                       *)
(* ========================================================================= *)

let FIBC_GUARDED_CONG = prove
 (`!(p1:real^1->complex) p2.
        (!t. p1 t = p2 t)
        ==> (if p1 differentiable (at (lift(&0)))
             then vector_derivative p1 (at (lift(&0))) else Cx(&0)) =
            (if p2 differentiable (at (lift(&0)))
             then vector_derivative p2 (at (lift(&0))) else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(p1:real^1->complex) = p2` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; REFL_TAC]);;

(* ========================================================================= *)
(* The inclusion of a complex matrix at an infinite place, on the infinite   *)
(* adeles (arch_inf_gl_incl_at): the matrices of the curves of the Casimir   *)
(* operators lie in GL2 of the infinite adeles. FIBC_INCL_GLU_C is a copy,   *)
(* under a name of this file, of SPM_K3_INCL_GLU_C of                        *)
(* FLT/archsplitcpxdirs.ml (a file outside the needs lines of this           *)
(* file).                                                                    *)
(* ========================================================================= *)

let FIBC_INCL_GLU_C = prove
 (`!(k:A ring) (w:A->real) (x:complex^2^2).
     w IN complex_infinite_places k /\
     ~(x$1$1 * x$2$2 - x$1$2 * x$2$1 = Cx(&0))
     ==> arch_inf_gl_incl_at k w x IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(w:A->real) IN infinite_places k /\ ~(w IN real_infinite_places k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[complex_infinite_places; IN_DIFF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `infinite_place_embedding (k:A ring) (w:A->real) IN complex_embeddings k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS;
                  complex_infinite_places; IN_DIFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(RESTRICTION (ring_carrier k)
        (cnj o infinite_place_embedding (k:A ring) (w:A->real)) =
      infinite_place_embedding k w) /\
    ~(infinite_place_embedding (k:A ring) (w:A->real) =
      RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_EMBEDDINGS_CNJ; COMPLEX_INFINITE_PLACE_EMBEDDING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring k)
      (arch_inf_gl_incl_at (k:A ring) w (x:complex^2^2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[arch_inf_gl_incl_at; arch_gl_incl_at; LAMBDA_BETA;
                 DIMINDEX_2; FST] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    X_GEN_TAC `ge:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
    SUBGOAL_THEN
     `(RESTRICTION (ring_carrier k) (cnj o (ge:A->complex)) =
       infinite_place_embedding (k:A ring) (w:A->real) <=>
       ge = RESTRICTION (ring_carrier k)
              (cnj o infinite_place_embedding k w)) /\
      (RESTRICTION (ring_carrier k) (cnj o ge) =
       RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w) <=>
       ge = infinite_place_embedding k w)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
    REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[CNJ_CX; CNJ_CNJ]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                  RING_UNIT_INFINITE_ADELE_RING] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RING_MATRIX_MAT2] o
              ONCE_REWRITE_RULE[RING_MAT2_EXPAND]) THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring(k:A ring)`;
    `(arch_inf_gl_incl_at (k:A ring) (w:A->real) (x:complex^2^2))$1$1`;
    `(arch_inf_gl_incl_at (k:A ring) (w:A->real) (x:complex^2^2))$1$2`;
    `(arch_inf_gl_incl_at (k:A ring) (w:A->real) (x:complex^2^2))$2$1`;
    `(arch_inf_gl_incl_at (k:A ring) (w:A->real) (x:complex^2^2))$2$2`]
   RING_MATRIX_DET_MAT2) THEN
  ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
  X_GEN_TAC `ge:A->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[ring_sub; INFINITE_ADELE_RING] THEN
  ASM_SIMP_TAC[RESTRICTION; arch_inf_gl_incl_at; arch_gl_incl_at;
               LAMBDA_BETA; DIMINDEX_2; ARITH; FST] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; GSYM CNJ_NEG; GSYM CNJ_ADD;
                  CNJ_EQ_0] THEN
  TRY(UNDISCH_TAC
       `~((x:complex^2^2)$1$1 * x$2$2 - x$1$2 * x$2$1 = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD) THEN
  CONV_TAC COMPLEX_FIELD);;

(* The three curves at a real place (SPM_K3_RMAT_GL of FLT/                  *)
(* archsplitorbit.ml: real matrices of determinant 1, at any place).         *)

let FIBC_CURVES_IN_GL_REAL = prove
 (`!(k:A ring) (w:A->real) t.
        w IN infinite_places k
        ==> arch_inf_gl_incl_at k w
              (ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t)))) IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            arch_inf_gl_incl_at k w
              (ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            arch_inf_gl_incl_at k w
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) IN
            group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC SPM_K3_RMAT_GL THEN
  ASM_REWRITE_TAC[REAL_EXP_NEG_MUL] THEN REAL_ARITH_TAC);;

(* The six curves at a complex place.                                        *)

let FIBC_CURVES_IN_GL_COMPLEX = prove
 (`!(k:A ring) (w:A->real) t.
        w IN infinite_places k /\ ~(w IN real_infinite_places k)
        ==> arch_inf_gl_incl_at k w
              (ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))) IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            arch_inf_gl_incl_at k w
              (ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                         (cexp(--(Cx t * ii)))) IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            arch_inf_gl_incl_at k w
              (ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            arch_inf_gl_incl_at k w
              (ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))) IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            arch_inf_gl_incl_at k w
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            arch_inf_gl_incl_at k w
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))) IN
            group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A->real) IN complex_infinite_places k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC FIBC_INCL_GLU_C THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_ADD_RINV; CEXP_0] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
              COMPLEX_SUB_RZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

(* The conjugates of the matrices of the six curves: those with real         *)
(* entries are fixed, the three others are reflected in the parameter.       *)

let FIBC_CNJ_CURVES = prove
 (`(!t. ring_matrix_map cnj
          (ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))) =
        ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))) /\
   (!t. ring_matrix_map cnj
          (ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) =
        ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) /\
   (!t. ring_matrix_map cnj
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) =
        ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) /\
   (!t. ring_matrix_map cnj
          (ring_mat2 (cexp(Cx(--t) * ii)) (Cx(&0)) (Cx(&0))
                     (cexp(--(Cx(--t) * ii)))) =
        ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                  (cexp(--(Cx t * ii)))) /\
   (!t. ring_matrix_map cnj
          (ring_mat2 (Cx(&1)) (Cx(--t) * ii) (Cx(&0)) (Cx(&1))) =
        ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))) /\
   (!t. ring_matrix_map cnj
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(--t) * ii) (Cx(&1))) =
        ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1)))`,
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ; CNJ_CEXP; CNJ_MUL; CNJ_NEG;
              CNJ_CX; CNJ_II; CX_NEG; COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG;
              COMPLEX_NEG_NEG]);;

(* ========================================================================= *)
(* The left derivative under a map M of the matrices over the infinite       *)
(* adeles that is multiplicative on GL2. If M carries the inclusion at w1 of *)
(* the curve d1 to the inclusion at w of the curve d, and Q1 = Q o M on GL2, *)
(* then the left derivative at w1 along d1 of Q1, at z, is the left          *)
(* derivative at w along d of Q, at M z: the two functions of t are equal.   *)
(* For d = the reflected curve t |-> d1(--t) the derivative changes sign.    *)
(* ========================================================================= *)

let fibc_ld = mk_var("ld",fibc_ldty) and fibc_ld1 = mk_var("ld1",fibc_ldty);;

let FIBC_FLOW_TRANSPORT = prove
 (`!(k:A ring) (M:fibc_ig->fibc_ig) (w:A->real) (w1:A->real) ld ld1
    (d:real->complex^2^2) (d1:real->complex^2^2).
        (!(d:real->complex^2^2) (p:fibc_ig->complex) z.
             ld d p z =
             if (\t:real^1.
                   p(ring_matrix_mul (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                differentiable (at (lift(&0)))
             then vector_derivative
                   (\t:real^1.
                      p(ring_matrix_mul (infinite_adele_ring k)
                         (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                   (at (lift(&0)))
             else Cx(&0)) /\
        (!(d:real->complex^2^2) (p:fibc_ig->complex) z.
             ld1 d p z =
             if (\t:real^1.
                   p(ring_matrix_mul (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k w1 (d(--(drop t)))) z))
                differentiable (at (lift(&0)))
             then vector_derivative
                   (\t:real^1.
                      p(ring_matrix_mul (infinite_adele_ring k)
                         (arch_inf_gl_incl_at k w1 (d(--(drop t)))) z))
                   (at (lift(&0)))
             else Cx(&0)) /\
        (!x y. x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
               y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
               ==> M(ring_matrix_mul (infinite_adele_ring k) x y) =
                   ring_matrix_mul (infinite_adele_ring k) (M x) (M y)) /\
        (!t. arch_inf_gl_incl_at k w1 (d1 t) IN
             group_carrier(general_linear_group(infinite_adele_ring k)) /\
             M(arch_inf_gl_incl_at k w1 (d1 t)) =
             arch_inf_gl_incl_at k w (d t))
        ==> !(Q1:fibc_ig->complex) Q z.
                (!y. y IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                     ==> Q1 y = Q(M y)) /\
                z IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
                ==> ld1 d1 Q1 z = ld d Q (M z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
   (CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
     (CONJUNCTS_THEN2 (LABEL_TAC "mm") (LABEL_TAC "dd")))) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qq") ASSUME_TAC) THEN
  MATCH_MP_TAC FIBC_GUARDED_CONG THEN X_GEN_TAC `t:real^1` THEN
  BETA_TAC THEN
  USE_THEN "dd" (STRIP_ASSUME_TAC o SPEC `--(drop t)`) THEN
  USE_THEN "qq" (MP_TAC o SPEC
   `ring_matrix_mul (infinite_adele_ring (k:A ring))
      (arch_inf_gl_incl_at k w1 ((d1:real->complex^2^2)(--(drop t))))
      (z:fibc_ig)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  USE_THEN "mm" (MP_TAC o SPECL
   [`arch_inf_gl_incl_at (k:A ring) w1
       ((d1:real->complex^2^2)(--(drop t)))`;
    `z:fibc_ig`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let FIBC_FLOW_REFLECT = prove
 (`!(k:A ring) (w:A->real) ld.
        (!(d:real->complex^2^2) (p:fibc_ig->complex) z.
             ld d p z =
             if (\t:real^1.
                   p(ring_matrix_mul (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                differentiable (at (lift(&0)))
             then vector_derivative
                   (\t:real^1.
                      p(ring_matrix_mul (infinite_adele_ring k)
                         (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                   (at (lift(&0)))
             else Cx(&0))
        ==> !(d:real->complex^2^2) (Q:fibc_ig->complex) u.
                ld (\t. d(--t)) Q u = --(ld d Q u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC
   `\t:real^1.
      (Q:fibc_ig->complex)
      (ring_matrix_mul (infinite_adele_ring (k:A ring))
        (arch_inf_gl_incl_at k w ((d:real->complex^2^2)(--(drop t)))) u)`
   CR_ADELIC_DERIVATIVE_OR_ZERO_REFLECT) THEN
  REWRITE_TAC[DROP_NEG]);;

let FIBC_FLOW_NEG = prove
 (`!(k:A ring) (M:fibc_ig->fibc_ig) (w:A->real) (w1:A->real) ld ld1
    (d:real->complex^2^2).
        (!(d:real->complex^2^2) (p:fibc_ig->complex) z.
             ld d p z =
             if (\t:real^1.
                   p(ring_matrix_mul (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                differentiable (at (lift(&0)))
             then vector_derivative
                   (\t:real^1.
                      p(ring_matrix_mul (infinite_adele_ring k)
                         (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                   (at (lift(&0)))
             else Cx(&0)) /\
        (!(d:real->complex^2^2) (p:fibc_ig->complex) z.
             ld1 d p z =
             if (\t:real^1.
                   p(ring_matrix_mul (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k w1 (d(--(drop t)))) z))
                differentiable (at (lift(&0)))
             then vector_derivative
                   (\t:real^1.
                      p(ring_matrix_mul (infinite_adele_ring k)
                         (arch_inf_gl_incl_at k w1 (d(--(drop t)))) z))
                   (at (lift(&0)))
             else Cx(&0)) /\
        (!x y. x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
               y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
               ==> M(ring_matrix_mul (infinite_adele_ring k) x y) =
                   ring_matrix_mul (infinite_adele_ring k) (M x) (M y)) /\
        (!t. arch_inf_gl_incl_at k w1 (d t) IN
             group_carrier(general_linear_group(infinite_adele_ring k)) /\
             M(arch_inf_gl_incl_at k w1 (d t)) =
             arch_inf_gl_incl_at k w (d(--t)))
        ==> !(Q1:fibc_ig->complex) Q z.
                (!y. y IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                     ==> Q1 y = Q(M y)) /\
                z IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
                ==> ld1 d Q1 z = --(ld d Q (M z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ld")
   (CONJUNCTS_THEN2 (LABEL_TAC "ld1")
     (CONJUNCTS_THEN2 (LABEL_TAC "mm") (LABEL_TAC "dd")))) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qq") ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:fibc_ig->fibc_ig`; `w:A->real`; `w1:A->real`;
    fibc_ld; fibc_ld1;
    `\t:real. (d:real->complex^2^2)(--t)`; `d:real->complex^2^2`]
   FIBC_FLOW_TRANSPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "ld" ACCEPT_TAC; USE_THEN "ld1" ACCEPT_TAC;
      USE_THEN "mm" ACCEPT_TAC;
      BETA_TAC THEN USE_THEN "dd" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`Q1:fibc_ig->complex`; `Q:fibc_ig->complex`; `z:fibc_ig`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "qq" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; fibc_ld] FIBC_FLOW_REFLECT) THEN
  ANTS_TAC THENL [USE_THEN "ld" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o SPECL
   [`d:real->complex^2^2`; `Q:fibc_ig->complex`;
    `(M:fibc_ig->fibc_ig) z`]));;

(* ========================================================================= *)
(* The left Casimir operators unfolded, with a variable ld for the left      *)
(* derivative and variables for the curves: arch_left_casimir at a real      *)
(* place (after CRK_ARCH_LEFT_CASIMIR_REAL of FLT/cbd_real_casimir.ml),      *)
(* arch_left_casimir at a complex place, and arch_left_casimir_bar at a      *)
(* complex place (del and its conjugate written out).                        *)
(* ========================================================================= *)

let FIBC_LEFT_CASIMIR_REAL = prove
 (`!(k:A ring) (w:A->real) ld mh me mf.
        (!(d:real->complex^2^2) (p:fibc_ig->complex) z.
             ld d p z =
             if (\t:real^1.
                   p(ring_matrix_mul (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                differentiable (at (lift(&0)))
             then vector_derivative
                   (\t:real^1.
                      p(ring_matrix_mul (infinite_adele_ring k)
                         (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                   (at (lift(&0)))
             else Cx(&0)) /\
        mh = (\t:real. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0))
                                 (Cx(exp(--t)))) /\
        me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) /\
        mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1)))
        ==> !q. w IN real_infinite_places k
                ==> arch_left_casimir k w q =
                    \y. --((Cx(&1 / &4) * ld mh (ld mh q) y -
                            Cx(&1 / &2) * ld mh q y) +
                           ld me (ld mf q) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[arch_left_casimir] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[arch_inf_gl_incl_at]);;

let FIBC_LEFT_CASIMIR_COMPLEX = prove
 (`!(k:A ring) (w:A->real) ld mh mih me mie mf mif.
        (!(d:real->complex^2^2) (p:fibc_ig->complex) z.
             ld d p z =
             if (\t:real^1.
                   p(ring_matrix_mul (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                differentiable (at (lift(&0)))
             then vector_derivative
                   (\t:real^1.
                      p(ring_matrix_mul (infinite_adele_ring k)
                         (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                   (at (lift(&0)))
             else Cx(&0)) /\
        mh = (\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0))
                                 (cexp(--Cx t))) /\
        mih = (\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                  (cexp(--(Cx t * ii)))) /\
        me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) /\
        mie = (\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))) /\
        mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) /\
        mif = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1)))
        ==> !q. ~(w IN real_infinite_places k)
                ==> arch_left_casimir k w q =
                    \y. --((Cx(&1 / &4) *
                            (Cx(&1 / &2) *
                             (ld mh (\u. Cx(&1 / &2) *
                                         (ld mh q u - ii * ld mih q u)) y -
                              ii *
                              ld mih (\u. Cx(&1 / &2) *
                                          (ld mh q u - ii * ld mih q u)) y)) -
                            Cx(&1 / &2) *
                            (Cx(&1 / &2) * (ld mh q y - ii * ld mih q y))) +
                           Cx(&1 / &2) *
                           (ld me (\u. Cx(&1 / &2) *
                                       (ld mf q u - ii * ld mif q u)) y -
                            ii *
                            ld mie (\u. Cx(&1 / &2) *
                                        (ld mf q u - ii * ld mif q u)) y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[arch_left_casimir] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[arch_inf_gl_incl_at]);;

let FIBC_LEFT_CASIMIR_BAR_COMPLEX = prove
 (`!(k:A ring) (w:A->real) ld mh mih me mie mf mif.
        (!(d:real->complex^2^2) (p:fibc_ig->complex) z.
             ld d p z =
             if (\t:real^1.
                   p(ring_matrix_mul (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                differentiable (at (lift(&0)))
             then vector_derivative
                   (\t:real^1.
                      p(ring_matrix_mul (infinite_adele_ring k)
                         (arch_inf_gl_incl_at k w (d(--(drop t)))) z))
                   (at (lift(&0)))
             else Cx(&0)) /\
        mh = (\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0))
                                 (cexp(--Cx t))) /\
        mih = (\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                  (cexp(--(Cx t * ii)))) /\
        me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) /\
        mie = (\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))) /\
        mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) /\
        mif = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1)))
        ==> !q. ~(w IN real_infinite_places k)
                ==> arch_left_casimir_bar k w q =
                    \y. --((Cx(&1 / &4) *
                            (Cx(&1 / &2) *
                             (ld mh (\u. Cx(&1 / &2) *
                                         (ld mh q u + ii * ld mih q u)) y +
                              ii *
                              ld mih (\u. Cx(&1 / &2) *
                                          (ld mh q u + ii * ld mih q u)) y)) -
                            Cx(&1 / &2) *
                            (Cx(&1 / &2) * (ld mh q y + ii * ld mih q y))) +
                           Cx(&1 / &2) *
                           (ld me (\u. Cx(&1 / &2) *
                                       (ld mf q u + ii * ld mif q u)) y +
                            ii *
                            ld mie (\u. Cx(&1 / &2) *
                                        (ld mf q u + ii * ld mif q u)) y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[arch_left_casimir_bar] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[arch_inf_gl_incl_at]);;

(* ========================================================================= *)
(* The Casimir combinations under a map M, for two families L1 and L of      *)
(* operators on functions (pure logic; no constant of the adeles). If along  *)
(* each curve L1 of a function that is Q o M on the set s is (L of Q) o M on *)
(* s, the real and the complex Casimir combination of L1 are those of L      *)
(* composed with M; if along the three imaginary curves the sign is          *)
(* reversed, the complex combination of L1 is the conjugate combination of   *)
(* L composed with M.                                                        *)
(* ========================================================================= *)

let FIBC_COMBINATION_REAL = prove
 (`!(s:X->bool) (M:X->X) (L1:D->(X->complex)->X->complex)
    (L:D->(X->complex)->X->complex) mh me mf.
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mh Q1 z = L mh Q (M z)) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 me Q1 z = L me Q (M z)) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mf Q1 z = L mf Q (M z))
        ==> !q1 q x.
                (!y. y IN s ==> q1 y = q(M y)) /\ x IN s
                ==> --((Cx(&1 / &4) * L1 mh (L1 mh q1) x -
                        Cx(&1 / &2) * L1 mh q1 x) +
                       L1 me (L1 mf q1) x) =
                    --((Cx(&1 / &4) * L mh (L mh q) (M x) -
                        Cx(&1 / &2) * L mh q (M x)) +
                       L me (L mf q) (M x))`,
  let fo lab =
    X_GEN_TAC `y:X` THEN DISCH_TAC THEN USE_THEN lab MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "q" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]
  and so lab hyp =
    USE_THEN lab MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN hyp ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h")
   (CONJUNCTS_THEN2 (LABEL_TAC "e") (LABEL_TAC "f"))) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q") ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!y:X. y IN s
          ==> (L1:D->(X->complex)->X->complex) mh q1 y =
              (L:D->(X->complex)->X->complex) mh q ((M:X->X) y)`
  (LABEL_TAC "qh") THENL [fo "h"; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:X. y IN s
          ==> (L1:D->(X->complex)->X->complex) mf q1 y =
              (L:D->(X->complex)->X->complex) mf q ((M:X->X) y)`
  (LABEL_TAC "qf") THENL [fo "f"; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L1:D->(X->complex)->X->complex) mh (L1 mh q1) x =
    (L:D->(X->complex)->X->complex) mh (L mh q) ((M:X->X) x)`
  SUBST1_TAC THENL [so "h" "qh"; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L1:D->(X->complex)->X->complex) me (L1 mf q1) x =
    (L:D->(X->complex)->X->complex) me (L mf q) ((M:X->X) x)`
  SUBST1_TAC THENL [so "e" "qf"; ALL_TAC] THEN
  USE_THEN "qh" (MP_TAC o SPEC `x:X`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

let FIBC_COMBINATION_COMPLEX = prove
 (`!(s:X->bool) (M:X->X) (L1:D->(X->complex)->X->complex)
    (L:D->(X->complex)->X->complex) mh mih me mie mf mif.
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mh Q1 z = L mh Q (M z)) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mih Q1 z = L mih Q (M z)) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 me Q1 z = L me Q (M z)) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mie Q1 z = L mie Q (M z)) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mf Q1 z = L mf Q (M z)) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mif Q1 z = L mif Q (M z))
        ==> !q1 q x.
                (!y. y IN s ==> q1 y = q(M y)) /\ x IN s
                ==> --((Cx(&1 / &4) *
                        (Cx(&1 / &2) *
                         (L1 mh (\u. Cx(&1 / &2) *
                                     (L1 mh q1 u - ii * L1 mih q1 u)) x -
                          ii *
                          L1 mih (\u. Cx(&1 / &2) *
                                      (L1 mh q1 u - ii * L1 mih q1 u)) x)) -
                        Cx(&1 / &2) *
                        (Cx(&1 / &2) * (L1 mh q1 x - ii * L1 mih q1 x))) +
                       Cx(&1 / &2) *
                       (L1 me (\u. Cx(&1 / &2) *
                                   (L1 mf q1 u - ii * L1 mif q1 u)) x -
                        ii *
                        L1 mie (\u. Cx(&1 / &2) *
                                    (L1 mf q1 u - ii * L1 mif q1 u)) x)) =
                    --((Cx(&1 / &4) *
                        (Cx(&1 / &2) *
                         (L mh (\u. Cx(&1 / &2) *
                                    (L mh q u - ii * L mih q u)) (M x) -
                          ii *
                          L mih (\u. Cx(&1 / &2) *
                                     (L mh q u - ii * L mih q u)) (M x))) -
                        Cx(&1 / &2) *
                        (Cx(&1 / &2) *
                         (L mh q (M x) - ii * L mih q (M x)))) +
                       Cx(&1 / &2) *
                       (L me (\u. Cx(&1 / &2) *
                                  (L mf q u - ii * L mif q u)) (M x) -
                        ii *
                        L mie (\u. Cx(&1 / &2) *
                                   (L mf q u - ii * L mif q u)) (M x)))`,
  let fo lab v =
    USE_THEN lab (MP_TAC o SPECL [`q1:X->complex`; `q:X->complex`; v]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "q" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC]
  and so lab hyp =
    USE_THEN lab MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [BETA_TAC THEN USE_THEN hyp ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (lab,c) -> LABEL_TAC lab c)
     (zip ["h"; "ih"; "e"; "ie"; "f"; "if"] (CONJUNCTS th))) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q") ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!y:X. y IN s
          ==> Cx(&1 / &2) *
              ((L1:D->(X->complex)->X->complex) mh q1 y -
               ii * L1 mih q1 y) =
              Cx(&1 / &2) *
              ((L:D->(X->complex)->X->complex) mh q ((M:X->X) y) -
               ii * L mih q (M y))`
  (LABEL_TAC "ah") THENL
   [X_GEN_TAC `y:X` THEN DISCH_TAC THEN fo "h" `y:X` THEN fo "ih" `y:X` THEN
    REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:X. y IN s
          ==> Cx(&1 / &2) *
              ((L1:D->(X->complex)->X->complex) mf q1 y -
               ii * L1 mif q1 y) =
              Cx(&1 / &2) *
              ((L:D->(X->complex)->X->complex) mf q ((M:X->X) y) -
               ii * L mif q (M y))`
  (LABEL_TAC "af") THENL
   [X_GEN_TAC `y:X` THEN DISCH_TAC THEN fo "f" `y:X` THEN fo "if" `y:X` THEN
    REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(L1:D->(X->complex)->X->complex) mh
      (\u. Cx(&1 / &2) * (L1 mh q1 u - ii * L1 mih q1 u)) x =
    (L:D->(X->complex)->X->complex) mh
      (\u. Cx(&1 / &2) * (L mh q u - ii * L mih q u)) ((M:X->X) x)`
  SUBST1_TAC THENL [so "h" "ah"; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L1:D->(X->complex)->X->complex) mih
      (\u. Cx(&1 / &2) * (L1 mh q1 u - ii * L1 mih q1 u)) x =
    (L:D->(X->complex)->X->complex) mih
      (\u. Cx(&1 / &2) * (L mh q u - ii * L mih q u)) ((M:X->X) x)`
  SUBST1_TAC THENL [so "ih" "ah"; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L1:D->(X->complex)->X->complex) me
      (\u. Cx(&1 / &2) * (L1 mf q1 u - ii * L1 mif q1 u)) x =
    (L:D->(X->complex)->X->complex) me
      (\u. Cx(&1 / &2) * (L mf q u - ii * L mif q u)) ((M:X->X) x)`
  SUBST1_TAC THENL [so "e" "af"; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L1:D->(X->complex)->X->complex) mie
      (\u. Cx(&1 / &2) * (L1 mf q1 u - ii * L1 mif q1 u)) x =
    (L:D->(X->complex)->X->complex) mie
      (\u. Cx(&1 / &2) * (L mf q u - ii * L mif q u)) ((M:X->X) x)`
  SUBST1_TAC THENL [so "ie" "af"; ALL_TAC] THEN
  fo "h" `x:X` THEN fo "ih" `x:X` THEN REFL_TAC);;

let FIBC_COMBINATION_BAR = prove
 (`!(s:X->bool) (M:X->X) (L1:D->(X->complex)->X->complex)
    (L:D->(X->complex)->X->complex) mh mih me mie mf mif.
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mh Q1 z = L mh Q (M z)) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mih Q1 z = --(L mih Q (M z))) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 me Q1 z = L me Q (M z)) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mie Q1 z = --(L mie Q (M z))) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mf Q1 z = L mf Q (M z)) /\
        (!Q1 Q z. (!y. y IN s ==> Q1 y = Q(M y)) /\ z IN s
                  ==> L1 mif Q1 z = --(L mif Q (M z)))
        ==> !q1 q x.
                (!y. y IN s ==> q1 y = q(M y)) /\ x IN s
                ==> --((Cx(&1 / &4) *
                        (Cx(&1 / &2) *
                         (L1 mh (\u. Cx(&1 / &2) *
                                     (L1 mh q1 u - ii * L1 mih q1 u)) x -
                          ii *
                          L1 mih (\u. Cx(&1 / &2) *
                                      (L1 mh q1 u - ii * L1 mih q1 u)) x)) -
                        Cx(&1 / &2) *
                        (Cx(&1 / &2) * (L1 mh q1 x - ii * L1 mih q1 x))) +
                       Cx(&1 / &2) *
                       (L1 me (\u. Cx(&1 / &2) *
                                   (L1 mf q1 u - ii * L1 mif q1 u)) x -
                        ii *
                        L1 mie (\u. Cx(&1 / &2) *
                                    (L1 mf q1 u - ii * L1 mif q1 u)) x)) =
                    --((Cx(&1 / &4) *
                        (Cx(&1 / &2) *
                         (L mh (\u. Cx(&1 / &2) *
                                    (L mh q u + ii * L mih q u)) (M x) +
                          ii *
                          L mih (\u. Cx(&1 / &2) *
                                     (L mh q u + ii * L mih q u)) (M x))) -
                        Cx(&1 / &2) *
                        (Cx(&1 / &2) *
                         (L mh q (M x) + ii * L mih q (M x)))) +
                       Cx(&1 / &2) *
                       (L me (\u. Cx(&1 / &2) *
                                  (L mf q u + ii * L mif q u)) (M x) +
                        ii *
                        L mie (\u. Cx(&1 / &2) *
                                   (L mf q u + ii * L mif q u)) (M x)))`,
  let fo lab v =
    USE_THEN lab (MP_TAC o SPECL [`q1:X->complex`; `q:X->complex`; v]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "q" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC]
  and so lab hyp =
    USE_THEN lab MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [BETA_TAC THEN USE_THEN hyp ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]
  and fin = REWRITE_TAC[COMPLEX_MUL_RNEG; COMPLEX_SUB_RNEG] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (lab,c) -> LABEL_TAC lab c)
     (zip ["h"; "ih"; "e"; "ie"; "f"; "if"] (CONJUNCTS th))) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q") ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!y:X. y IN s
          ==> Cx(&1 / &2) *
              ((L1:D->(X->complex)->X->complex) mh q1 y -
               ii * L1 mih q1 y) =
              Cx(&1 / &2) *
              ((L:D->(X->complex)->X->complex) mh q ((M:X->X) y) +
               ii * L mih q (M y))`
  (LABEL_TAC "ah") THENL
   [X_GEN_TAC `y:X` THEN DISCH_TAC THEN fo "h" `y:X` THEN fo "ih" `y:X` THEN
    fin;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:X. y IN s
          ==> Cx(&1 / &2) *
              ((L1:D->(X->complex)->X->complex) mf q1 y -
               ii * L1 mif q1 y) =
              Cx(&1 / &2) *
              ((L:D->(X->complex)->X->complex) mf q ((M:X->X) y) +
               ii * L mif q (M y))`
  (LABEL_TAC "af") THENL
   [X_GEN_TAC `y:X` THEN DISCH_TAC THEN fo "f" `y:X` THEN fo "if" `y:X` THEN
    fin;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(L1:D->(X->complex)->X->complex) mh
      (\u. Cx(&1 / &2) * (L1 mh q1 u - ii * L1 mih q1 u)) x =
    (L:D->(X->complex)->X->complex) mh
      (\u. Cx(&1 / &2) * (L mh q u + ii * L mih q u)) ((M:X->X) x)`
  SUBST1_TAC THENL [so "h" "ah"; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L1:D->(X->complex)->X->complex) mih
      (\u. Cx(&1 / &2) * (L1 mh q1 u - ii * L1 mih q1 u)) x =
    --((L:D->(X->complex)->X->complex) mih
         (\u. Cx(&1 / &2) * (L mh q u + ii * L mih q u)) ((M:X->X) x))`
  SUBST1_TAC THENL [so "ih" "ah"; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L1:D->(X->complex)->X->complex) me
      (\u. Cx(&1 / &2) * (L1 mf q1 u - ii * L1 mif q1 u)) x =
    (L:D->(X->complex)->X->complex) me
      (\u. Cx(&1 / &2) * (L mf q u + ii * L mif q u)) ((M:X->X) x)`
  SUBST1_TAC THENL [so "e" "af"; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L1:D->(X->complex)->X->complex) mie
      (\u. Cx(&1 / &2) * (L1 mf q1 u - ii * L1 mif q1 u)) x =
    --((L:D->(X->complex)->X->complex) mie
         (\u. Cx(&1 / &2) * (L mf q u + ii * L mif q u)) ((M:X->X) x))`
  SUBST1_TAC THENL [so "ie" "af"; ALL_TAC] THEN
  fo "h" `x:X` THEN fo "ih" `x:X` THEN fin);;

(* ========================================================================= *)
(* The transport M = ring_matrix_map (infinite_adele_transport (k,k) sgi) of *)
(* the matrices over the infinite adeles, for sgi the inverse on the field   *)
(* of a ring automorphism sg: it is multiplicative on GL2, maps GL2 to       *)
(* itself, and for every infinite place w there is a place w1, real iff w    *)
(* is, such that M carries the inclusion at w1 of a matrix c to the          *)
(* inclusion at w of c, or (w complex) the inclusion at w1 of the conjugate  *)
(* of c to the inclusion at w of c (from FIBA_ARCH_INCL_TRANSPORT at the     *)
(* element of the Galois group with the values of sg, by the parts on the    *)
(* infinite adeles and the inverse transport).                               *)
(* ========================================================================= *)

let FIBC_TRANSPORT_FACTS = prove
 (`!(k:A ring) sg sgi (w:A->real).
        number_field k /\ ring_automorphism k sg /\
        ring_automorphism k sgi /\
        (!x. x IN ring_carrier k ==> sgi(sg x) = x) /\
        w IN infinite_places k
        ==> (!(x:fibc_ig) y.
                x IN group_carrier
                      (general_linear_group(infinite_adele_ring k)) /\
                y IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
                ==> ring_matrix_map (infinite_adele_transport (k,k) sgi)
                      (ring_matrix_mul (infinite_adele_ring k) x y) =
                    ring_matrix_mul (infinite_adele_ring k)
                      (ring_matrix_map
                        (infinite_adele_transport (k,k) sgi) x)
                      (ring_matrix_map
                        (infinite_adele_transport (k,k) sgi) y)) /\
            (!x:fibc_ig.
                x IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
                ==> ring_matrix_map (infinite_adele_transport (k,k) sgi) x IN
                    group_carrier
                      (general_linear_group(infinite_adele_ring k))) /\
            ?w1. w1 IN infinite_places k /\
                 (w1 IN real_infinite_places k <=>
                  w IN real_infinite_places k) /\
                 ((!c. arch_inf_gl_incl_at k w c IN
                       group_carrier
                        (general_linear_group(infinite_adele_ring k))
                       ==> ring_matrix_map
                             (infinite_adele_transport (k,k) sgi)
                             (arch_inf_gl_incl_at k w1 c) =
                           arch_inf_gl_incl_at k w c) \/
                  ~(w IN real_infinite_places k) /\
                  (!c. arch_inf_gl_incl_at k w c IN
                       group_carrier
                        (general_linear_group(infinite_adele_ring k))
                       ==> ring_matrix_map
                             (infinite_adele_transport (k,k) sgi)
                             (arch_inf_gl_incl_at k w1
                               (ring_matrix_map cnj c)) =
                           arch_inf_gl_incl_at k w c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`] FIBA_GALOIS_OF_AUTOMORPHISM) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg0:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sg0:A->A`; `sg:A->A`; `sgi:A->A`]
    FIBA_GALOIS_INVERSE_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ieq")] THEN
  MP_TAC(ISPECL [`k:A ring`; `sgi:A->A`; `inverse (sg0:A->A)`]
    FIBA_TRANSPORT_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `sg0:A->A`] FIBA_GALOIS_BASICS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `sg0:A->A`] FIBA_TRANSPORT_BASE_INF) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `sg0:A->A`] FIBA_SIGMA_ARCH_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "inv" o el 3 o CONJUNCTS)] THEN
  MP_TAC(ISPECL [`k:A ring`; `inverse (sg0:A->A)`]
    FIBA_SIGMA_ARCH_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "mg" o MATCH_MP FIBA_AUTOMORPHISM_CARRIER o
               CONJUNCT1)] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FIBA_IN_GL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "mg" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `sg0:A->A`; `w:A->real`]
    FIBA_ARCH_INCL_TRANSPORT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:A->real`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "riff") (LABEL_TAC "cases")))) THEN
  EXISTS_TAC `w1:A->real` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "riff" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(u:A->real) c.
        ring_matrix_map (infinite_adele_transport (k,k) sg0)
          (arch_inf_gl_incl_at k u c) =
        ((lambda i j. FST((sigma_adelic_act k sg0
                            (arch_gl_incl_at k u c))$i$j)):fibc_ig)`
  (LABEL_TAC "fst") THENL
   [REWRITE_TAC[arch_inf_gl_incl_at; FIBA_SIGMA_FST]; ALL_TAC] THEN
  USE_THEN "cases" (DISJ_CASES_THEN2 (LABEL_TAC "c1")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c2"))) THENL
   [DISJ1_TAC THEN X_GEN_TAC `c:complex^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `arch_inf_gl_incl_at (k:A ring) w1 c =
      ring_matrix_map (infinite_adele_transport (k,k) sg0)
        (arch_inf_gl_incl_at k w c)`
    SUBST1_TAC THENL
     [USE_THEN "fst" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "c1" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[arch_inf_gl_incl_at];
      USE_THEN "inv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `c:complex^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `arch_inf_gl_incl_at (k:A ring) w1 (ring_matrix_map cnj c) =
      ring_matrix_map (infinite_adele_transport (k,k) sg0)
        (arch_inf_gl_incl_at k w c)`
    SUBST1_TAC THENL
     [USE_THEN "fst" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "c2" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[arch_inf_gl_incl_at; ring_matrix_map];
      USE_THEN "inv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ========================================================================= *)
(* The left Casimir operator of the cut-off of q o M at the place w1, for a  *)
(* map M of the matrices over the infinite adeles that is multiplicative on  *)
(* GL2 and carries the inclusions at w1 to the inclusions at w: at a real    *)
(* place and at a complex place where M carries the inclusion of c to that   *)
(* of c it is (the left Casimir operator of q at w) o M; at a complex place  *)
(* where M carries the inclusion of the conjugate of c to that of c it is    *)
(* (the conjugate left Casimir operator of q at w) o M. The proofs: both     *)
(* operators unfolded with left derivatives ld1 (at w1) and ld (at w), the   *)
(* transport of the left derivative along each curve (FIBC_FLOW_TRANSPORT,   *)
(* FIBC_FLOW_NEG), and the combination lemmas.                               *)
(* ========================================================================= *)

let fibc_curves_real = [fibc_mhr; fibc_me; fibc_mf];;
let fibc_curves_complex =
  [fibc_mh; fibc_mih; fibc_me; fibc_mie; fibc_mf; fibc_mif];;

(* the unfolded form of a left Casimir operator at the place w, from the     *)
(* equation ldth of ld and the theorem wth that w is real, or is not real    *)

let fibc_unfold (lemma:thm) (curves:term list) (w:term) (ld:term)
                (ldth:thm) (wth:thm) =
  let th1 = ISPECL ([`k:A ring`; w; ld] @ curves) lemma in
  MATCH_MP (MATCH_MP th1 (end_itlist CONJ (ldth :: map REFL curves))) wth;;

(* the transport of the left derivative along the curve d (with the sign     *)
(* reversed if neg), given a tactic for the inclusions of the curve; the     *)
(* goal has the variables k, M, w, w1 and the assumptions "ld", "ld1", "mm"  *)

let FIBC_FLOW_TAC (neg:bool) (d:term) (dirtac:tactic) : tactic =
  (if neg then
     MP_TAC(ISPECL
      [`k:A ring`; `M:fibc_ig->fibc_ig`; `w:A->real`; `w1:A->real`;
       fibc_ld; fibc_ld1; d] FIBC_FLOW_NEG)
   else
     MP_TAC(ISPECL
      [`k:A ring`; `M:fibc_ig->fibc_ig`; `w:A->real`; `w1:A->real`;
       fibc_ld; fibc_ld1; d; d] FIBC_FLOW_TRANSPORT)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "ld" ACCEPT_TAC; USE_THEN "ld1" ACCEPT_TAC;
      USE_THEN "mm" ACCEPT_TAC;
      X_GEN_TAC `t:real` THEN BETA_TAC THEN dirtac];
    DISCH_THEN ACCEPT_TAC];;

(* the inclusions of a curve when M carries the inclusion at w1 of c to the  *)
(* inclusion at w of c (assumption "tr"); memb = the curves are in GL2       *)

let FIBC_DIR_TAC (memb:thm) : tactic =
  CONJ_TAC THENL
   [ASM_SIMP_TAC[memb];
    USE_THEN "tr" MATCH_MP_TAC THEN ASM_SIMP_TAC[memb]];;

(* the same when M carries the inclusion at w1 of the conjugate of c to the  *)
(* inclusion at w of c; c0 = the matrix of the curve at w                    *)

let FIBC_DIR_CNJ_TAC (c0:term) : tactic =
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FIBC_CURVES_IN_GL_COMPLEX];
    USE_THEN "tr" (MP_TAC o SPEC c0) THEN
    REWRITE_TAC[FIBC_CNJ_CURVES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIBC_CURVES_IN_GL_COMPLEX]];;

(* the combination lemma comb for the curves, with the tactics flows for     *)
(* its hypotheses, at the cut-off of q o M, q and x                          *)

let FIBC_COMBINE_TAC (comb:thm) (curves:term list) (flows:tactic list)
    : tactic =
  MP_TAC(ISPECL
   ([fibc_gli; `M:fibc_ig->fibc_ig`; fibc_ld1; fibc_ld] @ curves) comb) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THENL flows; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\y:fibc_ig.
        if y IN group_carrier
                 (general_linear_group(infinite_adele_ring (k:A ring)))
        then (q:fibc_ig->complex)((M:fibc_ig->fibc_ig) y) else Cx(&0)`;
    `q:fibc_ig->complex`; `x:fibc_ig`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `y:fibc_ig` THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC];;

let FIBC_CASIMIR_TRANSPORT_REAL = prove
 (`!(k:A ring) (M:fibc_ig->fibc_ig) (w:A->real) (w1:A->real)
    (q:fibc_ig->complex) x.
        (!x y. x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
               y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
               ==> M(ring_matrix_mul (infinite_adele_ring k) x y) =
                   ring_matrix_mul (infinite_adele_ring k) (M x) (M y)) /\
        w IN infinite_places k /\ w1 IN infinite_places k /\
        w IN real_infinite_places k /\ w1 IN real_infinite_places k /\
        (!c. arch_inf_gl_incl_at k w c IN
             group_carrier(general_linear_group(infinite_adele_ring k))
             ==> M(arch_inf_gl_incl_at k w1 c) = arch_inf_gl_incl_at k w c) /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> arch_left_casimir k w1
              (\y. if y IN group_carrier
                            (general_linear_group(infinite_adele_ring k))
                   then q(M y) else Cx(&0)) x =
            arch_left_casimir k w q (M x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "mm" (el 0 ths) THEN ASSUME_TAC (el 1 ths) THEN
    ASSUME_TAC (el 2 ths) THEN LABEL_TAC "rw" (el 3 ths) THEN
    LABEL_TAC "rw1" (el 4 ths) THEN LABEL_TAC "tr" (el 5 ths) THEN
    ASSUME_TAC (el 6 ths)) THEN
  FIBC_LD_TAC `w:A->real` "ld" "ld" THEN
  FIBC_LD_TAC `w1:A->real` "ld1" "ld1" THEN
  USE_THEN "ld" (fun ldth -> USE_THEN "rw" (fun wth ->
    REWRITE_TAC[fibc_unfold FIBC_LEFT_CASIMIR_REAL fibc_curves_real
                  `w:A->real` fibc_ld ldth wth])) THEN
  USE_THEN "ld1" (fun ldth -> USE_THEN "rw1" (fun wth ->
    REWRITE_TAC[fibc_unfold FIBC_LEFT_CASIMIR_REAL fibc_curves_real
                  `w1:A->real` fibc_ld1 ldth wth])) THEN
  FIBC_COMBINE_TAC FIBC_COMBINATION_REAL fibc_curves_real
   (map (fun d -> FIBC_FLOW_TAC false d
                    (FIBC_DIR_TAC FIBC_CURVES_IN_GL_REAL))
        fibc_curves_real));;

let FIBC_CASIMIR_TRANSPORT_COMPLEX = prove
 (`!(k:A ring) (M:fibc_ig->fibc_ig) (w:A->real) (w1:A->real)
    (q:fibc_ig->complex) x.
        (!x y. x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
               y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
               ==> M(ring_matrix_mul (infinite_adele_ring k) x y) =
                   ring_matrix_mul (infinite_adele_ring k) (M x) (M y)) /\
        w IN infinite_places k /\ w1 IN infinite_places k /\
        ~(w IN real_infinite_places k) /\
        ~(w1 IN real_infinite_places k) /\
        (!c. arch_inf_gl_incl_at k w c IN
             group_carrier(general_linear_group(infinite_adele_ring k))
             ==> M(arch_inf_gl_incl_at k w1 c) = arch_inf_gl_incl_at k w c) /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> arch_left_casimir k w1
              (\y. if y IN group_carrier
                            (general_linear_group(infinite_adele_ring k))
                   then q(M y) else Cx(&0)) x =
            arch_left_casimir k w q (M x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "mm" (el 0 ths) THEN ASSUME_TAC (el 1 ths) THEN
    ASSUME_TAC (el 2 ths) THEN LABEL_TAC "rw" (el 3 ths) THEN
    LABEL_TAC "rw1" (el 4 ths) THEN LABEL_TAC "tr" (el 5 ths) THEN
    ASSUME_TAC (el 6 ths)) THEN
  FIBC_LD_TAC `w:A->real` "ld" "ld" THEN
  FIBC_LD_TAC `w1:A->real` "ld1" "ld1" THEN
  USE_THEN "ld" (fun ldth -> USE_THEN "rw" (fun wth ->
    REWRITE_TAC[fibc_unfold FIBC_LEFT_CASIMIR_COMPLEX fibc_curves_complex
                  `w:A->real` fibc_ld ldth wth])) THEN
  USE_THEN "ld1" (fun ldth -> USE_THEN "rw1" (fun wth ->
    REWRITE_TAC[fibc_unfold FIBC_LEFT_CASIMIR_COMPLEX fibc_curves_complex
                  `w1:A->real` fibc_ld1 ldth wth])) THEN
  FIBC_COMBINE_TAC FIBC_COMBINATION_COMPLEX fibc_curves_complex
   (map (fun d -> FIBC_FLOW_TAC false d
                    (FIBC_DIR_TAC FIBC_CURVES_IN_GL_COMPLEX))
        fibc_curves_complex));;

let FIBC_CASIMIR_TRANSPORT_BAR = prove
 (`!(k:A ring) (M:fibc_ig->fibc_ig) (w:A->real) (w1:A->real)
    (q:fibc_ig->complex) x.
        (!x y. x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
               y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
               ==> M(ring_matrix_mul (infinite_adele_ring k) x y) =
                   ring_matrix_mul (infinite_adele_ring k) (M x) (M y)) /\
        w IN infinite_places k /\ w1 IN infinite_places k /\
        ~(w IN real_infinite_places k) /\
        ~(w1 IN real_infinite_places k) /\
        (!c. arch_inf_gl_incl_at k w c IN
             group_carrier(general_linear_group(infinite_adele_ring k))
             ==> M(arch_inf_gl_incl_at k w1 (ring_matrix_map cnj c)) =
                 arch_inf_gl_incl_at k w c) /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> arch_left_casimir k w1
              (\y. if y IN group_carrier
                            (general_linear_group(infinite_adele_ring k))
                   then q(M y) else Cx(&0)) x =
            arch_left_casimir_bar k w q (M x)`,
  let plain d = FIBC_FLOW_TAC false d (FIBC_DIR_CNJ_TAC (snd(dest_abs d)))
  and refl d =
    FIBC_FLOW_TAC true d
     (FIBC_DIR_CNJ_TAC (vsubst [`--t:real`,`t:real`] (snd(dest_abs d)))) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "mm" (el 0 ths) THEN ASSUME_TAC (el 1 ths) THEN
    ASSUME_TAC (el 2 ths) THEN LABEL_TAC "rw" (el 3 ths) THEN
    LABEL_TAC "rw1" (el 4 ths) THEN LABEL_TAC "tr" (el 5 ths) THEN
    ASSUME_TAC (el 6 ths)) THEN
  FIBC_LD_TAC `w:A->real` "ld" "ld" THEN
  FIBC_LD_TAC `w1:A->real` "ld1" "ld1" THEN
  USE_THEN "ld" (fun ldth -> USE_THEN "rw" (fun wth ->
    REWRITE_TAC[fibc_unfold FIBC_LEFT_CASIMIR_BAR_COMPLEX fibc_curves_complex
                  `w:A->real` fibc_ld ldth wth])) THEN
  USE_THEN "ld1" (fun ldth -> USE_THEN "rw1" (fun wth ->
    REWRITE_TAC[fibc_unfold FIBC_LEFT_CASIMIR_COMPLEX fibc_curves_complex
                  `w1:A->real` fibc_ld1 ldth wth])) THEN
  FIBC_COMBINE_TAC FIBC_COMBINATION_BAR fibc_curves_complex
   [plain fibc_mh; refl fibc_mih; plain fibc_me; refl fibc_mie;
    plain fibc_mf; refl fibc_mif]);;

(* ========================================================================= *)
(* The transport identity of the left Casimir operator (the hypothesis of    *)
(* FIBA_TABLE_MODULO_TRANSPORT): for every infinite place w and every        *)
(* element fa of the archimedean algebra of cbd_ktypes k there is an         *)
(* infinite place w' (the place of the embedding of w composed with sgi)     *)
(* such that the cut-off of (cut-off left Casimir at w of fa) o M is the     *)
(* cut-off left Casimir at w' of the cut-off of fa o M, M the transport by   *)
(* sgi. At the complex places where M carries the inclusion of the conjugate *)
(* matrix the operator at w' comes out as the conjugate left Casimir         *)
(* operator at w, which agrees with the left Casimir operator on the algebra *)
(* by ARCH_LEFT_CASIMIR_BAR_EQ_ALGEBRA (FLT/cbd_split_casimir.ml).           *)
(* ========================================================================= *)

let FIBC_CASIMIR_TRANSPORT = prove
 (`!(k:A ring) sg sgi (w:A->real) fa.
        number_field k /\ ring_automorphism k sg /\
        ring_automorphism k sgi /\
        (!x. x IN ring_carrier k ==> sgi(sg x) = x) /\
        w IN infinite_places k /\
        fa IN cbd_arch_algebra k (cbd_ktypes k)
        ==> ?w'. w' IN infinite_places k /\
                 (\x:fibc_ig.
                     if x IN group_carrier
                              (general_linear_group
                                (infinite_adele_ring k))
                     then if ring_matrix_map
                               (infinite_adele_transport (k,k) sgi)
                               x IN
                             group_carrier
                              (general_linear_group
                                (infinite_adele_ring k))
                          then arch_left_casimir k w fa
                                (ring_matrix_map
                                  (infinite_adele_transport (k,k)
                                     sgi) x)
                          else Cx(&0)
                     else Cx(&0)) =
                 (\x:fibc_ig.
                     if x IN group_carrier
                              (general_linear_group
                                (infinite_adele_ring k))
                     then arch_left_casimir k w'
                           (\y:fibc_ig.
                               if y IN group_carrier
                                        (general_linear_group
                                          (infinite_adele_ring k))
                               then fa(ring_matrix_map
                                        (infinite_adele_transport
                                           (k,k) sgi) y)
                               else Cx(&0)) x
                     else Cx(&0))`,
  let mtm =
   `ring_matrix_map (infinite_adele_transport (k:A ring,k) sgi)
    :fibc_ig->fibc_ig` in
  let inst lemma =
    MP_TAC(ISPECL
     [`k:A ring`; mtm; `w:A->real`; `w1:A->real`; `fa:fibc_ig->complex`;
      `x:fibc_ig`] lemma) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `sgi:A->A`; `w:A->real`]
    FIBC_TRANSPORT_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mm")
   (CONJUNCTS_THEN2 (LABEL_TAC "mg")
     (X_CHOOSE_THEN `w1:A->real`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "riff") (LABEL_TAC "cases")))))) THEN
  EXISTS_TAC `w1:A->real` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:fibc_ig` THEN
  ASM_CASES_TAC
   `(x:fibc_ig) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  USE_THEN "mg" (MP_TAC o SPEC `x:fibc_ig`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  USE_THEN "cases" (DISJ_CASES_THEN2 (LABEL_TAC "tr")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tr"))) THENL
   [ASM_CASES_TAC `(w:A->real) IN real_infinite_places k` THENL
     [SUBGOAL_THEN `(w1:A->real) IN real_infinite_places k` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      inst FIBC_CASIMIR_TRANSPORT_REAL THEN DISCH_THEN ACCEPT_TAC;
      SUBGOAL_THEN `~((w1:A->real) IN real_infinite_places k)`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      inst FIBC_CASIMIR_TRANSPORT_COMPLEX THEN DISCH_THEN ACCEPT_TAC];
    SUBGOAL_THEN `~((w1:A->real) IN real_infinite_places k)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    inst FIBC_CASIMIR_TRANSPORT_BAR THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC ARCH_LEFT_CASIMIR_BAR_EQ_ALGEBRA THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* FIB_CONJUGATE_TABLE: the conjugate of a cuspidal table                    *)
(* by a field automorphism is cuspidal, and the spherical clause and the     *)
(* Casimir clause pass to it. From FIBA_TABLE_MODULO_TRANSPORT of FLT/       *)
(* cbd_fib_conjugate.ml and the transport identity FIBC_CASIMIR_TRANSPORT.   *)
(* ========================================================================= *)

let FIB_CONJUGATE_TABLE = prove
 (`!(k:A ring) sg sgi xc N a b wt ac.
   number_field k /\ ring_automorphism k sg /\ ring_automorphism k sgi /\ (!x.
       x IN ring_carrier k ==> sgi(sg x) = x) /\
   hecke_character k xc /\ cbd_weight_type k wt IN (cbd_ktypes k) /\
   cbd_cuspidal k xc (cbd_ktypes k) ((N,a,b),cbd_weight_type k wt,ac)
   ==> cbd_cuspidal k
       (\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool).
       xc(adele_transport (k,k) sg u)) (cbd_ktypes k) ((N,(\P. a(IMAGE sg
       P)),(\P. b(IMAGE sg P))),cbd_weight_type k wt,(\fa.
       ac(\x:((A->complex)->complex)^2^2. if x IN
       group_carrier(general_linear_group(infinite_adele_ring k)) then
       fa(ring_matrix_map (infinite_adele_transport (k,k) sgi) x) else
       Cx(&0)))) /\
       (cbd_table_spherical k (cbd_ktypes k) ((N,a,b),cbd_weight_type k wt,ac)
        ==> cbd_table_spherical k (cbd_ktypes k) ((N,(\P. a(IMAGE sg P)),(\P.
            b(IMAGE sg P))),cbd_weight_type k wt,(\fa.
            ac(\x:((A->complex)->complex)^2^2. if x IN
            group_carrier(general_linear_group(infinite_adele_ring k)) then
            fa(ring_matrix_map (infinite_adele_transport (k,k) sgi) x) else
            Cx(&0))))) /\
       (!lam. cbd_table_casimir k (cbd_ktypes k) ((N,a,b),cbd_weight_type k
           wt,ac) lam
              ==> cbd_table_casimir k (cbd_ktypes k) ((N,(\P. a(IMAGE sg
                  P)),(\P. b(IMAGE sg P))),cbd_weight_type k wt,(\fa.
                  ac(\x:((A->complex)->complex)^2^2. if x IN
                  group_carrier(general_linear_group(infinite_adele_ring k))
                  then fa(ring_matrix_map (infinite_adele_transport (k,k) sgi)
                  x) else Cx(&0)))) lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FIBA_TABLE_MODULO_TRANSPORT THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC [`w:A->real`; `fa:fibc_ig->complex`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `sg:A->A`; `sgi:A->A`; `w:A->real`; `fa:fibc_ig->complex`]
   FIBC_CASIMIR_TRANSPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* End of the file: the type abbreviation of this file is removed, the       *)
(* interface and the flag of the type inventions are restored.               *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "fibc_ig";;

the_interface := cbd_fib_table_saved_interface;;
type_invention_error := cbd_fib_table_saved_tie;;
