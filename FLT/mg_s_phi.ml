(* ========================================================================= *)
(* The map PHI of a form with a character on a torus set, and the two torus  *)
(* sets of pairs of lines.                                                   *)
(*                                                                           *)
(* A torus set (mgs_torus_set m xs a x0 of FLT/mg_s_defs.ml) is a            *)
(* finite set xs with a transitive action a of GL2(Z/m) and a base point x0  *)
(* whose stabilizer is the group of the diagonal matrices. For a function f  *)
(* on the upper half-plane that transforms under Gamma_0(n m^2) in weight k  *)
(* with a character c modulo n (m prime to n), mgs_phi m n k c xs a x0 f z   *)
(* is the function on xs with the value c(s22) (f' |_k s^-1)(z) at the point *)
(* (s mod m) x0, s in Gamma_0(n), where f'(z) = f(z / m). The definition     *)
(* chooses s; here it is shown that the choice does not matter and the laws  *)
(* of PHI are proved.                                                        *)
(*                                                                           *)
(* Main results:                                                             *)
(*   MG_S_PHI_VALUE        PHI(z)((s mod m) x0) = c(s22) (f' | s^-1)(z) for  *)
(*                         every s in Gamma_0(n).                            *)
(*   MG_S_PHI_EQUIVARIANT  PHI(s z)(x) = j(s,z)^k c(s22) PHI(z)(s^-1 x).     *)
(*   MG_S_PHI_PRODUCT      the PHI of a product f es, where es(z / m)        *)
(*                         transforms under Gamma_0(n) with a character, is  *)
(*                         es(z / m) times the PHI of f.                     *)
(*   MG_S_PAIRS_TORUS      the ordered pairs of distinct lines of F_q^2, q a *)
(*                         prime, with the base point (line of e1, line of   *)
(*                         e2), are a torus set for GL2(F_q).                *)
(*   MG_S_PRODUCT_TORUS    for a finite set of primes the product of these   *)
(*                         sets is a torus set for GL2(Z/m), m the product   *)
(*                         of the primes (Chinese remainder theorem).        *)
(*   MG_S_PHI_FACTOR       for a form over the product: the partial          *)
(*                         functions of PHI in the coordinate q lie in every *)
(*                         GL2(F_q)-submodule that holds the values of the   *)
(*                         PHI of the same form at the one prime q.          *)
(*                                                                           *)
(* Method. Everything follows from three facts: the slash is a right action  *)
(* of the integer matrices of positive determinant (MODULAR_SLASH_MUL of     *)
(* Modular/modular_forms.ml); for u in Gamma_0(n) with m | u12 and m | u21   *)
(* the matrix with the rows (u11, u12 / m), (m u21, u22) lies in             *)
(* Gamma_0(n m^2) and has the automorphy factor of u at z / m, so that f'    *)
(* transforms under such u with c(u22) (MGSP_DILATE_SLASH); and              *)
(* g |-> c(g22) is multiplicative on Gamma_0(n) with c(g11) c(g22) = 1       *)
(* (MGSP_CHI). Gamma_0(n) acts transitively on a torus set because the       *)
(* reduction SL2(Z) -> SL2(Z/m) is onto with a lift in Gamma_0(n)            *)
(* (MGSP_SL_LIFT, by INT_DET2_LIFT of Library/sl2z.ml) and GL2 = SL2 times   *)
(* the diagonal matrices.                                                    *)
(*                                                                           *)
(* The needs lines below are the files that this file needs, in the order    *)
(* of a fresh load. The calls of prioritize between them are chosen so that  *)
(* in a fresh load every file starts under the order of the numeral          *)
(* priorities under which a fresh load of the first of the following lines   *)
(* that reads it starts it (the complex numbers last where that load has     *)
(* none yet): FLT/jonehyp.ml, mfnotions.ml, ltcond.ml,                       *)
(* mf_modular_bridge.ml, galrepcond.ml, mf_periods.ml, mf_heckemaxthree.ml,  *)
(* ml_aut_shapiro.ml, ml_aut_modular_defs.ml, gl2_projective_line.ml,        *)
(* Modular/newform_basis.ml, Modular/subgroup_forms.ml, Library/sl2z.ml.     *)
(* type_invention_error is off for the needs lines and on for the text of    *)
(* this file, which is read under prioritize_num; the interface and the flag *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 41 of the 42 theorems of this file are kept.  *)

let mg_s_phi_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
type_invention_error := false;;
needs "FLT/ltcond.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "Library/sl2z.ml";;
type_invention_error := false;;
needs "Multivariate/mellin.ml";;
type_invention_error := false;;
needs "Modular/subgroup_forms.ml";;
type_invention_error := false;;
needs "FLT/mf_modular_bridge.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckemaxthree.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/cohlevel.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_modular_defs.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/dsresidualrep.ml";;
type_invention_error := false;;
needs "FLT/gl2_projective_line.ml";;
type_invention_error := false;;
needs "Modular/newform_basis.ml";;
type_invention_error := false;;
needs "FLT/mf_periods.ml";;
type_invention_error := false;;
needs "FLT/mg_s_defs.ml";;
type_invention_error := mg_s_phi_saved_tie;;

let mg_s_phi_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. Reduction modulo m of integer matrices, and characters on Gamma_0(n).  *)
(* ========================================================================= *)

(* Reduction modulo m is a homomorphism of SL2(Z) into GL2(Z/m).             *)
let MGSP_RED = prove
 (`!m. (!s:int^2^2.
          s IN group_carrier(special_linear_group integer_ring)
          ==> ring_matrix_map (ring_of_int (integer_mod_ring m)) s IN
              group_carrier(general_linear_group(integer_mod_ring m))) /\
       (!s t:int^2^2.
          s IN group_carrier(special_linear_group integer_ring) /\
          t IN group_carrier(special_linear_group integer_ring)
          ==> ring_matrix_map (ring_of_int (integer_mod_ring m))
               (group_mul (special_linear_group integer_ring) s t) =
              group_mul (general_linear_group(integer_mod_ring m))
               (ring_matrix_map (ring_of_int (integer_mod_ring m)) s)
               (ring_matrix_map (ring_of_int (integer_mod_ring m)) t)) /\
       (!s:int^2^2.
          s IN group_carrier(special_linear_group integer_ring)
          ==> ring_matrix_map (ring_of_int (integer_mod_ring m))
               (group_inv (special_linear_group integer_ring) s) =
              group_inv (general_linear_group(integer_mod_ring m))
               (ring_matrix_map (ring_of_int (integer_mod_ring m)) s))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`m:num`;
    `group_carrier(special_linear_group integer_ring):int^2^2->bool`]
    MLSHAP_RED_HOMOMORPHISM) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

(* The off-diagonal entries of the reduction vanish iff m divides them.      *)
let MGSP_RED_OFFDIAGONAL = prove
 (`!m (s:int^2^2).
        ((ring_matrix_map (ring_of_int (integer_mod_ring m)) s:int^2^2)$1$2 =
         ring_0 (integer_mod_ring m) <=> &m divides s$1$2) /\
        ((ring_matrix_map (ring_of_int (integer_mod_ring m)) s:int^2^2)$2$1 =
         ring_0 (integer_mod_ring m) <=> &m divides s$2$1)`,
  SIMP_TAC[ring_matrix_map; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[RING_OF_INT_EQ_0; INTEGER_MOD_RING_CHAR]);;

(* Division by a positive integer maps the upper half-plane to itself.       *)
let MGSP_DIV_IN_UPPER_HALFPLANE = prove
 (`!m z. ~(m = 0) /\ z IN upper_halfplane
         ==> z / Cx(&m) IN upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; GSYM IN_UPPER_HALFPLANE]);;

(* A Dirichlet character c modulo n0, read at the lower right entry of the   *)
(* elements of Gamma_0(n), n0 | n: it is multiplicative, its values at the   *)
(* two diagonal entries are inverse to each other, and a function c2 that    *)
(* agrees with c on the numbers prime to n has the same values there.        *)
let MGSP_CHI = prove
 (`!n n0 c c2.
        ~(n = 0) /\ n0 divides n /\ dirichlet_character n0 c /\
        (!j. coprime(j,n) ==> c2 j = c j)
        ==> (!u v. u IN congruence_subgroup_0 n /\
                   v IN congruence_subgroup_0 n
                   ==> c(num_of_int((group_mul modular_group u v)$2$2
                                    rem &n0)) =
                       c(num_of_int(u$2$2 rem &n0)) *
                       c(num_of_int(v$2$2 rem &n0))) /\
            (!u. u IN congruence_subgroup_0 n
                 ==> c(num_of_int(u$1$1 rem &n0)) *
                     c(num_of_int(u$2$2 rem &n0)) = Cx(&1)) /\
            (!u. u IN congruence_subgroup_0 n
                 ==> c2(num_of_int(u$2$2 rem &n)) =
                     c(num_of_int(u$2$2 rem &n0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n0 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN congruence_subgroup_0 n ==> u IN congruence_subgroup_0 n0`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_SUBSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:int^2^2`; `v:int^2^2`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n0:num`; `u:int^2^2`; `v:int^2^2`]
      CONGRUENCE_SUBGROUP_0_MUL_DIAGONAL) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `u:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n0:num`; `c:num->complex`; `(u:int^2^2)$1$1`;
                  `(u:int^2^2)$2$2`] DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL)
    THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`n0:num`; `c:num->complex`;
                  `(u:int^2^2)$1$1 * (u:int^2^2)$2$2`; `1`]
      DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
    ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_DIAGONAL] THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1];
    X_GEN_TAC `u:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_NUM_OF_INT_REM THEN
    ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_COPRIME]]);;

(* ========================================================================= *)
(* 2. The dilated function f'(z) = f(z / m) under the elements of Gamma_0(n) *)
(* that are diagonal modulo m. Here chi is any function of the lower right   *)
(* entry with which f transforms under Gamma_0(n m^2).                       *)
(* ========================================================================= *)

let MGSP_DILATE_SLASH = prove
 (`!m n k (chi:int->complex) f a1 b1 c1 d1 t.
        ~(m = 0) /\ coprime(m,n) /\
        (!y w. y IN congruence_subgroup_0 (n * m EXP 2) /\
               w IN upper_halfplane
               ==> modular_slash k y f w = chi(y$2$2) * f w) /\
        ring_mat2 a1 b1 c1 d1 IN congruence_subgroup_0 n /\
        &m divides b1 /\ &m divides c1 /\ t IN upper_halfplane
        ==> modular_slash k (ring_mat2 a1 b1 c1 d1) (\w. f(w / Cx(&m))) t =
            chi d1 * f(t / Cx(&m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cop")
   (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "det") (LABEL_TAC "nc"))
     (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mc")
        ASSUME_TAC)))))) THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `t / Cx(&m) IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC MGSP_DIV_IN_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "law" (MP_TAC o SPECL
   [`ring_mat2 a1 b2 (&m * c1) d1:int^2^2`; `t / Cx(&m)`]) THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "det" MP_TAC THEN CONV_TAC INT_RING;
      REWRITE_TAC[EXP_2; GSYM INT_OF_NUM_MUL] THEN
      USE_THEN "cop" (MP_TAC o REWRITE_RULE[num_coprime]) THEN
      USE_THEN "nc" MP_TAC THEN USE_THEN "mc" MP_TAC THEN
      CONV_TAC INTEGER_RULE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `~(Cx(&m) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(real_of_int c1) * t + Cx(real_of_int d1) = Cx(&0))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`ring_mat2 a1 (&m * b2) c1 d1:int^2^2`; `t:complex`]
      AUTOMORPHY_FACTOR_NONZERO_MODULAR) THEN
    ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; AUTOMORPHY_FACTOR_MAT2];
    ALL_TAC] THEN
  REWRITE_TAC[modular_slash; FRACTIONAL_LINEAR_MAT2;
              AUTOMORPHY_FACTOR_MAT2] THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
  BINOP_TAC THENL [AP_TERM_TAC; AP_THM_TAC THEN AP_TERM_TAC] THEN
  UNDISCH_TAC `~(Cx(&m) = Cx(&0))` THEN
  UNDISCH_TAC `~(Cx(real_of_int c1) * t + Cx(real_of_int d1) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* 3. Gamma_0(n) acts transitively on a torus set modulo m, m prime to n.    *)
(* ========================================================================= *)

(* A matrix of determinant 1 over Z/m is the reduction of an element of      *)
(* Gamma_0(n) (Chinese remainder theorem and INT_DET2_LIFT).                 *)
let MGSP_SL_LIFT = prove
 (`!m n (gg:int^2^2).
        ~(m = 0) /\ coprime(m,n) /\
        ring_matrix (integer_mod_ring m) gg /\
        ring_matrix_det (integer_mod_ring m) gg = ring_1 (integer_mod_ring m)
        ==> ?s. s IN congruence_subgroup_0 n /\
                ring_matrix_map (ring_of_int (integer_mod_ring m)) s = gg`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `c1:int`; `d1:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cop")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN `(a1 * d1 - b1 * c1 == &1) (mod (&m:int))`
  (LABEL_TAC "det") THENL
   [MP_TAC(SPECL [`m:num`; `a1:int`; `b1:int`; `c1:int`; `d1:int`]
      IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2) THEN
    ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a1 rem &m = a1 /\ b1 rem &m = b1 /\ c1 rem &m = c1 /\ d1 rem &m = d1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
    UNDISCH_TAC
     `ring_matrix (integer_mod_ring m) (ring_mat2 a1 b1 c1 d1:int^2^2)` THEN
    REWRITE_TAC[RING_MATRIX_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&m:int,&n)` ASSUME_TAC THENL
   [USE_THEN "cop" (ACCEPT_TAC o REWRITE_RULE[num_coprime]); ALL_TAC] THEN
  MP_TAC(SPECL [`&m:int`; `&n:int`; `a1:int`; `&1:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  MP_TAC(SPECL [`&m:int`; `&n:int`; `b1:int`; `&0:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  MP_TAC(SPECL [`&m:int`; `&n:int`; `c1:int`; `&0:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  MP_TAC(SPECL [`&m:int`; `&n:int`; `d1:int`; `&1:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "dm") (LABEL_TAC "dn"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "cm") (LABEL_TAC "cn"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "bm") (LABEL_TAC "bn"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "am") (LABEL_TAC "an"))) THEN
  MP_TAC(SPECL [`&m * &n:int`; `a2:int`; `b2:int`; `c2:int`; `d2:int`]
    INT_DET2_LIFT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC INT_CONG_CHINESE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY (fun l -> USE_THEN l MP_TAC)
        ["det"; "am"; "bm"; "cm"; "dm"] THEN
      CONV_TAC INTEGER_RULE;
      MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["an"; "bn"; "cn"; "dn"] THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a3:int` (X_CHOOSE_THEN `b3:int`
   (X_CHOOSE_THEN `c3:int` (X_CHOOSE_THEN `d3:int`
     (CONJUNCTS_THEN2 (LABEL_TAC "a3") (CONJUNCTS_THEN2 (LABEL_TAC "b3")
       (CONJUNCTS_THEN2 (LABEL_TAC "c3") (CONJUNCTS_THEN2 (LABEL_TAC "d3")
         ASSUME_TAC)))))))) THEN
  EXISTS_TAC `ring_mat2 a3 b3 c3 d3:int^2^2` THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MATRIX_MAP_MAT2;
                  INTEGER_MOD_RING_OF_INT; RING_MAT2_EQ] THEN
  CONJ_TAC THENL
   [USE_THEN "c3" MP_TAC THEN USE_THEN "cn" MP_TAC THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_REM_EQ_CONG THEN
  ASM_REWRITE_TAC[] THENL
   [USE_THEN "a3" MP_TAC THEN USE_THEN "am" MP_TAC;
    USE_THEN "b3" MP_TAC THEN USE_THEN "bm" MP_TAC;
    USE_THEN "c3" MP_TAC THEN USE_THEN "cm" MP_TAC;
    USE_THEN "d3" MP_TAC THEN USE_THEN "dm" MP_TAC] THEN
  CONV_TAC INTEGER_RULE);;

(* Every point of a torus set is (s mod m) x0 for some s in Gamma_0(n): the  *)
(* point is gg x0 with gg in GL2(Z/m), the matrix gg diag(1 / det gg, 1) has *)
(* determinant 1 and moves x0 to the same point, and it lifts.               *)
let MGSP_TRANSITIVE = prove
 (`!m n (xs:P->bool) a x0 x.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ coprime(m,n) /\ x IN xs
        ==> ?s. s IN congruence_subgroup_0 n /\
                a (ring_matrix_map (ring_of_int (integer_mod_ring m)) s) x0 =
                x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_torus_set] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "act")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "trans")
       (LABEL_TAC "stab")))))
   STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "trans" (MP_TAC o SPEC `x:P`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  ABBREV_TAC `dt = ring_matrix_det (integer_mod_ring m) (gg:int^2^2)` THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring m) (gg:int^2^2) /\
    ring_unit (integer_mod_ring m) dt`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dt" THEN
    UNDISCH_TAC
     `(gg:int^2^2) IN
      group_carrier(general_linear_group (integer_mod_ring m))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (integer_mod_ring m) dt IN ring_carrier (integer_mod_ring m)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC
   `td = cuspidal_diag_elem m (ring_inv (integer_mod_ring m) dt)` THEN
  SUBGOAL_THEN
   `(td:int^2^2) IN group_carrier(general_linear_group (integer_mod_ring m))`
  ASSUME_TAC THENL
   [EXPAND_TAC "td" THEN MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN
    ASM_SIMP_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:int^2^2->P->P) td x0 = x0` ASSUME_TAC THENL
   [REMOVE_THEN "stab" (MP_TAC o SPEC `td:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "td" THEN
    REWRITE_TAC[cuspidal_diag_elem; RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring m) (td:int^2^2) /\
    ring_matrix_det (integer_mod_ring m) td =
    ring_inv (integer_mod_ring m) dt`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `(td:int^2^2) IN
        group_carrier(general_linear_group (integer_mod_ring m))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      EXPAND_TAC "td" THEN REWRITE_TAC[cuspidal_diag_elem] THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
                   RING_MUL_LZERO; RING_SUB_RZERO]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`m:num`; `n:num`;
    `ring_matrix_mul (integer_mod_ring m) (gg:int^2^2) (td:int^2^2)`]
   MGSP_SL_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MUL_RINV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:int^2^2` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "act" (MP_TAC o SPECL [`gg:int^2^2`; `td:int^2^2`; `x0:P`] o
    CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[group_action]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

(* So the element chosen by mgs_lift lies in Gamma_0(n) and moves the base   *)
(* point to the given point.                                                 *)
let MGSP_LIFT = prove
 (`!m n (xs:P->bool) a x0 x.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ coprime(m,n) /\ x IN xs
        ==> mgs_lift m n a x0 x IN congruence_subgroup_0 n /\
            a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                 (mgs_lift m n a x0 x)) x0 = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[mgs_lift] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC MGSP_TRANSITIVE THEN
  EXISTS_TAC `xs:P->bool` THEN ASM_REWRITE_TAC[]);;

(* The modular group acts on a torus set through the reduction modulo m;     *)
(* the stabilizer of the base point is the set of the elements with both     *)
(* off-diagonal entries divisible by m.                                      *)
let MGSP_RED_ACTION = prove
 (`!m (xs:P->bool) a x0.
        mgs_torus_set m xs a x0
        ==> (!s x. s IN group_carrier modular_group /\ x IN xs
                   ==> a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                            s) x IN xs) /\
            (!s t x. s IN group_carrier modular_group /\
                     t IN group_carrier modular_group /\ x IN xs
                     ==> a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                              (group_mul modular_group s t)) x =
                         a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                              s)
                           (a (ring_matrix_map
                                (ring_of_int (integer_mod_ring m)) t) x)) /\
            (!s x. s IN group_carrier modular_group /\ x IN xs
                   ==> a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                            (group_inv modular_group s))
                         (a (ring_matrix_map
                              (ring_of_int (integer_mod_ring m)) s) x) = x /\
                       a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                            s)
                         (a (ring_matrix_map
                              (ring_of_int (integer_mod_ring m))
                              (group_inv modular_group s)) x) = x) /\
            (!u. u IN group_carrier modular_group
                 ==> (a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                           u) x0 = x0 <=>
                      &m divides u$1$2 /\ &m divides u$2$1)) /\
            x0 IN xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_torus_set] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "act")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "trans")
     (LABEL_TAC "stab"))))) THEN
  MP_TAC(SPEC `m:num` MGSP_RED) THEN REWRITE_TAC[GSYM modular_group] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rin")
   (CONJUNCTS_THEN2 (LABEL_TAC "rmul") (LABEL_TAC "rinv"))) THEN
  USE_THEN "act" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "rmul" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "rinv" (fun th -> ASM_SIMP_TAC[th]) THENL
     [MATCH_MP_TAC GROUP_ACTION_LINV; MATCH_MP_TAC GROUP_ACTION_RINV] THEN
    EXISTS_TAC `xs:P->bool` THEN ASM_SMT_TAC[];
    X_GEN_TAC `u:int^2^2` THEN DISCH_TAC THEN
    REMOVE_THEN "stab" (MP_TAC o SPEC
     `ring_matrix_map (ring_of_int (integer_mod_ring m)) (u:int^2^2):int^2^2`)
    THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MGSP_RED_OFFDIAGONAL]]);;

(* The slash by the inverse of r u, when the function transforms under the   *)
(* inverse of u with a constant.                                             *)
let MGSP_SLASH_COSET = prove
 (`!k (fd:complex->complex) (cu:complex) r u z.
        r IN group_carrier modular_group /\
        u IN group_carrier modular_group /\ z IN upper_halfplane /\
        (!t. t IN upper_halfplane
             ==> modular_slash k (group_inv modular_group u) fd t =
                 cu * fd t)
        ==> modular_slash k
              (group_inv modular_group (group_mul modular_group r u)) fd z =
            cu * modular_slash k (group_inv modular_group r) fd z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV_MUL] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_MUL_MODULAR; GROUP_INV] THEN
  TRANS_TAC EQ_TRANS
   `modular_slash k (group_inv modular_group r)
                  (\t. cu * (fd:complex->complex) t) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_SIMP_TAC[GROUP_INV];
    REWRITE_TAC[MODULAR_SLASH_CMUL]]);;

(* ========================================================================= *)
(* 4. The value of PHI. The character enters through a function chi of the   *)
(* lower right entry that is multiplicative on Gamma_0(n), has               *)
(* chi(u11) chi(u22) = 1 there, and gives the factor of the definition.      *)
(* ========================================================================= *)

let MGSP_PHI_VALUE_CHI = prove
 (`!m n k (c2:num->complex) (chi:int->complex) (xs:P->bool) a x0 f s z.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ coprime(m,n) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t = chi(y$2$2) * f t) /\
        (!u v. u IN congruence_subgroup_0 n /\ v IN congruence_subgroup_0 n
               ==> chi((group_mul modular_group u v)$2$2) =
                   chi(u$2$2) * chi(v$2$2)) /\
        (!u. u IN congruence_subgroup_0 n
             ==> chi(u$1$1) * chi(u$2$2) = Cx(&1)) /\
        (!u. u IN congruence_subgroup_0 n
             ==> c2(num_of_int(u$2$2 rem &n)) = chi(u$2$2)) /\
        s IN congruence_subgroup_0 n /\ z IN upper_halfplane
        ==> mgs_phi m n k c2 xs a x0 f z
              (a (ring_matrix_map (ring_of_int (integer_mod_ring m)) s) x0) =
            chi(s$2$2) *
            modular_slash k (group_inv modular_group s)
                          (\t. f(t / Cx(&m))) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cop") (CONJUNCTS_THEN2 (LABEL_TAC "law")
    (CONJUNCTS_THEN2 (LABEL_TAC "ch1") (CONJUNCTS_THEN2 (LABEL_TAC "ch2")
     (CONJUNCTS_THEN2 (LABEL_TAC "ch3")
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN
   `!v. v IN congruence_subgroup_0 n ==> v IN group_carrier modular_group`
  (LABEL_TAC "g0") THENL [SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [USE_THEN "g0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MGSP_RED_ACTION) THEN
  ANTS_TAC THENL [USE_THEN "tor" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cl") (CONJUNCTS_THEN2
   (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     (CONJUNCTS_THEN2 (LABEL_TAC "st") ASSUME_TAC)))) THEN
  ABBREV_TAC
   `x:P = (a:int^2^2->P->P)
            (ring_matrix_map (ring_of_int (integer_mod_ring m))
              (s:int^2^2)) x0` THEN
  SUBGOAL_THEN `(x:P) IN xs` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[mgs_phi; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM modular_group] THEN
  MP_TAC(ISPECL [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `x:P`] MGSP_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `r = mgs_lift m n (a:int^2^2->P->P) x0 x` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rx")) THEN
  SUBGOAL_THEN `(r:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [USE_THEN "g0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul modular_group r
      (group_mul modular_group (group_inv modular_group r) s) = (s:int^2^2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul modular_group (group_inv modular_group r) (s:int^2^2) IN
    congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:int^2^2->P->P)
      (ring_matrix_map (ring_of_int (integer_mod_ring m))
        (group_mul modular_group (group_inv modular_group r) (s:int^2^2)))
      x0 = x0`
  ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL
     [`group_inv modular_group (r:int^2^2)`; `s:int^2^2`; `x0:P`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "rx" (SUBST1_TAC o SYM) THEN
    USE_THEN "inv" (MP_TAC o SPECL [`r:int^2^2`; `x0:P`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = group_mul modular_group (group_inv modular_group r) (s:int^2^2)` THEN
  SUBGOAL_THEN `(u:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [USE_THEN "g0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&m divides (u:int^2^2)$1$2 /\ &m divides u$2$1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "st" (MP_TAC o SPEC `u:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv modular_group (u:int^2^2) IN congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> concl th = `group_mul modular_group r u = (s:int^2^2)`)) THEN
  MP_TAC(ISPECL
   [`k:int`; `\t:complex. (f:complex->complex)(t / Cx(&m))`;
    `(chi:int->complex)((u:int^2^2)$1$1)`; `r:int^2^2`; `u:int^2^2`;
    `z:complex`] MGSP_SLASH_COSET) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `k:int`; `chi:int->complex`; `f:complex->complex`;
      `(group_inv modular_group (u:int^2^2))$1$1`;
      `(group_inv modular_group (u:int^2^2))$1$2`;
      `(group_inv modular_group (u:int^2^2))$2$1`;
      `(group_inv modular_group (u:int^2^2))$2$2`; `t:complex`]
     MGSP_DILATE_SLASH) THEN
    REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MODULAR_GROUP_INV_COMPONENT; INT_DIVIDES_RNEG];
      ASM_SIMP_TAC[MODULAR_GROUP_INV_COMPONENT]];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ch1" (MP_TAC o SPECL [`r:int^2^2`; `u:int^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ch3" (MP_TAC o SPEC `r:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ch2" (MP_TAC o SPEC `u:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC COMPLEX_RING);;

(* The value of PHI for a character c modulo a divisor n0 of n, the factor   *)
(* of the definition being read with any function c2 that agrees with c on   *)
(* the numbers prime to n.                                                   *)
let MGSP_PHI_VALUE_GEN = prove
 (`!m n n0 k c c2 (xs:P->bool) a x0 f s z.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        n0 divides n /\ dirichlet_character n0 c /\
        (!j. coprime(j,n) ==> c2 j = c j) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n0)) * f t) /\
        s IN congruence_subgroup_0 n /\ z IN upper_halfplane
        ==> mgs_phi m n k c2 xs a x0 f z
              (a (ring_matrix_map (ring_of_int (integer_mod_ring m)) s) x0) =
            c(num_of_int(s$2$2 rem &n0)) *
            modular_slash k (group_inv modular_group s)
                          (\t. f(t / Cx(&m))) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `k:int`; `c2:num->complex`;
    `\y:int. (c:num->complex)(num_of_int(y rem &n0))`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`; `s:int^2^2`;
    `z:complex`] MGSP_PHI_VALUE_CHI) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MGSP_CHI THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 5. The transformation law of PHI under Gamma_0(n).                        *)
(* ========================================================================= *)

let MGSP_PHI_EQUIVARIANT_GEN = prove
 (`!m n n0 k c c2 (xs:P->bool) a x0 f s z x.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        n0 divides n /\ dirichlet_character n0 c /\
        (!j. coprime(j,n) ==> c2 j = c j) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n0)) * f t) /\
        s IN congruence_subgroup_0 n /\ z IN upper_halfplane /\ x IN xs
        ==> mgs_phi m n k c2 xs a x0 f (fractional_linear s z) x =
            complex_zpow (automorphy_factor s z) k *
            c(num_of_int(s$2$2 rem &n0)) *
            mgs_phi m n k c2 xs a x0 f z
              (a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                   (group_inv modular_group s)) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cop")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c2") (CONJUNCTS_THEN2 (LABEL_TAC "law")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN
   `!v w. v IN congruence_subgroup_0 n /\ w IN upper_halfplane
          ==> mgs_phi m n k c2 (xs:P->bool) a x0 f w
                (a (ring_matrix_map (ring_of_int (integer_mod_ring m)) v)
                   x0) =
              c(num_of_int(v$2$2 rem &n0)) *
              modular_slash k (group_inv modular_group v)
                            (\t. f(t / Cx(&m))) w`
  (LABEL_TAC "val") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MGSP_PHI_VALUE_GEN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `n0:num`; `c:num->complex`; `c2:num->complex`]
    MGSP_CHI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ch1")
   (CONJUNCTS_THEN2 (LABEL_TAC "ch2") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MGSP_RED_ACTION) THEN
  ANTS_TAC THENL [USE_THEN "tor" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `x:P`] MGSP_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier modular_group /\
    (r:int^2^2) IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv modular_group (s:int^2^2) IN congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul modular_group (group_inv modular_group s) (r:int^2^2) IN
    congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear s z IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "mul" (MP_TAC o SPECL
   [`group_inv modular_group (s:int^2^2)`; `r:int^2^2`; `x0:P`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "val" (MP_TAC o SPECL [`r:int^2^2`; `fractional_linear s z`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "val" (MP_TAC o SPECL
   [`group_mul modular_group (group_inv modular_group s) (r:int^2^2)`;
    `z:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `group_inv modular_group
      (group_mul modular_group (group_inv modular_group s) r) =
    group_mul modular_group (group_inv modular_group r) (s:int^2^2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `group_inv modular_group (r:int^2^2)`; `s:int^2^2`;
    `\t:complex. (f:complex->complex)(t / Cx(&m))`; `z:complex`]
   MODULAR_SLASH_MUL_MODULAR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
   [MODULAR_SLASH] THEN
  USE_THEN "ch1" (MP_TAC o SPECL
   [`group_inv modular_group (s:int^2^2)`; `r:int^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC `s:int^2^2` MODULAR_GROUP_INV_COMPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ch2" (MP_TAC o SPEC `s:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(complex_zpow (automorphy_factor s z) k = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_ZPOW_EQ_0] THEN
    MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN
    MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO_MODULAR THEN ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_FIELD]);;

let MG_S_PHI_EQUIVARIANT = prove
 (`!m n k c (xs:P->bool) a x0 f s z x.
     mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
       dirichlet_character n c /\
     (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\ t IN upper_halfplane
       ==> modular_slash k y f t = c(num_of_int(y$2$2 rem &(n))) * f t) /\
     s IN congruence_subgroup_0 n /\ z IN upper_halfplane /\ x IN xs
     ==> mgs_phi m n k c xs a x0 f (fractional_linear s z) x =
         complex_zpow (automorphy_factor s z) k *
         c(num_of_int(s$2$2 rem &n)) *
         mgs_phi m n k c xs a x0 f z (a (ring_matrix_map (ring_of_int
           (integer_mod_ring m)) (group_inv (special_linear_group integer_ring)
           s)) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM modular_group] THEN
  MATCH_MP_TAC MGSP_PHI_EQUIVARIANT_GEN THEN
  ASM_REWRITE_TAC[DIVIDES_REFL]);;

(* ========================================================================= *)
(* 6. The PHI of a product.                                                  *)
(* ========================================================================= *)

let MG_S_PHI_PRODUCT = prove
 (`!m n k1 k2 c1 c2 (xs:P->bool) a x0 f es z x.
     mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
       dirichlet_character n c1 /\ dirichlet_character n c2 /\
     (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\ t IN upper_halfplane
       ==> modular_slash k1 y f t = c1(num_of_int(y$2$2 rem &(n))) * f t) /\
     (!y t. y IN congruence_subgroup_0 n /\ t IN upper_halfplane
            ==> modular_slash k2 y (\r. es(r / Cx(&m))) t =
                c2(num_of_int(y$2$2 rem &n)) * es(t / Cx(&m))) /\
     z IN upper_halfplane /\ x IN xs
     ==> mgs_phi m n (k1 + k2) (\j. c1 j * c2 j) xs a x0 (\t. f t * es t) z x =
         es(z / Cx(&m)) * mgs_phi m n k1 c1 xs a x0 f z x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cop")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "es")
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))))) THEN
  REWRITE_TAC[mgs_phi; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM modular_group] THEN
  MP_TAC(ISPECL [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `x:P`] MGSP_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `rl = mgs_lift m n (a:int^2^2->P->P) x0 x` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(rl:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv modular_group (rl:int^2^2) IN congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k1:int`; `k2:int`; `group_inv modular_group (rl:int^2^2)`;
    `\t:complex. (f:complex->complex)(t / Cx(&m))`;
    `\t:complex. (es:complex->complex)(t / Cx(&m))`; `z:complex`]
   MODULAR_SLASH_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO_MODULAR THEN
    ASM_SIMP_TAC[GROUP_INV];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REMOVE_THEN "es" (MP_TAC o SPECL
   [`group_inv modular_group (rl:int^2^2)`; `z:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`n:num`; `n:num`; `c2:num->complex`; `c2:num->complex`]
    MGSP_CHI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `rl:int^2^2` o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `rl:int^2^2` MODULAR_GROUP_INV_COMPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* 7. The ordered pairs of distinct lines modulo a prime q are a torus set.  *)
(* ========================================================================= *)

(* The product of a matrix with diag(u,1): two of its entries.               *)
let MGSP_MUL_DIAG = prove
 (`!(r:A ring) (s:A^2^2) u.
        ring_matrix r s /\ u IN ring_carrier r
        ==> (ring_matrix_mul r s
               (ring_mat2 u (ring_0 r) (ring_0 r) (ring_1 r)):A^2^2)$1$2 =
            s$1$2 /\
            (ring_matrix_mul r s
               (ring_mat2 u (ring_0 r) (ring_0 r) (ring_1 r)):A^2^2)$2$1 =
            ring_mul r (s$2$1) u`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_COMPONENT;
               RING_MUL_RZERO; RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_MUL]);;

(* The matrix diag(u,1), u a unit, fixes the base point.                     *)
let MGSP_PAIRS_DIAG_FIX = prove
 (`!q u. prime q /\ ring_unit (integer_mod_ring q) u
         ==> mgs_pairs_act q (cuspidal_diag_elem q u) (ml_line_pairs_base q) =
             ml_line_pairs_base q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mgs_pairs_act] THEN
  MP_TAC(SPECL [`q:num`; `u:int`] MLSHAP_DIAG_LINES) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ml_line_pairs_base] THEN SIMP_TAC[]);;

(* GL2(F_q) acts on the pairs.                                               *)
let MGSP_PAIRS_ACTION = prove
 (`!q. group_action (general_linear_group (integer_mod_ring q))
                    (ml_line_pairs q) (mgs_pairs_act q)`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `integer_mod_ring q`;
    `general_linear_group(integer_mod_ring q):(int^2^2)group`;
    `\x:int^2^2. x`] MLSHAP_PAIRS_GROUP_ACTION) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_ID; mgs_pairs_act] THEN SIMP_TAC[]);;

(* The stabilizer of the base point in GL2(F_q) is the group of the diagonal *)
(* matrices: s diag(1 / det s, 1) has determinant 1, so it is the reduction  *)
(* of an element of SL2(Z), for which MLSHAP_PAIRS_FIX_EQ applies.           *)
let MGSP_PAIRS_STABILIZER = prove
 (`!q (s:int^2^2).
        prime q /\
        s IN group_carrier(general_linear_group (integer_mod_ring q))
        ==> (mgs_pairs_act q s (ml_line_pairs_base q) =
             ml_line_pairs_base q <=>
             s$1$2 = ring_0 (integer_mod_ring q) /\
             s$2$1 = ring_0 (integer_mod_ring q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring q) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring q) (s:int^2^2) /\
    ring_unit (integer_mod_ring q) (ring_matrix_det (integer_mod_ring q) s)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(s:int^2^2) IN
      group_carrier(general_linear_group (integer_mod_ring q))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = ring_inv (integer_mod_ring q)
          (ring_matrix_det (integer_mod_ring q) (s:int^2^2))` THEN
  SUBGOAL_THEN
   `ring_unit (integer_mod_ring q) u /\
    u IN ring_carrier (integer_mod_ring q) /\
    ~(u = ring_0 (integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "u" THEN MATCH_MP_TAC RING_UNIT_INV THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cuspidal_diag_elem q u IN
    group_carrier(general_linear_group (integer_mod_ring q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_pairs_act q
      (ring_matrix_mul (integer_mod_ring q) s (cuspidal_diag_elem q u))
      (ml_line_pairs_base q) =
    mgs_pairs_act q s (ml_line_pairs_base q)`
  (LABEL_TAC "acteq") THENL
   [MP_TAC(SPEC `q:num` MGSP_PAIRS_ACTION) THEN REWRITE_TAC[group_action] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`s:int^2^2`; `cuspidal_diag_elem q u`; `ml_line_pairs_base q`] o
     CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MLSHAP_PAIRS_BASE_IN]; ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MGSP_PAIRS_DIAG_FIX THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `s:int^2^2`; `u:int`]
    MGSP_MUL_DIAG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM cuspidal_diag_elem] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring q)
      (ring_matrix_mul (integer_mod_ring q) s (cuspidal_diag_elem q u)) =
    ring_1 (integer_mod_ring q)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_matrix (integer_mod_ring q) (cuspidal_diag_elem q u) /\
      ring_matrix_det (integer_mod_ring q) (cuspidal_diag_elem q u) = u`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[cuspidal_diag_elem] THEN
      ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2; RING_0; RING_1;
                   RING_MUL_RID; RING_MUL_LZERO; RING_SUB_RZERO];
      ASM_SIMP_TAC[RING_MATRIX_DET_MUL] THEN
      UNDISCH_TAC
       `ring_inv (integer_mod_ring q)
          (ring_matrix_det (integer_mod_ring q) (s:int^2^2)) = u` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_MUL_RINV THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:int^2^2)$2$1 IN ring_carrier (integer_mod_ring q)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix (integer_mod_ring q) (s:int^2^2)` THEN
    SIMP_TAC[ring_matrix; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  ABBREV_TAC
   `sd = ring_matrix_mul (integer_mod_ring q) (s:int^2^2)
                         (cuspidal_diag_elem q u)` THEN
  MP_TAC(SPECL [`q:num`; `1`; `sd:int^2^2`] MGSP_SL_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [CONV_TAC NUMBER_RULE;
      EXPAND_TAC "sd" THEN REWRITE_TAC[RING_MATRIX_MUL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "red"))) THEN
  SUBGOAL_THEN
   `(st:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(st:int^2^2) IN congruence_subgroup_0 1` THEN
    SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_pairs_act q s (ml_line_pairs_base q) = ml_line_pairs_base q <=>
    &q divides (st:int^2^2)$2$1 /\ &q divides st$1$2`
  SUBST1_TAC THENL
   [USE_THEN "acteq" (SUBST1_TAC o SYM) THEN
    USE_THEN "red" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[mgs_pairs_act] THEN MATCH_MP_TAC MLSHAP_PAIRS_FIX_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&q divides (st:int^2^2)$1$2 <=>
    (s:int^2^2)$1$2 = ring_0 (integer_mod_ring q)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`q:num`; `st:int^2^2`] MGSP_RED_OFFDIAGONAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&q divides (st:int^2^2)$2$1 <=>
    (s:int^2^2)$2$1 = ring_0 (integer_mod_ring q)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`q:num`; `st:int^2^2`] MGSP_RED_OFFDIAGONAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `(s:int^2^2)$2$1`; `u:int`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONV_TAC TAUT);;

let MG_S_PAIRS_TORUS = prove
 (`!q. prime q
    ==> mgs_torus_set q (ml_line_pairs q) (mgs_pairs_act q) (ml_line_pairs_base
      q)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[mgs_torus_set; MGSP_PAIRS_ACTION] THEN
  ASM_SIMP_TAC[MLSHAP_PAIRS_BASE_IN; MGSP_PAIRS_STABILIZER] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(cuspidal_projline q) CROSS (cuspidal_projline q)` THEN
    ASM_SIMP_TAC[FINITE_CROSS; CUSPIDAL_PROJLINE_FINITE] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; ml_line_pairs;
                IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`1`; `group_carrier(unit_group(integer_mod_ring 1))`; `q:num`; `1`]
   MLSHAP_GAMMA_UPPER_PAIRS_TRANSITIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ; CARRIER_SUBGROUP_OF; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:(int^2->bool)#(int^2->bool)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  EXISTS_TAC
   `ring_matrix_map (ring_of_int (integer_mod_ring q)) (s:int^2^2):int^2^2`
  THEN ASM_REWRITE_TAC[mgs_pairs_act] THEN
  MATCH_MP_TAC MLSHAP_RED_IN_GL THEN
  UNDISCH_TAC `(s:int^2^2) IN cohcarrier_gamma0_upper 1` THEN
  SIMP_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM]);;

(* ========================================================================= *)
(* 8. The product of the sets of pairs over a finite set of primes is a      *)
(* torus set modulo the product of the primes.                               *)
(* ========================================================================= *)

(* Finite sets of primes: the product is not 0, every prime of the set       *)
(* divides it, an integer divisible by all the primes is divisible by the    *)
(* product, and the Chinese remainder theorem for integers.                  *)
let MGSP_NPRODUCT_PRIMES = prove
 (`!sq. FINITE sq /\ (!r. r IN sq ==> prime r)
        ==> ~(nproduct sq (\r. r) = 0) /\
            (!r. r IN sq ==> r divides nproduct sq (\r. r))`,
  REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `nproduct sq (\r:num. r) = 0` THEN
    ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN ASM_MESON_TAC[PRIME_0];
    MP_TAC(ISPECL [`\r:num. r`; `sq:num->bool`; `r:num`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC NUMBER_RULE]);;

let MGSP_NPRODUCT_DIVIDES = prove
 (`!sq. FINITE sq
        ==> (!r. r IN sq ==> prime r)
            ==> !y:int. (!r. r IN sq ==> &r divides y)
                        ==> &(nproduct sq (\r. r)) divides y`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; INT_DIVIDES_1]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `sq:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES] THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  STRIP_TAC THEN X_GEN_TAC `y:int` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN MATCH_MP_TAC INT_DIVIDES_MUL THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [REMOVE_THEN "ih" MP_TAC THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM num_coprime] THEN
  ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[]);;

let MGSP_CRT_PRIMES = prove
 (`!sq (ef:num->int).
        FINITE sq /\ (!r. r IN sq ==> prime r)
        ==> ?y:int. !r. r IN sq ==> (y == ef r) (mod &r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`sq:num->bool`; `\r:num. r`; `\r:num. num_of_int((ef:num->int) r rem &r)`]
   CHINESE_REMAINDER_FAMILY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[pairwise] THEN ASM_MESON_TAC[DISTINCT_PRIME_COPRIME];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `x:num`) THEN EXISTS_TAC `&x:int` THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(r = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN
  ASM_SIMP_TAC[num_congruent; INT_OF_NUM_OF_INT_REM; INT_CONG_RREM]);;

(* The reduction modulo q of the reduction modulo a multiple m of q.         *)
let MGSP_RED_RED = prove
 (`!m q (s:int^2^2).
        q divides m
        ==> ring_matrix_map (ring_of_int (integer_mod_ring q))
              (ring_matrix_map (ring_of_int (integer_mod_ring m)) s
               :int^2^2) =
            (ring_matrix_map (ring_of_int (integer_mod_ring q)) s:int^2^2)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2; RING_MAT2_EQ;
              INTEGER_MOD_RING_OF_INT] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!p:int. q divides p /\ (x == y) (mod p) ==> (x == y) (mod q)`) THEN
  EXISTS_TAC `&m:int` THEN
  ASM_REWRITE_TAC[GSYM num_divides; INT_REM_MOD_SELF]);;

(* A family of actions of one group gives an action on the product.          *)
let MGSP_PRODUCT_ACTION = prove
 (`!(G:K group) (k:I->bool) (xf:I->P->bool) (af:I->K->P->P).
        (!i. i IN k ==> group_action G (xf i) (af i))
        ==> group_action G (cartesian_product k xf)
              (\gg x. RESTRICTION k (\i. af i gg (x i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_action] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[RESTRICTION_UNIQUE; IN_CARTESIAN_PRODUCT] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_CARTESIAN_PRODUCT] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN ASM_MESON_TAC[]]);;

(* GL2(Z/m) acts on the pairs of lines modulo a divisor q of m, through the  *)
(* reduction modulo q.                                                       *)
let MGSP_FACTOR_ACTION = prove
 (`!m q. q divides m
         ==> (!s:int^2^2.
                s IN group_carrier(general_linear_group (integer_mod_ring m))
                ==> ring_matrix_map (ring_of_int (integer_mod_ring q)) s IN
                    group_carrier
                     (general_linear_group (integer_mod_ring q))) /\
             group_action (general_linear_group (integer_mod_ring m))
               (ml_line_pairs q)
               (\s:int^2^2. mgs_pairs_act q
                  (ring_matrix_map (ring_of_int (integer_mod_ring q)) s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group (integer_mod_ring m):(int^2^2)group,
      general_linear_group (integer_mod_ring q))
     (ring_matrix_map (ring_of_int (integer_mod_ring q)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    INTEGER_MOD_RING_CHAR];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    MP_TAC(ISPECL
     [`q:num`; `integer_mod_ring q`;
      `general_linear_group(integer_mod_ring m):(int^2^2)group`;
      `ring_matrix_map (ring_of_int (integer_mod_ring q)):int^2^2->int^2^2`]
     MLSHAP_PAIRS_GROUP_ACTION) THEN
    ASM_REWRITE_TAC[mgs_pairs_act] THEN SIMP_TAC[]]);;

(* The entries of an element of the modular group.                           *)
let MGSP_SL2_DET = prove
 (`!s:int^2^2. s IN group_carrier modular_group
               ==> s$1$1 * s$2$2 - s$1$2 * s$2$1 = &1`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT]);;

(* A family of elements of SL2(Z), one for each prime of a finite set, is    *)
(* congruent, prime by prime, to one element of SL2(Z).                      *)
let MGSP_SL2_CRT = prove
 (`!sq (sf:num->int^2^2).
        FINITE sq /\ (!r. r IN sq ==> prime r) /\
        (!r. r IN sq ==> sf r IN group_carrier modular_group)
        ==> ?st. st IN group_carrier modular_group /\
                 !r. r IN sq
                     ==> ring_matrix_map (ring_of_int (integer_mod_ring r))
                           st =
                         (ring_matrix_map (ring_of_int (integer_mod_ring r))
                            (sf r):int^2^2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "sf"))) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `\r:num. ((sf:num->int^2^2) r)$1$1`]
    MGSP_CRT_PRIMES) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `\r:num. ((sf:num->int^2^2) r)$1$2`]
    MGSP_CRT_PRIMES) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `\r:num. ((sf:num->int^2^2) r)$2$1`]
    MGSP_CRT_PRIMES) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `\r:num. ((sf:num->int^2^2) r)$2$2`]
    MGSP_CRT_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:int` (LABEL_TAC "d1")) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:int` (LABEL_TAC "c1")) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:int` (LABEL_TAC "b1")) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:int` (LABEL_TAC "a1")) THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `m = nproduct sq (\r:num. r)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dm")) THEN
  SUBGOAL_THEN `(a1 * d1 - b1 * c1 == &1) (mod (&m:int))` MP_TAC THENL
   [REWRITE_TAC[INTEGER_RULE
     `(x:int == y) (mod n) <=> n divides (x - y)`] THEN
    MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `r:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MGSP_SL2_DET) THEN
    REMOVE_THEN "a1" (MP_TAC o SPEC `r:num`) THEN
    REMOVE_THEN "b1" (MP_TAC o SPEC `r:num`) THEN
    REMOVE_THEN "c1" (MP_TAC o SPEC `r:num`) THEN
    REMOVE_THEN "d1" (MP_TAC o SPEC `r:num`) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`((sf:num->int^2^2) r)$1$1`,`a0:int`) THEN
    SPEC_TAC(`((sf:num->int^2^2) r)$1$2`,`b0:int`) THEN
    SPEC_TAC(`((sf:num->int^2^2) r)$2$1`,`c0:int`) THEN
    SPEC_TAC(`((sf:num->int^2^2) r)$2$2`,`d0:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DET2_LIFT) THEN
  DISCH_THEN(X_CHOOSE_THEN `a3:int` (X_CHOOSE_THEN `b3:int`
   (X_CHOOSE_THEN `c3:int` (X_CHOOSE_THEN `d3:int`
     (CONJUNCTS_THEN2 (LABEL_TAC "a3") (CONJUNCTS_THEN2 (LABEL_TAC "b3")
       (CONJUNCTS_THEN2 (LABEL_TAC "c3") (CONJUNCTS_THEN2 (LABEL_TAC "d3")
         ASSUME_TAC)))))))) THEN
  EXISTS_TAC `ring_mat2 a3 b3 c3 d3:int^2^2` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2]; ALL_TAC] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ; INTEGER_MOD_RING_OF_INT;
              INT_REM_EQ] THEN
  SUBGOAL_THEN `(&r:int) divides &m` MP_TAC THENL
   [REWRITE_TAC[GSYM num_divides] THEN USE_THEN "dm" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "a1" (MP_TAC o SPEC `r:num`) THEN
  REMOVE_THEN "b1" (MP_TAC o SPEC `r:num`) THEN
  REMOVE_THEN "c1" (MP_TAC o SPEC `r:num`) THEN
  REMOVE_THEN "d1" (MP_TAC o SPEC `r:num`) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "a3" MP_TAC THEN USE_THEN "b3" MP_TAC THEN
  USE_THEN "c3" MP_TAC THEN USE_THEN "d3" MP_TAC THEN
  SPEC_TAC(`((sf:num->int^2^2) r)$1$1`,`a0:int`) THEN
  SPEC_TAC(`((sf:num->int^2^2) r)$1$2`,`b0:int`) THEN
  SPEC_TAC(`((sf:num->int^2^2) r)$2$1`,`c0:int`) THEN
  SPEC_TAC(`((sf:num->int^2^2) r)$2$2`,`d0:int`) THEN
  CONV_TAC INTEGER_RULE);;

let MG_S_PRODUCT_TORUS = prove
 (`!sq. FINITE sq /\ (!q. q IN sq ==> prime q)
     ==> mgs_torus_set (nproduct sq (\r. r)) (mgs_pairs sq) (mgs_pairs_acts sq)
       (mgs_pairs_base sq)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `m = nproduct sq (\r:num. r)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dm")) THEN
  SUBGOAL_THEN
   `!q. q IN sq
        ==> (!s:int^2^2.
               s IN group_carrier(general_linear_group (integer_mod_ring m))
               ==> ring_matrix_map (ring_of_int (integer_mod_ring q)) s IN
                   group_carrier
                    (general_linear_group (integer_mod_ring q))) /\
            group_action (general_linear_group (integer_mod_ring m))
              (ml_line_pairs q)
              (\s:int^2^2. mgs_pairs_act q
                 (ring_matrix_map (ring_of_int (integer_mod_ring q)) s))`
  (LABEL_TAC "fac") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC MGSP_FACTOR_ACTION THEN USE_THEN "dm" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (general_linear_group (integer_mod_ring m))
                 (mgs_pairs sq) (mgs_pairs_acts sq)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group (integer_mod_ring m):(int^2^2)group`;
      `sq:num->bool`; `\q:num. ml_line_pairs q`;
      `\q:num. \s:int^2^2. mgs_pairs_act q
          (ring_matrix_map (ring_of_int (integer_mod_ring q)) s)`]
     MGSP_PRODUCT_ACTION) THEN
    REWRITE_TAC[mgs_pairs; mgs_pairs_acts] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "fac" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[mgs_torus_set] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[mgs_pairs] THEN
    MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN ASM_SIMP_TAC[mgs_torus_set];
    REWRITE_TAC[mgs_pairs_base; mgs_pairs;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MLSHAP_PAIRS_BASE_IN THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:num->(int^2->bool)#(int^2->bool)` THEN
    REWRITE_TAC[mgs_pairs; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!q. q IN sq
          ==> ?s. s IN congruence_subgroup_0 1 /\
                  mgs_pairs_act q
                    (ring_matrix_map (ring_of_int (integer_mod_ring q)) s)
                    (ml_line_pairs_base q) = x q`
    (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC MGSP_TRANSITIVE THEN EXISTS_TAC `ml_line_pairs q` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MG_S_PAIRS_TORUS THEN ASM_SIMP_TAC[];
        ASM_MESON_TAC[PRIME_0];
        CONV_TAC NUMBER_RULE;
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sf:num->int^2^2` (LABEL_TAC "sf")) THEN
    MP_TAC(ISPECL [`sq:num->bool`; `sf:num->int^2^2`] MGSP_SL2_CRT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
      USE_THEN "sf" (MP_TAC o SPEC `r:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `st:int^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "st"))) THEN
    EXISTS_TAC
     `ring_matrix_map (ring_of_int (integer_mod_ring m)) (st:int^2^2)
      :int^2^2` THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `m:num` MGSP_RED) THEN REWRITE_TAC[GSYM modular_group] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[mgs_pairs_acts; mgs_pairs_base; RESTRICTION_UNIQUE] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; MGSP_RED_RED] THEN
    USE_THEN "sf" (fun th -> ASM_SIMP_TAC[th]);
    X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(s:int^2^2)$1$2 rem &m = s$1$2 /\ s$2$1 rem &m = s$2$1`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
      UNDISCH_TAC
       `(s:int^2^2) IN
        group_carrier(general_linear_group (integer_mod_ring m))` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      SIMP_TAC[ring_matrix; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    REWRITE_TAC[mgs_pairs_acts; mgs_pairs_base; RESTRICTION_EXTENSION] THEN
    SUBGOAL_THEN
     `!q. q IN sq
          ==> (mgs_pairs_act q
                 (ring_matrix_map (ring_of_int (integer_mod_ring q))
                    (s:int^2^2))
                 (RESTRICTION sq (\q. ml_line_pairs_base q) q) =
               ml_line_pairs_base q <=>
               &q divides s$1$2 /\ &q divides s$2$1)`
    (fun th -> SIMP_TAC[th]) THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `prime q` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      USE_THEN "fac" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `s:int^2^2` o CONJUNCT1) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      ASM_SIMP_TAC[MGSP_PAIRS_STABILIZER; MGSP_RED_OFFDIAGONAL];
      ALL_TAC] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `(&m:int) divides (s:int^2^2)$1$2 /\ (&m:int) divides s$2$1`
      MP_TAC THENL
       [MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_DIVIDES) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[GSYM INT_REM_EQ_0] THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      REWRITE_TAC[INT_DIVIDES_0]]]);;

(* ========================================================================= *)
(* 9. Several primes: the partial functions of PHI in one coordinate.        *)
(* ========================================================================= *)

(* The function f(t / (q m1)) is m1^k times the slash by diag(1,m1) of the   *)
(* function f(t / q).                                                        *)
let MGSP_DILATE_FUN = prove
 (`!k m1 q (f:complex->complex) t.
        ~(m1 = 0)
        ==> f(t / Cx(&(q * m1))) =
            complex_zpow (Cx(&m1)) k *
            modular_slash k (ring_mat2 (&1) (&0) (&0) (&m1))
                          (\w. f(w / Cx(&q))) t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_ADD_RID] THEN
  SUBGOAL_THEN `t / Cx(&(q * m1)) = t / Cx(&m1) / Cx(&q)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; complex_div;
                COMPLEX_INV_MUL] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_FIELD `~(w = Cx(&0)) ==> y = w * y / w`) THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]);;

(* For et1 in Gamma_0(n) with both off-diagonal entries divisible by m1 the  *)
(* conjugate by diag(1,m1) lies in Gamma_0(n m1^2).                          *)
let MGSP_DILATE_CONJ = prove
 (`!n m1 (et1:int^2^2).
        coprime(m1,n) /\ et1 IN congruence_subgroup_0 n /\
        &m1 divides et1$1$2 /\ &m1 divides et1$2$1
        ==> ?dl. dl IN congruence_subgroup_0 (n * m1 EXP 2) /\
                 dl$1$1 = et1$1$1 /\ dl$2$2 = et1$2$2 /\
                 ring_matrix_mul integer_ring
                   (ring_mat2 (&1) (&0) (&0) (&m1)) et1 =
                 ring_matrix_mul integer_ring
                   dl (ring_mat2 (&1) (&0) (&0) (&m1))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `c1:int`; `d1:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cop") (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "det") (LABEL_TAC "nc"))
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "mc")))) THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:int` SUBST_ALL_TAC) THEN
  EXISTS_TAC `ring_mat2 a1 b2 (&m1 * c1) d1:int^2^2` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "det" MP_TAC THEN CONV_TAC INT_RING;
      REWRITE_TAC[EXP_2; GSYM INT_OF_NUM_MUL] THEN
      USE_THEN "cop" (MP_TAC o REWRITE_RULE[num_coprime]) THEN
      USE_THEN "nc" MP_TAC THEN USE_THEN "mc" MP_TAC THEN
      CONV_TAC INTEGER_RULE];
    REPEAT CONJ_TAC THEN CONV_TAC INT_RING]);;

(* The slash of f(t / (q m1)) by the inverse of gm gg in terms of the slash  *)
(* of f(t / q) by dl, when diag(1,m1) (gm gg)^-1 = dl diag(1,m1) gg^-1.      *)
let MGSP_FACTOR_SLASH = prove
 (`!k m1 q (f:complex->complex) gg gm dl z.
        ~(m1 = 0) /\
        gg IN group_carrier modular_group /\
        gm IN group_carrier modular_group /\
        dl IN group_carrier modular_group /\ z IN upper_halfplane /\
        ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m1))
          (group_inv modular_group (group_mul modular_group gm gg)) =
        ring_matrix_mul integer_ring dl
          (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m1))
             (group_inv modular_group gg))
        ==> modular_slash k
              (group_inv modular_group (group_mul modular_group gm gg))
              (\t. f(t / Cx(&(q * m1)))) z =
            complex_zpow (Cx(&m1)) k *
            modular_slash k dl (\t. f(t / Cx(&q)))
              (fractional_linear
                (ring_matrix_mul integer_ring
                  (ring_mat2 (&1) (&0) (&0) (&m1))
                  (group_inv modular_group gg)) z) /
            complex_zpow
             (automorphy_factor
               (ring_matrix_mul integer_ring
                 (ring_mat2 (&1) (&0) (&0) (&m1))
                 (group_inv modular_group gg)) z) k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (ring_mat2 (&1) (&0) (&0) (&m1):int^2^2) =
    &m1`
  ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv modular_group (group_mul modular_group gm gg):int^2^2 IN
    group_carrier modular_group /\
    group_inv modular_group (gg:int^2^2) IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  ABBREV_TAC `dm = ring_mat2 (&1) (&0) (&0) (&m1):int^2^2` THEN
  ABBREV_TAC
   `xi1 = group_inv modular_group (group_mul modular_group gm gg):int^2^2`
  THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (xi1:int^2^2) = &1 /\
    ring_matrix_det integer_ring (dl:int^2^2) = &1 /\
    ring_matrix_det integer_ring (group_inv modular_group gg:int^2^2) = &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_MODULAR_GROUP] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. (f:complex->complex)(t / Cx(&(q * m1)))) =
    (\t. complex_zpow (Cx(&m1)) k *
         modular_slash k dm (\w. f(w / Cx(&q))) t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:complex` THEN
    EXPAND_TAC "dm" THEN MATCH_MP_TAC MGSP_DILATE_FUN THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `xi1:int^2^2`; `complex_zpow (Cx(&m1)) k`;
    `modular_slash k (dm:int^2^2) (\w. (f:complex->complex)(w / Cx(&q)))`]
   MODULAR_SLASH_CMUL) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:int`; `dm:int^2^2`; `xi1:int^2^2`;
    `\w. (f:complex->complex)(w / Cx(&q))`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ; ARITH];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:int`; `dl:int^2^2`;
    `ring_matrix_mul integer_ring (dm:int^2^2)
       (group_inv modular_group gg)`;
    `\w. (f:complex->complex)(w / Cx(&q))`; `z:complex`]
   MODULAR_SLASH_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_RID; INT_OF_NUM_LT;
                    LT_NZ; ARITH];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MODULAR_SLASH] THEN
  REFL_TAC);;

(* Strong approximation in the form used here: an element of the modular     *)
(* group is congruent modulo q to an element of the principal congruence     *)
(* subgroup of a level l prime to q.                                         *)
let MGSP_STRONG_APPROX = prove
 (`!q l (h:int^2^2).
        coprime(q,l) /\ h IN group_carrier modular_group
        ==> ?gm. gm IN principal_congruence_subgroup l /\
                 ring_matrix_map (ring_of_int (integer_mod_ring q)) gm =
                 (ring_matrix_map (ring_of_int (integer_mod_ring q)) h
                  :int^2^2)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `c1:int`; `d1:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cop") (LABEL_TAC "det")) THEN
  SUBGOAL_THEN `coprime(&q:int,&l)` ASSUME_TAC THENL
   [USE_THEN "cop" (ACCEPT_TAC o REWRITE_RULE[num_coprime]); ALL_TAC] THEN
  MP_TAC(SPECL [`&q:int`; `&l:int`; `a1:int`; `&1:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  MP_TAC(SPECL [`&q:int`; `&l:int`; `b1:int`; `&0:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  MP_TAC(SPECL [`&q:int`; `&l:int`; `c1:int`; `&0:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  MP_TAC(SPECL [`&q:int`; `&l:int`; `d1:int`; `&1:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "dq") (LABEL_TAC "dl"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "cq") (LABEL_TAC "cl"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "bq") (LABEL_TAC "bl"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "aq") (LABEL_TAC "al"))) THEN
  MP_TAC(SPECL [`&q * &l:int`; `a2:int`; `b2:int`; `c2:int`; `d2:int`]
    INT_DET2_LIFT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC INT_CONG_CHINESE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY (fun l -> USE_THEN l MP_TAC)
        ["det"; "aq"; "bq"; "cq"; "dq"] THEN
      CONV_TAC INTEGER_RULE;
      MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["al"; "bl"; "cl"; "dl"] THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a3:int` (X_CHOOSE_THEN `b3:int`
   (X_CHOOSE_THEN `c3:int` (X_CHOOSE_THEN `d3:int`
     (CONJUNCTS_THEN2 (LABEL_TAC "a3") (CONJUNCTS_THEN2 (LABEL_TAC "b3")
       (CONJUNCTS_THEN2 (LABEL_TAC "c3") (CONJUNCTS_THEN2 (LABEL_TAC "d3")
         ASSUME_TAC)))))))) THEN
  EXISTS_TAC `ring_mat2 a3 b3 c3 d3:int^2^2` THEN
  ASM_REWRITE_TAC[IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
                  RING_MATRIX_MAP_MAT2; RING_MAT2_EQ;
                  INTEGER_MOD_RING_OF_INT; INT_REM_EQ] THEN
  REPEAT CONJ_TAC THEN
  MAP_EVERY (fun l -> USE_THEN l MP_TAC)
    ["a3"; "b3"; "c3"; "d3"; "aq"; "bq"; "cq"; "dq";
     "al"; "bl"; "cl"; "dl"] THEN
  CONV_TAC INTEGER_RULE);;

(* An element of the principal congruence subgroup of level l reduces to the *)
(* identity matrix modulo every divisor of l.                                *)
let MGSP_PRINCIPAL_RED = prove
 (`!l r (gm:int^2^2).
        gm IN principal_congruence_subgroup l /\ r divides l
        ==> ring_matrix_map (ring_of_int (integer_mod_ring r)) gm =
            (ring_matrix_1 (integer_mod_ring r):int^2^2)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              RING_MATRIX_MAP_MAT2; RING_MATRIX_1_MAT2; RING_MAT2_EQ;
              INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[INT_REM_EQ; INT_REM_EQ_0; num_divides] THEN
  CONV_TAC INTEGER_RULE);;

(* The reduction modulo q of the matrix diag(1,m1), m1 prime to q, lies in   *)
(* GL2(Z/q); and the reduction of a product of integer matrices.             *)
let MGSP_RED_DIAG = prove
 (`!q m1. coprime(q,m1)
          ==> ring_matrix_map (ring_of_int (integer_mod_ring q))
                (ring_mat2 (&1) (&0) (&0) (&m1)) IN
              group_carrier(general_linear_group (integer_mod_ring q))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2; RING_OF_INT;
              GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_SUB] THEN
  REWRITE_TAC[INT_MUL_LID; INT_MUL_LZERO; INT_SUB_RZERO;
              RING_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[]);;

let MGSP_RED_MATRIX_MUL = prove
 (`!q (s:int^2^2) (t:int^2^2).
        ring_matrix_map (ring_of_int (integer_mod_ring q))
          (ring_matrix_mul integer_ring s t) =
        ring_matrix_mul (integer_mod_ring q)
          (ring_matrix_map (ring_of_int (integer_mod_ring q)) s)
          (ring_matrix_map (ring_of_int (integer_mod_ring q)) t:int^2^2)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  SIMP_TAC[ring_matrix; INTEGER_RING; IN_UNIV]);;

(* The reduction modulo q of an integer diagonal matrix with entries prime   *)
(* to q lies in GL2(Z/q) and fixes the base point.                           *)
let MGSP_RED_DIAG_FIX = prove
 (`!q a1 d1.
        prime q /\ coprime(q,a1) /\ coprime(q,d1)
        ==> ring_matrix_map (ring_of_int (integer_mod_ring q))
              (ring_mat2 (&a1) (&0) (&0) (&d1)) IN
            group_carrier(general_linear_group (integer_mod_ring q)) /\
            mgs_pairs_act q
              (ring_matrix_map (ring_of_int (integer_mod_ring q))
                (ring_mat2 (&a1) (&0) (&0) (&d1)))
              (ml_line_pairs_base q) = ml_line_pairs_base q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
                RING_OF_INT; GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_SUB] THEN
    REWRITE_TAC[INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_MUL;
                RING_OF_INT_OF_NUM] THEN
    MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN
    MAP_EVERY UNDISCH_TAC [`coprime(q:num,a1)`; `coprime(q:num,d1)`] THEN
    CONV_TAC NUMBER_RULE;
    DISCH_TAC THEN ASM_SIMP_TAC[MGSP_PAIRS_STABILIZER] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_COMPONENT; RING_OF_INT_0]]);;

(* The point of the base point under the inverse of dl, when dg et1 = dl dg  *)
(* for an integer matrix dg whose reduction modulo q is invertible and fixes *)
(* the base point.                                                           *)
let MGSP_CONJ_BASE = prove
 (`!q (dg:int^2^2) (dl:int^2^2) (et1:int^2^2).
        prime q /\
        ring_matrix_map (ring_of_int (integer_mod_ring q)) dg IN
        group_carrier(general_linear_group (integer_mod_ring q)) /\
        mgs_pairs_act q
          (ring_matrix_map (ring_of_int (integer_mod_ring q)) dg)
          (ml_line_pairs_base q) = ml_line_pairs_base q /\
        dl IN group_carrier modular_group /\
        et1 IN group_carrier modular_group /\
        ring_matrix_mul integer_ring dg et1 =
        ring_matrix_mul integer_ring dl dg
        ==> mgs_pairs_act q
              (ring_matrix_map (ring_of_int (integer_mod_ring q))
                (group_inv modular_group dl))
              (ml_line_pairs_base q) =
            mgs_pairs_act q
              (ring_matrix_map (ring_of_int (integer_mod_ring q)) dg)
              (mgs_pairs_act q
                (ring_matrix_map (ring_of_int (integer_mod_ring q))
                  (group_inv modular_group et1))
                (ml_line_pairs_base q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dfix") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E0")))))) THEN
  MP_TAC(ISPECL [`q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
                 `ml_line_pairs_base q`] MGSP_RED_ACTION) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MG_S_PAIRS_TORUS THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cl") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2 (K ALL_TAC)
     ASSUME_TAC)))) THEN
  MP_TAC(SPEC `q:num` MGSP_PAIRS_ACTION) THEN REWRITE_TAC[group_action] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "acl") (CONJUNCTS_THEN2 (K ALL_TAC)
    (LABEL_TAC "amul"))) THEN
  MP_TAC(SPEC `q:num` MGSP_RED) THEN REWRITE_TAC[GSYM modular_group] THEN
  DISCH_THEN(LABEL_TAC "rin" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_inv modular_group (et1:int^2^2) IN group_carrier modular_group /\
    group_inv modular_group (dl:int^2^2) IN group_carrier modular_group /\
    ring_matrix_map (ring_of_int (integer_mod_ring q)) (dl:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring q)) /\
    ring_matrix_map (ring_of_int (integer_mod_ring q)) (et1:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN CONJ_TAC THEN
    USE_THEN "rin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_pairs_act q
      (ring_matrix_map (ring_of_int (integer_mod_ring q))
        (group_inv modular_group (et1:int^2^2)))
      (ml_line_pairs_base q) IN ml_line_pairs q`
  ASSUME_TAC THENL
   [USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_pairs_act q
      (ring_matrix_map (ring_of_int (integer_mod_ring q)) (dl:int^2^2))
      (mgs_pairs_act q
        (ring_matrix_map (ring_of_int (integer_mod_ring q)) (dg:int^2^2))
        (mgs_pairs_act q
          (ring_matrix_map (ring_of_int (integer_mod_ring q))
            (group_inv modular_group (et1:int^2^2)))
          (ml_line_pairs_base q))) = ml_line_pairs_base q`
  (LABEL_TAC "key") THENL
   [USE_THEN "amul" (MP_TAC o SPECL
     [`ring_matrix_map (ring_of_int (integer_mod_ring q)) (dl:int^2^2)
       :int^2^2`;
      `ring_matrix_map (ring_of_int (integer_mod_ring q)) (dg:int^2^2)
       :int^2^2`;
      `mgs_pairs_act q
        (ring_matrix_map (ring_of_int (integer_mod_ring q))
          (group_inv modular_group (et1:int^2^2)))
        (ml_line_pairs_base q)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; GSYM MGSP_RED_MATRIX_MUL] THEN
    USE_THEN "E0" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MGSP_RED_MATRIX_MUL] THEN
    USE_THEN "amul" (MP_TAC o SPECL
     [`ring_matrix_map (ring_of_int (integer_mod_ring q)) (dg:int^2^2)
       :int^2^2`;
      `ring_matrix_map (ring_of_int (integer_mod_ring q)) (et1:int^2^2)
       :int^2^2`;
      `mgs_pairs_act q
        (ring_matrix_map (ring_of_int (integer_mod_ring q))
          (group_inv modular_group (et1:int^2^2)))
        (ml_line_pairs_base q)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "inv" (MP_TAC o SPECL [`et1:int^2^2`; `ml_line_pairs_base q`])
    THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    USE_THEN "dfix" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "inv" (MP_TAC o SPECL
   [`dl:int^2^2`;
    `mgs_pairs_act q
      (ring_matrix_map (ring_of_int (integer_mod_ring q)) (dg:int^2^2))
      (mgs_pairs_act q
        (ring_matrix_map (ring_of_int (integer_mod_ring q))
          (group_inv modular_group (et1:int^2^2)))
        (ml_line_pairs_base q))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "acl" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN USE_THEN "key" SUBST1_TAC THEN
  DISCH_THEN ACCEPT_TAC);;

(* The case of the matrix diag(1,m1), m1 prime to q.                         *)
let MGSP_FACTOR_BASE = prove
 (`!q m1 (dl:int^2^2) (et1:int^2^2).
        prime q /\ coprime(q,m1) /\
        dl IN group_carrier modular_group /\
        et1 IN group_carrier modular_group /\
        ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m1)) et1 =
        ring_matrix_mul integer_ring dl (ring_mat2 (&1) (&0) (&0) (&m1))
        ==> mgs_pairs_act q
              (ring_matrix_map (ring_of_int (integer_mod_ring q))
                (group_inv modular_group dl))
              (ml_line_pairs_base q) =
            mgs_pairs_act q
              (ring_matrix_map (ring_of_int (integer_mod_ring q))
                (ring_mat2 (&1) (&0) (&0) (&m1)))
              (mgs_pairs_act q
                (ring_matrix_map (ring_of_int (integer_mod_ring q))
                  (group_inv modular_group et1))
                (ml_line_pairs_base q))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MGSP_CONJ_BASE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MGSP_RED_DIAG_FIX THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE);;


(* The pointwise identity behind MG_S_PHI_FACTOR. For gg in Gamma_0(n) and   *)
(* pr a pair of lines modulo q: the value of the PHI over the product at the *)
(* point (gg mod m) x0 with the coordinate q replaced by pr is a constant,   *)
(* not depending on pr, times the value of the PHI at q alone, at the level  *)
(* n m1^2, at the point (t (gg mod q)^-1) pr, t = diag(1,m1) mod q.          *)
let MGSP_PHI_FACTOR_POINT = prove
 (`!sq n k c c2 f q m1 gg z pr.
        FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides n)) /\
        ~(n = 0) /\ dirichlet_character n c /\ q IN sq /\
        nproduct (sq DELETE q) (\r. r) = m1 /\
        (!y t. y IN congruence_subgroup_0 (n * (q * m1) EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        (!j. coprime(j,n * m1 EXP 2) ==> c2 j = c j) /\
        gg IN congruence_subgroup_0 n /\ z IN upper_halfplane /\
        pr IN ml_line_pairs q
        ==> mgs_phi (q * m1) n k c (mgs_pairs sq) (mgs_pairs_acts sq)
              (mgs_pairs_base sq) f z
              (\r. if r = q then pr
                   else mgs_pairs_acts sq
                         (ring_matrix_map
                           (ring_of_int (integer_mod_ring (q * m1))) gg)
                         (mgs_pairs_base sq) r) =
            (c(num_of_int(gg$2$2 rem &n)) *
             complex_zpow (Cx(&m1)) k /
             complex_zpow
              (automorphy_factor
                (ring_matrix_mul integer_ring
                  (ring_mat2 (&1) (&0) (&0) (&m1))
                  (group_inv modular_group gg)) z) k) *
            mgs_phi q (n * m1 EXP 2) k c2 (ml_line_pairs q)
              (mgs_pairs_act q) (ml_line_pairs_base q) f
              (fractional_linear
                (ring_matrix_mul integer_ring
                  (ring_mat2 (&1) (&0) (&0) (&m1))
                  (group_inv modular_group gg)) z)
              (mgs_pairs_act q
                (group_mul (general_linear_group (integer_mod_ring q))
                  (ring_matrix_map (ring_of_int (integer_mod_ring q))
                    (ring_mat2 (&1) (&0) (&0) (&m1)))
                  (ring_matrix_map (ring_of_int (integer_mod_ring q))
                    (group_inv modular_group gg)))
                pr)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "m1")
     (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN
   `(!r. r IN sq ==> prime r) /\ prime q /\ ~(q divides n) /\ ~(q = 0)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `nproduct sq (\r:num. r) = q * m1` (LABEL_TAC "mq") THENL
   [MP_TAC(ISPECL [`\r:num. r`; `sq:num->bool`; `q:num`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (sq DELETE (q:num)) /\ (!r. r IN sq DELETE q ==> prime r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE]; ALL_TAC] THEN
  MP_TAC(SPEC `sq DELETE (q:num)` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "m1" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dm1")) THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "mq" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dm")) THEN
  SUBGOAL_THEN `coprime(q,m1) /\ coprime(m1,n) /\ coprime(q,n)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REMOVE_THEN "m1" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN X_GEN_TAC `r:num` THEN
      REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
      MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SMT_TAC[];
      REMOVE_THEN "m1" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN X_GEN_TAC `r:num` THEN
      REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
      ASM_SMT_TAC[PRIME_COPRIME_EQ];
      ASM_SIMP_TAC[PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coprime(q * m1,n) /\ coprime(q,m1 * n) /\ coprime(q,n * m1 EXP 2) /\
    ~(n * m1 EXP 2 = 0) /\ n divides n * m1 EXP 2 /\
    n * (q * m1) EXP 2 = (n * m1 EXP 2) * q EXP 2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_2] THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`coprime(q:num,n)`; `coprime(m1:num,n)`] THEN
      CONV_TAC NUMBER_RULE;
      MAP_EVERY UNDISCH_TAC [`coprime(q:num,n)`; `coprime(q:num,m1)`] THEN
      CONV_TAC NUMBER_RULE;
      MAP_EVERY UNDISCH_TAC [`coprime(q:num,n)`; `coprime(q:num,m1)`] THEN
      CONV_TAC NUMBER_RULE;
      CONV_TAC NUMBER_RULE;
      CONV_TAC NUM_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gg:int^2^2) IN group_carrier modular_group /\
    group_inv modular_group gg IN group_carrier modular_group /\
    group_inv modular_group gg IN congruence_subgroup_0 n`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0];
      DISCH_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
      MATCH_MP_TAC IN_SUBGROUP_INV THEN
      ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_torus_set (q * m1) (mgs_pairs sq) (mgs_pairs_acts sq)
                  (mgs_pairs_base sq)`
  (LABEL_TAC "torS") THENL
   [MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "mq" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_torus_set q (ml_line_pairs q) (mgs_pairs_act q)
                  (ml_line_pairs_base q)`
  (LABEL_TAC "torq") THENL
   [MATCH_MP_TAC MG_S_PAIRS_TORUS THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
                 `ml_line_pairs_base q`] MGSP_RED_ACTION) THEN
  ANTS_TAC THENL [USE_THEN "torq" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "clq") (CONJUNCTS_THEN2
   (LABEL_TAC "mulq") (CONJUNCTS_THEN2 (LABEL_TAC "invq")
     (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!r. r IN sq
        ==> mgs_pairs_acts sq
              (ring_matrix_map (ring_of_int (integer_mod_ring (q * m1)))
                 (gg:int^2^2))
              (mgs_pairs_base sq) r =
            mgs_pairs_act r
              (ring_matrix_map (ring_of_int (integer_mod_ring r)) gg)
              (ml_line_pairs_base r)`
  (LABEL_TAC "xr") THENL
   [X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    REWRITE_TAC[mgs_pairs_acts; mgs_pairs_base; RESTRICTION] THEN
    ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC MGSP_RED_RED THEN USE_THEN "dm" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. ~(r IN sq)
        ==> mgs_pairs_acts sq
              (ring_matrix_map (ring_of_int (integer_mod_ring (q * m1)))
                 (gg:int^2^2))
              (mgs_pairs_base sq) r = ARB`
  (LABEL_TAC "xext") THENL
   [REWRITE_TAC[mgs_pairs_acts; RESTRICTION] THEN SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `xS = mgs_pairs_acts sq
          (ring_matrix_map (ring_of_int (integer_mod_ring (q * m1)))
             (gg:int^2^2))
          (mgs_pairs_base sq)` THEN
  SUBGOAL_THEN
   `(xS:num->(int^2->bool)#(int^2->bool)) q IN ml_line_pairs q`
  ASSUME_TAC THENL
   [USE_THEN "xr" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "clq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `1`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `pr:(int^2->bool)#(int^2->bool)`]
   MGSP_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h1"))) THEN
  SUBGOAL_THEN `(h1:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `(h1:int^2^2) IN congruence_subgroup_0 1` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_pairs_act q
      (ring_matrix_map (ring_of_int (integer_mod_ring q))
        (group_mul modular_group h1 (group_inv modular_group gg)))
      ((xS:num->(int^2->bool)#(int^2->bool)) q) = pr`
  (LABEL_TAC "hh") THENL
   [USE_THEN "xr" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "mulq" (MP_TAC o SPECL
     [`h1:int^2^2`; `group_inv modular_group (gg:int^2^2)`;
      `mgs_pairs_act q
        (ring_matrix_map (ring_of_int (integer_mod_ring q)) (gg:int^2^2))
        (ml_line_pairs_base q)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "clq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "invq" (MP_TAC o SPECL [`gg:int^2^2`; `ml_line_pairs_base q`])
    THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    USE_THEN "h1" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`q:num`; `m1 * n`;
    `group_mul modular_group h1 (group_inv modular_group (gg:int^2^2))`]
   MGSP_STRONG_APPROX) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:int^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "gmp") (LABEL_TAC "gmq"))) THEN
  SUBGOAL_THEN
   `(gm:int^2^2) IN group_carrier modular_group /\
    gm IN congruence_subgroup_0 n /\
    gm IN principal_congruence_subgroup m1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "gmp" MP_TAC THEN
    REWRITE_TAC[IN_PRINCIPAL_CONGRUENCE_SUBGROUP; IN_CONGRUENCE_SUBGROUP_0;
                GSYM INT_OF_NUM_MUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN sq /\ ~(r = q)
        ==> ring_matrix_map (ring_of_int (integer_mod_ring r)) (gm:int^2^2) =
            (ring_matrix_1 (integer_mod_ring r):int^2^2)`
  (LABEL_TAC "gmr") THENL
   [X_GEN_TAC `r:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC MGSP_PRINCIPAL_RED THEN EXISTS_TAC `m1:num` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "dm1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_pairs_acts sq
      (ring_matrix_map (ring_of_int (integer_mod_ring (q * m1)))
         (group_mul modular_group gm (gg:int^2^2)))
      (mgs_pairs_base sq) =
    (\r. if r = q then pr
         else (xS:num->(int^2->bool)#(int^2->bool)) r)`
  (LABEL_TAC "pt") THENL
   [REWRITE_TAC[mgs_pairs_acts; mgs_pairs_base; RESTRICTION_UNIQUE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GEN_REWRITE_RULE LAND_CONV [IN]
                   (SPEC_ALL IN_EXTENSIONAL)] THEN
      X_GEN_TAC `r:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
       [ASM_SMT_TAC[];
        USE_THEN "xext" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime r /\ r divides q * m1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`q * m1`; `r:num`; `group_mul modular_group gm (gg:int^2^2)`]
     MGSP_RED_RED) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPEC `r:num` MGSP_RED) THEN REWRITE_TAC[GSYM modular_group] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rin") (CONJUNCTS_THEN2
     (MP_TAC o SPECL [`gm:int^2^2`; `gg:int^2^2`]) (K ALL_TAC))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPEC `r:num` MGSP_PAIRS_ACTION) THEN REWRITE_TAC[group_action] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aclr") (CONJUNCTS_THEN2
     (LABEL_TAC "idr") (MP_TAC o SPECL
       [`ring_matrix_map (ring_of_int (integer_mod_ring r)) (gm:int^2^2)
         :int^2^2`;
        `ring_matrix_map (ring_of_int (integer_mod_ring r)) (gg:int^2^2)
         :int^2^2`;
        `ml_line_pairs_base r`]))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MLSHAP_PAIRS_BASE_IN]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "xr" (MP_TAC o SPEC `r:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "gmq" SUBST1_TAC THEN
      USE_THEN "hh" ACCEPT_TAC;
      USE_THEN "gmr" (MP_TAC o SPEC `r:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "idr" (MP_TAC o SPEC
       `(xS:num->(int^2->bool)#(int^2->bool)) r`) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "xr" (MP_TAC o SPEC `r:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "aclr" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MLSHAP_PAIRS_BASE_IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul modular_group gm (gg:int^2^2) IN congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  USE_THEN "pt" (SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`q * m1`; `n:num`; `n:num`; `k:int`; `c:num->complex`; `c:num->complex`;
    `mgs_pairs sq`; `mgs_pairs_acts sq`; `mgs_pairs_base sq`;
    `f:complex->complex`; `group_mul modular_group gm (gg:int^2^2)`;
    `z:complex`] MGSP_PHI_VALUE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_REFL]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `group_inv modular_group (gm:int^2^2) IN group_carrier modular_group /\
    group_inv modular_group gm IN principal_congruence_subgroup m1 /\
    group_inv modular_group gm IN congruence_subgroup_0 n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN CONJ_TAC THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP;
                    SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul modular_group (group_inv modular_group gg)
      (group_mul modular_group (group_inv modular_group gm) (gg:int^2^2)) IN
    principal_congruence_subgroup m1`
  ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`m1:num`; `group_inv modular_group (gg:int^2^2)`;
      `group_inv modular_group (gm:int^2^2)`]
     PRINCIPAL_CONGRUENCE_SUBGROUP_CONJUGATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[group_conjugation; GROUP_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul modular_group (group_inv modular_group gg)
      (group_mul modular_group (group_inv modular_group gm) (gg:int^2^2)) IN
    congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul modular_group (group_inv modular_group gg)
      (group_inv modular_group (gm:int^2^2)) =
    group_mul modular_group
      (group_mul modular_group (group_inv modular_group gg)
        (group_mul modular_group (group_inv modular_group gm) gg))
      (group_inv modular_group gg)`
  (LABEL_TAC "gi") THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv modular_group
      (group_mul modular_group (group_inv modular_group gg)
        (group_mul modular_group (group_inv modular_group gm) gg)) =
    group_mul modular_group
      (group_mul modular_group (group_inv modular_group gg) gm)
      (gg:int^2^2)`
  (LABEL_TAC "ie") THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL; GROUP_INV_INV];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `n:num`; `c:num->complex`; `c:num->complex`]
    MGSP_CHI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ch1")
   (CONJUNCTS_THEN2 (LABEL_TAC "ch2") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `(c:num->complex)
     (num_of_int
       ((group_mul modular_group (group_inv modular_group gg)
          (group_mul modular_group (group_inv modular_group gm)
             (gg:int^2^2)))$2$2 rem &n)) =
    c(num_of_int(gg$1$1 rem &n)) *
    c(num_of_int((gm:int^2^2)$1$1 rem &n)) * c(num_of_int(gg$2$2 rem &n))`
  (LABEL_TAC "ce") THENL
   [USE_THEN "ch1" (MP_TAC o SPECL
     [`group_inv modular_group (gg:int^2^2)`;
      `group_mul modular_group (group_inv modular_group gm) (gg:int^2^2)`])
    THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ch1" (MP_TAC o SPECL
     [`group_inv modular_group (gm:int^2^2)`; `gg:int^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPEC `gg:int^2^2` MODULAR_GROUP_INV_COMPONENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPEC `gm:int^2^2` MODULAR_GROUP_INV_COMPONENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "ch1" (MP_TAC o SPECL [`gm:int^2^2`; `gg:int^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cs")] THEN
  USE_THEN "ch2" (MP_TAC o SPEC `gg:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cg")] THEN
  USE_THEN "ch2" (MP_TAC o SPEC `gm:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cm")] THEN
  ABBREV_TAC
   `et1 = group_mul modular_group (group_inv modular_group gg)
            (group_mul modular_group (group_inv modular_group gm)
               (gg:int^2^2))` THEN
  SUBGOAL_THEN
   `(et1:int^2^2) IN group_carrier modular_group /\
    &m1 divides et1$1$2 /\ &m1 divides et1$2$1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(et1:int^2^2) IN principal_congruence_subgroup m1` THEN
    SIMP_TAC[IN_PRINCIPAL_CONGRUENCE_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `m1:num`; `et1:int^2^2`] MGSP_DILATE_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "d11")
     (CONJUNCTS_THEN2 (LABEL_TAC "d22") (LABEL_TAC "E0"))))) THEN
  SUBGOAL_THEN
   `(dl:int^2^2) IN group_carrier modular_group /\
    dl IN congruence_subgroup_0 n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(dl:int^2^2) IN congruence_subgroup_0 (n * m1 EXP 2)` THEN
      SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
      UNDISCH_TAC `(dl:int^2^2) IN congruence_subgroup_0 (n * m1 EXP 2)` THEN
      MATCH_MP_TAC(SET_RULE
       `(s:A->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m1))
      (group_inv modular_group (group_mul modular_group gm gg)) =
    ring_matrix_mul integer_ring dl
      (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m1))
         (group_inv modular_group (gg:int^2^2)))`
  (LABEL_TAC "E2") THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL] THEN USE_THEN "gi" SUBST1_TAC THEN
    REWRITE_TAC[MODULAR_GROUP_MUL; INTEGER_MATRIX_MUL_ASSOC] THEN
    USE_THEN "E0" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "ch2" (MP_TAC o SPEC `et1:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cd")] THEN
  MP_TAC(ISPECL
   [`k:int`; `m1:num`; `q:num`; `f:complex->complex`; `gg:int^2^2`;
    `gm:int^2^2`; `dl:int^2^2`; `z:complex`] MGSP_FACTOR_SLASH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear
      (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m1))
         (group_inv modular_group (gg:int^2^2))) z IN upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INTEGER_MATRIX_DET_MAT2] THEN
    SUBGOAL_THEN
     `ring_matrix_det integer_ring (group_inv modular_group (gg:int^2^2)) =
      &1`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[GSYM IN_MODULAR_GROUP]; ALL_TAC] THEN
    REWRITE_TAC[INT_MUL_LID; INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO;
                INT_OF_NUM_LT] THEN
    ASM_REWRITE_TAC[LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_pairs_act q
      (ring_matrix_map (ring_of_int (integer_mod_ring q))
        (group_inv modular_group (dl:int^2^2)))
      (ml_line_pairs_base q) =
    mgs_pairs_act q
      (group_mul (general_linear_group (integer_mod_ring q))
        (ring_matrix_map (ring_of_int (integer_mod_ring q))
          (ring_mat2 (&1) (&0) (&0) (&m1)))
        (ring_matrix_map (ring_of_int (integer_mod_ring q))
          (group_inv modular_group (gg:int^2^2))))
      pr`
  (LABEL_TAC "point") THENL
   [MP_TAC(SPECL [`q:num`; `m1:num`; `dl:int^2^2`; `et1:int^2^2`]
      MGSP_FACTOR_BASE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ie" SUBST1_TAC THEN
    USE_THEN "mulq" (MP_TAC o SPECL
     [`group_mul modular_group (group_inv modular_group gg) (gm:int^2^2)`;
      `gg:int^2^2`; `ml_line_pairs_base q`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "xr" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "mulq" (MP_TAC o SPECL
     [`group_inv modular_group (gg:int^2^2)`; `gm:int^2^2`;
      `(xS:num->(int^2->bool)#(int^2->bool)) q`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "gmq" SUBST1_TAC THEN USE_THEN "hh" SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(SPEC `q:num` MGSP_PAIRS_ACTION) THEN REWRITE_TAC[group_action] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[MGSP_RED_DIAG] THEN
    MP_TAC(SPEC `q:num` MGSP_RED) THEN REWRITE_TAC[GSYM modular_group] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `n * m1 EXP 2`; `n:num`; `k:int`; `c:num->complex`;
    `c2:num->complex`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `f:complex->complex`;
    `group_inv modular_group (dl:int^2^2)`;
    `fractional_linear
      (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m1))
         (group_inv modular_group (gg:int^2^2))) z`]
   MGSP_PHI_VALUE_GEN) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "law" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  USE_THEN "point" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`modular_group`; `dl:int^2^2`] GROUP_INV_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPEC `dl:int^2^2` MODULAR_GROUP_INV_COMPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "d11" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "cs" SUBST1_TAC THEN
  USE_THEN "cd" MP_TAC THEN USE_THEN "ce" SUBST1_TAC THEN
  USE_THEN "cg" MP_TAC THEN USE_THEN "cm" MP_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let MG_S_PHI_FACTOR = prove
 (`!sq n k c c2 f q wt z x.
     FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides n)) /\ ~(n = 0) /\
     dirichlet_character n c /\
     (!y t. y IN congruence_subgroup_0 (n * (nproduct sq (\r. r)) EXP 2) /\ t
       IN upper_halfplane ==> modular_slash k y f t = c(num_of_int(y$2$2 rem
       &(n))) * f t) /\
     q IN sq /\
     (!j. coprime(j,n * (nproduct (sq DELETE q) (\r. r)) EXP 2) ==> c2 j = c j)
       /\
     group_submodule complex_ring (general_linear_group (integer_mod_ring q))
       (product_module (ml_line_pairs q) (\pr:(int^2->bool)#(int^2->bool).
       ring_module complex_ring)) (mgs_fun_act q (mgs_pairs_act q)
       (ml_line_pairs q)) wt /\
     (!t. t IN upper_halfplane
          ==> mgs_phi q (n * (nproduct (sq DELETE q) (\r. r)) EXP 2) k c2
            (ml_line_pairs q) (mgs_pairs_act q) (ml_line_pairs_base q) f t
              IN wt) /\
     z IN upper_halfplane /\ x IN mgs_pairs sq
     ==> RESTRICTION (ml_line_pairs q)
          (\pr. mgs_phi (nproduct sq (\r. r)) n k c (mgs_pairs sq)
            (mgs_pairs_acts sq) (mgs_pairs_base sq) f z
                  (\r. if r = q then pr else x r)) IN wt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c2") (CONJUNCTS_THEN2 (LABEL_TAC "wt")
      (CONJUNCTS_THEN2 (LABEL_TAC "inwt") (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN `(!r. r IN sq ==> prime r) /\ prime q` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(nproduct sq (\r:num. r),n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN ASM_SMT_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "torS")] THEN
  SUBGOAL_THEN
   `FINITE (sq DELETE (q:num)) /\ (!r. r IN sq DELETE q ==> prime r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE]; ALL_TAC] THEN
  MP_TAC(SPEC `sq DELETE (q:num)` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `coprime(q,nproduct (sq DELETE q) (\r:num. r))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN X_GEN_TAC `r:num` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nproduct sq (\r:num. r) = q * nproduct (sq DELETE q) (\r. r)`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`\r:num. r`; `sq:num->bool`; `q:num`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `m1 = nproduct (sq DELETE q) (\r:num. r)` THEN
  MP_TAC(ISPECL
   [`q * m1`; `n:num`; `mgs_pairs sq`; `mgs_pairs_acts sq`;
    `mgs_pairs_base sq`; `x:num->(int^2->bool)#(int^2->bool)`]
   MGSP_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xeq"))) THEN
  SUBGOAL_THEN
   `(gg:int^2^2) IN group_carrier modular_group /\
    group_inv modular_group gg IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    SIMP_TAC[GROUP_INV] THEN
    UNDISCH_TAC `(gg:int^2^2) IN congruence_subgroup_0 n` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (integer_mod_ring q))
      (ring_matrix_map (ring_of_int (integer_mod_ring q))
        (ring_mat2 (&1) (&0) (&0) (&m1)))
      (ring_matrix_map (ring_of_int (integer_mod_ring q))
        (group_inv modular_group (gg:int^2^2))) IN
    group_carrier(general_linear_group (integer_mod_ring q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[MGSP_RED_DIAG] THEN
    MP_TAC(SPEC `q:num` MGSP_RED) THEN REWRITE_TAC[GSYM modular_group] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear
      (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m1))
         (group_inv modular_group (gg:int^2^2))) z IN upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INTEGER_MATRIX_DET_MAT2] THEN
    SUBGOAL_THEN
     `ring_matrix_det integer_ring (group_inv modular_group (gg:int^2^2)) =
      &1`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[GSYM IN_MODULAR_GROUP]; ALL_TAC] THEN
    REWRITE_TAC[INT_MUL_LID; INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO;
                INT_OF_NUM_LT] THEN
    ASM_REWRITE_TAC[LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (ml_line_pairs q)
     (\pr. mgs_phi (q * m1) n k c (mgs_pairs sq) (mgs_pairs_acts sq)
             (mgs_pairs_base sq) f z (\r. if r = q then pr else x r)) =
    SND(product_module (ml_line_pairs q)
         (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring))
     (c(num_of_int((gg:int^2^2)$2$2 rem &n)) *
      complex_zpow (Cx(&m1)) k /
      complex_zpow
       (automorphy_factor
         (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m1))
           (group_inv modular_group gg)) z) k)
     (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
       (group_inv (general_linear_group (integer_mod_ring q))
         (group_mul (general_linear_group (integer_mod_ring q))
           (ring_matrix_map (ring_of_int (integer_mod_ring q))
             (ring_mat2 (&1) (&0) (&0) (&m1)))
           (ring_matrix_map (ring_of_int (integer_mod_ring q))
             (group_inv modular_group gg))))
       (mgs_phi q (n * m1 EXP 2) k c2 (ml_line_pairs q) (mgs_pairs_act q)
         (ml_line_pairs_base q) f
         (fractional_linear
           (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m1))
             (group_inv modular_group gg)) z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `pr:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    REWRITE_TAC[mgs_fun_act; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MLSHAP_GL_INV] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_INV_INV th]) THEN
    USE_THEN "xeq" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MGSP_PHI_FACTOR_POINT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "wt" (STRIP_ASSUME_TAC o
    REWRITE_RULE[group_submodule; SUBMODULE_GEN]) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "SND"))
        (concl th))) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "mgs_fun_act"))
        (concl th))) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

the_interface := mg_s_phi_saved_interface;;
type_invention_error := mg_s_phi_saved_tie;;
