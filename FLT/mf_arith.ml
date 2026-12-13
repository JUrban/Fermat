(* ========================================================================= *)
(* Arithmetic subgroups of SL2(Z): the Sturm bound and finite dimension. An  *)
(* arithmetic subgroup (for                                                  *)
(* subgroups of SL2(Z)) is a subgroup of finite index: G subgroup_of         *)
(* modular_group /\ FINITE (group_cosets modular_group G), with index CARD   *)
(* (group_cosets modular_group G).                                           *)
(*                                                                           *)
(*   SL2Z_ARITHMETIC_WIDTH: some T^h with h >= 1 lies in G, and then a       *)
(*   modular form for G has a q-expansion in nome (&h)                       *)
(*   (MODULAR_FORM_QEXPANSION_WIDTH).                                        *)
(*                                                                           *)
(*   SL2Z_NORM_MODULAR_FORM: the norm sl2z_norm G k f, the product of the    *)
(*   translates f | A over coset representatives, is a modular form of       *)
(*   weight CARD (group_cosets modular_group G) * k for SL2(Z).              *)
(*                                                                           *)
(*   STURM_ARITHMETIC: if T^h is in G and the coefficients of f in M_k(G) in *)
(*   nome (&h) vanish for 12 n <= h * CARD (group_cosets modular_group G) *  *)
(*   k, then f = 0 on the upper half-plane.                                  *)
(*                                                                           *)
(*   SL2Z_ARITHMETIC_MODULAR_FORMS_FINITE_DIM and                            *)
(*   SL2Z_ARITHMETIC_CUSP_FORMS_FINITE_DIM: the spaces have finite bases.    *)
(*                                                                           *)
(*   GAMMA1_SL2Z_ARITHMETIC, STURM_GAMMA1 and the finite dimension of the    *)
(*   spaces for Gamma1(N).                                                   *)
(*                                                                           *)
(* Proofs. Pigeonhole on the cosets G T^i gives the width. The right action  *)
(* of SL2(Z) permutes the cosets (SL2Z_COSETS_RMUL_PERMUTES) and (f | rep x) *)
(* | A = f | rep(x A) (SL2Z_COSET_REP_SLASH, from SL2Z_COCYCLE_IN of         *)
(* mf_parhoms.ml), so the norm is invariant, as for Gamma0(N) in             *)
(* mf_gamma0.ml. In the Sturm bound the identity coset contributes f, the    *)
(* other factors are bounded, and the norm is bounded by B |nome (&h) z|^m;  *)
(* a level-one q-expansion read in nome (&h) has the coefficients qexpand h  *)
(* (QEXPANSION_QEXPAND_WIDTH), so its coefficients a_n with h n < m vanish   *)
(* (QEXPANSION_ORDER_CONVERSE_WIDTH) and LEVEL_ONE_STURM kills the norm.     *)
(* Right cosets of Gamma1(N) are determined by the bottom row mod N          *)
(* (GAMMA1_COSET_BOTTOM_ROW).                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 37 theorems of this file are kept.  *)

needs "FLT/mf_leancore.ml";;
needs "FLT/mf_gamma0genus.ml";;
let mf_arith_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Arithmetic subgroups: subgroups of finite index in SL2(Z), their width    *)
(* at infinity, and q-expansions of width h.                                 *)
(* ------------------------------------------------------------------------- *)

(* Arithmetic subgroups, for subgroups of SL2(Z) *)

let GAMMA0_SL2Z_ARITHMETIC = prove
 (`!N. ~(N = 0)
       ==>
       (congruence_subgroup_0 N) subgroup_of modular_group /\
       FINITE (group_cosets modular_group (congruence_subgroup_0 N))`,
  SIMP_TAC[
           FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
           SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]);;

let SL2Z_ARITHMETIC_WIDTH = prove
 (`!G. G subgroup_of modular_group /\ FINITE (group_cosets modular_group G)
  ==> ?h. 1 <= h /\ ring_mat2 (&1) (&h) (&0) (&1) IN G`,
  GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(!i j. i < j
            ==>
            ~(right_coset modular_group G (ring_mat2 (&1) (&i) (&0) (&1):mat2)
              =
                  right_coset modular_group G
                      (ring_mat2 (&1) (&j) (&0) (&1):mat2)))`
  MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
           [`\i. right_coset modular_group G
            (ring_mat2 (&1) (&i) (&0) (&1):mat2)`;
                   `0..CARD(group_cosets modular_group G)`] CARD_IMAGE_INJ)
                   THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      ASM_MESON_TAC[LT_CASES];
      ALL_TAC] THEN
    REWRITE_TAC[CARD_NUMSEG; SUB_0] THEN
    MATCH_MP_TAC(ARITH_RULE `y <= n ==> ~(y = n + 1)`) THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_GROUP_COSETS] THEN
    MESON_TAC[MODULAR_GROUP_TRANSLATION];
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC))] THEN
  EXISTS_TAC `j - i:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
         [`G:mat2->bool`; `(ring_mat2 (&1) (&j) (&0) (&1):mat2)`;
          `(ring_mat2 (&1) (&i) (&0) (&1):mat2)`]
         SL2Z_COSET_EQ) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION; GSYM MAT2_TPOW_NEG;
                  GSYM MAT2_TPOW_ADD] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; INT_SUB]);;

let MODULAR_FORM_TPOW_PERIODIC = prove
 (`!k G f h z. ring_mat2 (&1) (&h) (&0) (&1) IN G /\ modular_form k G f /\
  z IN upper_halfplane
               ==> f(z + Cx(&h)) = f z`,
  REWRITE_TAC[MODULAR_FORM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
                [`(ring_mat2 (&1) (&h) (&0) (&1):mat2)`; `z:complex`] o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[SLASH_TPOW; int_of_num_th]);;

let MODULAR_FORM_QEXPANSION_WIDTH = prove
 (`!k G f h.
        1 <= h /\ ring_mat2 (&1) (&h) (&0) (&1) IN G /\ modular_form k G f
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&h) f n * nome (&h) z pow n) sums f z)
                    (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC QCOEFF THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC];
    ASM_MESON_TAC[MODULAR_FORM_TPOW_PERIODIC];
    UNDISCH_TAC `modular_form k G f` THEN REWRITE_TAC[MODULAR_FORM] THEN
    MESON_TAC[SLASH_ID; MAT2_ID_IN_SL2Z]]);;

(* qexp1 for a form on any G containing T: the helper of the
   q-expansion theorems below *)

let QEXP1_MODULAR_FORM_TPOW = prove
 (`!k G f. ring_mat2 (&1) (&1) (&0) (&1) IN G /\ modular_form k G f
  ==> qexp1 f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[qexp1] THEN
  MATCH_MP_TAC MODULAR_FORM_QEXPANSION_WIDTH THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN
  ASM_REWRITE_TAC[LE_REFL]);;

let MODULAR_FORM_QCOEFF_UOP = prove
 (`!k G f p n.
     1 <= k /\ ring_mat2 (&1) (&1) (&0) (&1) IN G /\ modular_form k G f /\
         ~(p = 0)
     ==> qcoefficient (&1) (uop p k f) n = qcoefficient (&1) f (n * p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW];
    ASM_SIMP_TAC[UOP_QCOEFF_QEXP1] THEN REWRITE_TAC[MULT_SYM]]);;


let MODULAR_FORM_UOP_ADD_DIAG_EIGEN_DILATE =
  let UOP_ADD_DIAG_EIGEN_GEN = prove
   (`!k G f e p c.
          1 <= k /\ (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
              modular_form k G f /\
              ~(p = 0) /\
          (!n. qcoefficient (&1) f (p * n) +
               e * Cx(&p) pow (k - 1) *
               (if p divides n then qcoefficient (&1) f (n DIV p) else Cx(&0))
                   =
               c * qcoefficient (&1) f n)
          ==> !z. z IN upper_halfplane
                  ==> uop p k f z +
                      e * Cx(&p) pow (k - 1) *
                      f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2)
                        z) =
                      c * f z`,
    REPEAT GEN_TAC THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(LABEL_TAC "rel") THEN
    SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
     [ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW]; ALL_TAC] THEN
    SUBGOAL_THEN `qexp1 (uop p k f)` ASSUME_TAC THENL
     [REWRITE_TAC[qexp1] THEN ASM_SIMP_TAC[UOP_QCOEFF_QEXP1] THEN
      MATCH_MP_TAC UOP_QEXPANSION_SERIES THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[qexp1];
      ALL_TAC] THEN
    SUBGOAL_THEN `qexp1
        (\z. f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MOEBIUS_HECKE_DIAG_MATRIX; QEXP1_DILATE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`uop p k f`;
                   `\z.
                       (f:complex->complex)(fractional_linear
                           (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)`;
                   `Cx(&1)`; `e * Cx(&p) pow (k - 1)`] QCOEFF_QEXP1_LINEAR) THEN
    MP_TAC(ISPECL [`uop p k f`;
                   `\z.
                       (f:complex->complex)(fractional_linear
                           (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)`;
                   `Cx(&1)`; `e * Cx(&p) pow (k - 1)`] QEXP1_LINEAR) THEN
    MP_TAC(ISPECL [`f:complex->complex`; `f:complex->complex`;
                   `c:complex`; `Cx(&0)`] QCOEFF_QEXP1_LINEAR) THEN
    MP_TAC(ISPECL [`f:complex->complex`; `f:complex->complex`;
                   `c:complex`; `Cx(&0)`] QEXP1_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\z. uop p k f z +
           (e * Cx(&p) pow (k - 1)) *
               f(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)`;
      `\z. c * (f:complex->complex) z`] QCOEFF_EQ_QEXP1) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[UOP_QCOEFF_QEXP1; QCOEFF_COMP_HECKE_DIAG_MATRIX;
                   qexpand] THEN
      X_GEN_TAC `n:num` THEN USE_THEN "rel" (MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC];
      SIMP_TAC[COMPLEX_MUL_ASSOC]]) in
  let QEXPAND_EIGEN_REL = prove
   (`!(a:num->complex) d l e K c.
        ~(d = 0) /\ ~(l = 0) /\ coprime(l,d) /\
        (!n. a(l * n) + e * K * (if l divides n then a(n DIV l) else Cx(&0)) =
             c * a n)
        ==> !n. qexpand d a (l * n) +
                e * K *
                (if l divides n then qexpand d a (n DIV l) else Cx(&0)) =
                c * qexpand d a n`,
    REPEAT GEN_TAC THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(LABEL_TAC "rel") THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[qexpand] THEN BETA_TAC THEN
    ASM_CASES_TAC `(d:num) divides n` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      SUBGOAL_THEN `(d:num) divides l * d * m /\ d divides d * m`
       (fun th -> REWRITE_TAC[th]) THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
      SUBGOAL_THEN `((l:num) * d * m) DIV d = l * m /\ (d * m) DIV d = m`
       (fun th -> REWRITE_TAC[th]) THENL
       [CONJ_TAC THENL
         [SUBGOAL_THEN `(l:num) * d * m = d * (l * m)` SUBST1_TAC THENL
           [REWRITE_TAC[MULT_AC]; ASM_SIMP_TAC[DIV_MULT]];
          ASM_SIMP_TAC[DIV_MULT]];
        ALL_TAC] THEN
      ASM_CASES_TAC `(l:num) divides m` THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
          REWRITE_RULE[divides]) THEN
        USE_THEN "rel" (MP_TAC o SPEC `(l:num) * j`) THEN
        SUBGOAL_THEN
         `((d:num) * l * j) DIV l = d * j /\ (d * j) DIV d = j /\
          (l * j) DIV l = j`
         (fun th -> REWRITE_TAC[th]) THENL
         [REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[DIV_MULT] THEN NO_TAC) THEN
          SUBGOAL_THEN `(d:num) * l * j = l * (d * j)` SUBST1_TAC THENL
           [REWRITE_TAC[MULT_AC]; ASM_SIMP_TAC[DIV_MULT]];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(l:num) divides d * l * j /\ (d:num) divides d * j /\
          l divides l * j`
         (fun th -> REWRITE_TAC[th]) THEN
        CONV_TAC NUMBER_RULE;
        USE_THEN "rel" (MP_TAC o SPEC `m:num`) THEN
        SUBGOAL_THEN `~((l:num) divides d * m)`
         (fun th -> ASM_REWRITE_TAC[th]) THEN
        ASM_MESON_TAC[COPRIME_DIVPROD]];
      SUBGOAL_THEN `~((d:num) divides l * n)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[COPRIME_DIVPROD; COPRIME_SYM]; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[DIV_MULT] THEN
      SUBGOAL_THEN `~((d:num) divides j)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      ASM_MESON_TAC[DIVIDES_LMUL]]) in
  prove
   (`!k G H f h e l d.
          1 <= k /\ (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
              modular_form k G f /\
          (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN H /\ modular_form k H h /\
          ~(l = 0) /\ ~(d = 0) /\ coprime(l,d) /\
          (!z. z IN upper_halfplane
           ==> h z =
               f(fractional_linear (ring_mat2 (&d) (&0) (&0) (&1):mat2) z)) /\
          (!n. qcoefficient (&1) f (l * n) +
               e * Cx(&l) pow (k - 1) *
               (if l divides n then qcoefficient (&1) f (n DIV l) else Cx(&0))
                   =
               qcoefficient (&1) f l * qcoefficient (&1) f n)
          ==> !z. z IN upper_halfplane
                  ==> uop l k h z +
                      e * Cx(&l) pow (k - 1) *
                      h(fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                        z) =
                      qcoefficient (&1) f l * h z`,
    REPEAT GEN_TAC THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(LABEL_TAC "rel") THEN
    SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
     [ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW]; ALL_TAC] THEN
    SUBGOAL_THEN `qcoefficient (&1) h =
        qexpand d (qcoefficient (&1) f)` ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `qcoefficient (&1)
           (\z.
            (f:complex->complex)(fractional_linear
                                 (ring_mat2 (&d) (&0) (&0) (&1):mat2) z))`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN BETA_TAC THEN
        ASM_MESON_TAC[];
        MATCH_MP_TAC QCOEFF_COMP_HECKE_DIAG_MATRIX THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC UOP_ADD_DIAG_EIGEN_GEN THEN
    W(fun (asl,w) -> EXISTS_TAC
        (find (fun v -> fst(dest_var v) = "H")
              (freesl(map (concl o snd) asl)))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QEXPAND_EIGEN_REL THEN
    ASM_REWRITE_TAC[]);;

let MODULAR_FORM_EQ_QCOEFF = prove
 (`!k G f g.
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\ modular_form k G f /\
         modular_form k G g /\
     (!n. qcoefficient (&1) f n = qcoefficient (&1) g n)
     ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC QCOEFF_EQ_QEXP1 THEN
  ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW]);;

(* ------------------------------------------------------------------------- *)
(* Coset representatives, the right action of SL2(Z) on the cosets, and      *)
(* the norm of a form for an arithmetic subgroup down to level one.          *)
(* ------------------------------------------------------------------------- *)

let SL2Z_COSET_REP_COSET = prove
 (`!G g. G subgroup_of modular_group /\ g IN group_carrier modular_group
         ==> sl2z_coset_rep G (right_coset modular_group G g) IN
             group_carrier modular_group /\
             ?h. h IN G /\
                 g = ring_matrix_mul integer_ring h
                       (sl2z_coset_rep G (right_coset modular_group G g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`G:mat2->bool`; `right_coset modular_group G g`]
         SL2Z_COSET_REP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_GROUP_COSETS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`sl2z_coset_rep G (right_coset modular_group G g)`,`r:mat2`) THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_matrix_mul integer_ring (g:mat2) (mat2_adj r)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`G:mat2->bool`; `g:mat2`; `r:mat2`] SL2Z_COSET_EQ) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[SL2Z_DET; MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_RID]]);;

let SL2Z_COSET_REP_ID = prove
 (`!G. G subgroup_of modular_group
       ==> sl2z_coset_rep G
           (right_coset modular_group G (ring_matrix_1 integer_ring)) IN G`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`G:mat2->bool`; `(ring_matrix_1 integer_ring:mat2)`]
         SL2Z_COSET_REP_COSET) THEN
  ASM_REWRITE_TAC[MAT2_ID_IN_SL2Z] THEN
  SPEC_TAC(`sl2z_coset_rep G
           (right_coset modular_group G
            (ring_matrix_1 integer_ring))`,`r:mat2`)
           THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBGROUP_SL2Z) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (h:mat2) = &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SL2Z_DET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `r = mat2_adj h` SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring (mat2_adj h) h) (r:mat2)` THEN
        CONJ_TAC THENL
     [SIMP_TAC[MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_LID; ASSUME
               `ring_matrix_det integer_ring (h:mat2) = &1`];
      REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      UNDISCH_TAC `ring_matrix_1 integer_ring =
          ring_matrix_mul integer_ring (h:mat2) r` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[INTEGER_MATRIX_MUL_RID]];
    ASM_SIMP_TAC[]]);;

let SL2Z_COSETS_RMUL_INJ = prove
 (`!x y A. A IN group_carrier modular_group /\
             right_coset modular_group x A = right_coset modular_group y A
             ==> x = y`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    AP_TERM `\u. right_coset modular_group u (mat2_adj A)`) THEN
  ASM_SIMP_TAC[SL2Z_COSET_RMUL_MUL; SL2Z_DET; MAT2_MUL_ADJ_RIGHT;
               SL2Z_COSET_RMUL_ID]);;

let SL2Z_COSETS_RMUL_PERMUTES = prove
 (`!G A. G SUBSET group_carrier modular_group /\
  FINITE(group_cosets modular_group G) /\ A IN group_carrier modular_group
         ==> IMAGE (\x. right_coset modular_group x A)
             (group_cosets modular_group G) =
             group_cosets modular_group G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[SL2Z_COSETS_RMUL];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SL2Z_COSETS_RMUL_INJ]]);;

let SL2Z_COSET_REP_SLASH = prove
 (`!G k f A x z.
        G subgroup_of modular_group /\ modular_form k G f /\
        x IN group_cosets modular_group G /\
            A IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash (&k) A (modular_slash (&k) (sl2z_coset_rep G x) f) z
            =
            modular_slash (&k)
                (sl2z_coset_rep G (right_coset modular_group x A))
                f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sl2z_coset_rep G x IN
      group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[SL2Z_COSET_REP]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL_SL2Z] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SL2Z_COSET_REP o
    check
    (fun th -> concl th = `(x:mat2->bool) IN group_cosets modular_group G`))
    THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th])) THEN
  ASM_SIMP_TAC[SL2Z_COSET_RIGHT_COSET; SUBGROUP_SL2Z] THEN
  MP_TAC(SPECL
         [`G:mat2->bool`; `ring_matrix_mul integer_ring (sl2z_coset_rep G x)
          (A:mat2)`]
         SL2Z_COSET_REP_COSET) THEN
  ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z] THEN
  SPEC_TAC(`sl2z_coset_rep G (right_coset modular_group G
                     (ring_matrix_mul integer_ring (sl2z_coset_rep G x)
                      A))`,`r:mat2`) THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(h:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear r z IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[SL2Z_DET; INT_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_slash (&k) h f (fractional_linear r z) =
      f(fractional_linear r z)` ASSUME_TAC THENL
   [UNDISCH_TAC `modular_form k G f` THEN REWRITE_TAC[MODULAR_FORM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SLASH_MUL_SL2Z] THEN
  GEN_REWRITE_TAC LAND_CONV [SLASH_APPLY] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SLASH_APPLY]);;

let sl2z_norm = new_definition
 `sl2z_norm (G:mat2->bool) k f z =
    cproduct (group_cosets modular_group G)
        (\x. modular_slash (&k) (sl2z_coset_rep G x) f z)`;;

let SL2Z_NORM_MODULAR_FORM = prove
 (`!G k f.
  (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G)) /\
      modular_form k G f
           ==> modular_form (CARD (group_cosets modular_group G) * k)
               (group_carrier modular_group) (sl2z_norm G k f)`,
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(G:mat2->bool) SUBSET
      group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_SL2Z]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sl2z_norm G k f =
    \z. cproduct (group_cosets modular_group G)
        (\x. modular_slash (&k) (sl2z_coset_rep G x) f z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; sl2z_norm]; ALL_TAC] THEN
  REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN ASM_REWRITE_TAC[ETA_AX] THEN
    X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP SL2Z_COSET_REP) THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
      ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC]];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[SLASH_CPRODUCT; ETA_AX] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `cproduct (group_cosets modular_group G)
        ((\x. modular_slash (&k) (sl2z_coset_rep G x) f z) o
         (\x. right_coset modular_group x A))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `x:mat2->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC SL2Z_COSET_REP_SLASH THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`\x. right_coset modular_group x A`;
                     `\x. modular_slash (&k) (sl2z_coset_rep G x) f z`;
                     `group_cosets modular_group G`] CPRODUCT_IMAGE) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[SL2Z_COSETS_RMUL_INJ]; ALL_TAC] THEN
      ASM_SIMP_TAC[SL2Z_COSETS_RMUL_PERMUTES] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
    MATCH_MP_TAC BOUNDED_AT_INFINITY_CPRODUCT THEN ASM_REWRITE_TAC[ETA_AX] THEN
    X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `modular_form k G f` THEN
    REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[SL2Z_COSET_REP]]);;

let SL2Z_NORM_SPLIT = prove
 (`!G k f z.
  (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G)) /\
      modular_form k G f /\ z IN upper_halfplane
             ==> sl2z_norm G k f z =
                 f z * cproduct (group_cosets modular_group G DELETE
                                 right_coset modular_group G
                                     (ring_matrix_1 integer_ring))
                                (\x. modular_slash (&k) (sl2z_coset_rep G x) f
                                 z)`,
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[sl2z_norm] THEN
  MP_TAC(ISPECL
         [`\x. modular_slash (&k) (sl2z_coset_rep G x) f z`; `group_cosets
          modular_group G`;
                 `right_coset modular_group G (ring_matrix_1 integer_ring)`]
    CPRODUCT_DELETE_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_GROUP_COSETS] THEN MESON_TAC[MAT2_ID_IN_SL2Z];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `modular_form k G f` THEN REWRITE_TAC[MODULAR_FORM] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SL2Z_COSET_REP_ID]);;

(* ------------------------------------------------------------------------- *)
(* The Sturm bound and finite dimension for arithmetic subgroups, and        *)
(* Gamma1(N) as an arithmetic subgroup.                                      *)
(* ------------------------------------------------------------------------- *)

let QEXPANSION_QEXPAND_WIDTH = prove
 (`!N f a z.
        ~(N = 0) /\ ((\n. a n * nome (&1) z pow n) sums f z) (from 0)
        ==> ((\m. qexpand N a m * nome (&N) z pow m) sums f z) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. (a:num->complex) n * nome (&1) z pow n`;
                 `(f:complex->complex) z`; `N:num`] SUMS_DILATE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[qexpand] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO] THEN
  ASM_SIMP_TAC[QNOME_1_POW; COMPLEX_POW_POW] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]);;

let QEXPANSION_ORDER_CONVERSE_WIDTH = prove
 (`!N f a m c B.
        ~(N = 0) /\
        (!z. z IN upper_halfplane
             ==> ((\n. a n * nome (&1) z pow n) sums f z) (from 0)) /\
        (!z. c <= Im z ==> norm(f z) <= B * norm(nome (&N) z) pow m)
        ==> !n. N * n < m ==> a n = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&N`; `f:complex->complex`; `qexpand N a`; `m:num`;
                 `c:real`; `B:real`] QEXPANSION_ORDER_CONVERSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; QEXPANSION_QEXPAND_WIDTH];
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N * n:num`) THEN
    ASM_REWRITE_TAC[qexpand] THEN
    SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL] THEN ASM_SIMP_TAC[DIV_MULT]]);;

let STURM_ARITHMETIC = prove
 (`!G k f h.
        (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G))
            /\ 1 <= h /\ ring_mat2 (&1) (&h) (&0) (&1) IN G /\
        modular_form k G f /\
        (!n. 12 * n <= h * CARD (group_cosets modular_group G) * k
         ==> qcoefficient (&h) f n = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `m =
      (h * CARD (group_cosets modular_group G) * k) DIV 12 + 1` THEN
  SUBGOAL_THEN
   `(!n. n < m ==> 12 * n <= h * CARD (group_cosets modular_group G) * k) /\
    (!n. 12 * n <= h * CARD (group_cosets modular_group G) * k ==> n < m)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    MP_TAC(SPECL [`h * CARD (group_cosets modular_group G) * k`; `12`]
           DIVISION) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `f:complex->complex`; `h:num`]
         MODULAR_FORM_QEXPANSION_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&h`; `f:complex->complex`; `qcoefficient (&h) f`; `m:num`]
    QEXPANSION_ORDER_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `B:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
         [`\x. modular_slash (&k) (sl2z_coset_rep G x) (f:complex->complex)`;
                 `group_cosets modular_group G DELETE
                     right_coset modular_group G (ring_matrix_1 integer_ring)`]
    BOUNDED_AT_INFINITY_CPRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
    X_GEN_TAC `x:mat2->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC `modular_form k G f` THEN
    REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP SL2Z_COSET_REP);
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` (X_CHOOSE_TAC `c2:real`)) THEN
  SUBGOAL_THEN
   `!z. max (&1) (max c1 c2) <= Im z
        ==> norm(sl2z_norm G k f z) <= (B * B2) * norm(nome (&h) z) pow m`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:complex) IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SL2Z_NORM_SPLIT; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(B * norm(nome (&h) z) pow m) * B2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_MUL_AC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form (CARD (group_cosets modular_group G) * k)
      (group_carrier modular_group) (sl2z_norm G k f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SL2Z_NORM_MODULAR_FORM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
         [`h:num`; `sl2z_norm G k f`; `qcoefficient (&1) (sl2z_norm G k f)`;
                 `m:num`; `max (&1) (max c1 c2)`; `(B:real) * B2`]
    QEXPANSION_ORDER_CONVERSE_WIDTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MODULAR_FORM_LEVEL_ONE_QEXPANSION THEN
    EXISTS_TAC `CARD (group_cosets modular_group G) * k` THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> sl2z_norm G k f z = Cx(&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC LEVEL_ONE_STURM THEN
    EXISTS_TAC `CARD (group_cosets modular_group G) * k` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `12 * (h * n) = h * (12 * n)` SUBST1_TAC THENL
     [ARITH_TAC; ASM_REWRITE_TAC[LE_MULT_LCANCEL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`\x. modular_slash (&k) (sl2z_coset_rep G x) (f:complex->complex)`;
                 `group_cosets modular_group G`; `upper_halfplane`]
                 HOLOMORPHIC_CPRODUCT_EQ_0) THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ii:complex` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP SL2Z_COSET_REP) THEN
        SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
        MATCH_MP_TAC MODULAR_FORM_HOLOMORPHIC THEN
        MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[GSYM sl2z_norm]];
    DISCH_THEN(X_CHOOSE_THEN `x:mat2->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC SLASH_EQ_0 THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `sl2z_coset_rep G x`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP SL2Z_COSET_REP)]);;

let QCOEFF_WIDTH_LINEAR = prove
 (`!G k h f g a b.
        1 <= h /\ ring_mat2 (&1) (&h) (&0) (&1) IN G /\
        modular_form k G f /\ modular_form k G g
        ==> qcoefficient (&h) (\z. a * f z + b * g z) =
            (\n. a * qcoefficient (&h) f n + b * qcoefficient (&h) g n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  CONJ_TAC THENL [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
    MODULAR_FORM_QEXPANSION_WIDTH) THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN ASM_REWRITE_TAC[]);;

let FDIMLE_MODULAR_ARITHMETIC = prove
 (`!G k h.
        (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G))
            /\ 1 <= h /\ ring_mat2 (&1) (&h) (&0) (&1) IN G
        ==> fdimle ((h * CARD (group_cosets modular_group G) * k) DIV 12 + 1)
                   {f | modular_form k G f}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fdimle; IN_ELIM_THM] THEN
  EXISTS_TAC `qcoefficient (&h)` THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_WIDTH_LINEAR THEN
    MAP_EVERY EXISTS_TAC [`G:mat2->bool`; `k:num`] THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC STURM_ARITHMETIC THEN
    MAP_EVERY EXISTS_TAC [`G:mat2->bool`; `k:num`; `h:num`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `n <= m ==> n < m + 1`) THEN
    ASM_SIMP_TAC[LE_RDIV_EQ; ARITH_EQ]]);;

let SL2Z_ARITHMETIC_MODULAR_FORMS_FINITE_DIM = prove
 (`!G k. G subgroup_of modular_group /\ FINITE (group_cosets modular_group G)
  ==> fspace_finite_dim {f | modular_form k G f}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC o
    MATCH_MP SL2Z_ARITHMETIC_WIDTH) THEN
  MATCH_MP_TAC FSPACE_FDIMLE_FINITE_DIM THEN
  EXISTS_TAC `(h * CARD (group_cosets modular_group G) * k) DIV 12 + 1` THEN
  ASM_SIMP_TAC[FDIMLE_MODULAR_ARITHMETIC] THEN
  MATCH_MP_TAC FSPACE_MODULAR_FORM THEN
  ASM_MESON_TAC[SUBGROUP_SL2Z]);;

let SL2Z_ARITHMETIC_CUSP_FORMS_FINITE_DIM = prove
 (`!G k. G subgroup_of modular_group /\ FINITE (group_cosets modular_group G)
  ==> fspace_finite_dim {f | cusp_form k G f}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC o
    MATCH_MP SL2Z_ARITHMETIC_WIDTH) THEN
  MATCH_MP_TAC FSPACE_FDIMLE_FINITE_DIM THEN
  EXISTS_TAC `(h * CARD (group_cosets modular_group G) * k) DIV 12 + 1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FSPACE_CUSP_FORM THEN
    ASM_MESON_TAC[SUBGROUP_SL2Z];
    MATCH_MP_TAC FDIMLE_SUBSET THEN
    EXISTS_TAC `{f | modular_form k G f}` THEN
    ASM_SIMP_TAC[FDIMLE_MODULAR_ARITHMETIC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; CUSP_FORM_IMP_MODULAR_FORM]]);;

let GAMMA1_COSET_BOTTOM_ROW = prove
 (`!N a b c d a' b' c' d'.
        ring_mat2 a b c d IN group_carrier modular_group /\
            ring_mat2 a' b' c' d' IN group_carrier modular_group /\
        (c == c') (mod &N) /\ (d == d') (mod &N)
        ==> right_coset modular_group (congruence_subgroup_1 N)
            (ring_mat2 a b c d) =
            right_coset modular_group (congruence_subgroup_1 N)
                (ring_mat2 a' b' c' d')`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SL2Z_COSET_EQ; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj; IN_GAMMA1] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP_MAT2]) THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a * d - b * c:int = &1` THEN
    UNDISCH_TAC `a' * d' - b' * c':int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `(c:int == c') (mod &N)` THEN
    UNDISCH_TAC `(d:int == d') (mod &N)` THEN INTEGER_TAC;
    UNDISCH_TAC `a * d - b * c:int = &1` THEN
    UNDISCH_TAC `(c:int == c') (mod &N)` THEN
    UNDISCH_TAC `(d:int == d') (mod &N)` THEN INTEGER_TAC;
    UNDISCH_TAC `a' * d' - b' * c':int = &1` THEN
    UNDISCH_TAC `(c:int == c') (mod &N)` THEN
    UNDISCH_TAC `(d:int == d') (mod &N)` THEN INTEGER_TAC]);;

let GAMMA1_SL2Z_ARITHMETIC = prove
 (`!N. ~(N = 0)
  ==> (congruence_subgroup_1 N) subgroup_of modular_group /\
      FINITE (group_cosets modular_group (congruence_subgroup_1 N))`,
  SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
           SUBGROUP_OF_CONGRUENCE_SUBGROUP_1]);;

let GAMMA1_MODULAR_FORMS_FINITE_DIM = prove
 (`!N k. ~(N = 0)
  ==> fspace_finite_dim {f | modular_form k (congruence_subgroup_1 N) f}`,
  SIMP_TAC[SL2Z_ARITHMETIC_MODULAR_FORMS_FINITE_DIM; GAMMA1_SL2Z_ARITHMETIC]);;

let GAMMA1_CUSP_FORMS_FINITE_DIM = prove
 (`!N k. ~(N = 0)
  ==> fspace_finite_dim {f | cusp_form k (congruence_subgroup_1 N) f}`,
  SIMP_TAC[SL2Z_ARITHMETIC_CUSP_FORMS_FINITE_DIM; GAMMA1_SL2Z_ARITHMETIC]);;
the_interface := mf_arith_saved_interface;;
