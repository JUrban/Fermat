(* ========================================================================= *)
(* The exchange automorphism of the curve X_H(M;l) for a prime l not         *)
(* dividing M.                                                               *)
(*                                                                           *)
(* Let G' = Gamma_H(M) INTER Gamma_0(M l). For g in Gamma_0(M) with l        *)
(* dividing its lower right entry the matrix g diag(l,1) normalizes G', its  *)
(* adjugate is again of this form, and a nonzero integer multiple of the     *)
(* slash by it of a form of even weight with integral q-expansion has an     *)
(* integral q-expansion. Hence f/g |-> (f|W)/(g|W) is an automorphism of the *)
(* rational function field of G' (EXISTS_EXCHANGE_AUT_XH). For               *)
(* W = [1 t; M l d0] diag(l,1) with l d0 - M t = 1 it sends a function x of  *)
(* Gamma_H(M) to x(q^l) and x(q^l) to the diamond translate <l> x. Its base  *)
(* change to an algebraically closed field k exchanges the two Hecke         *)
(* embeddings up to the diamond automorphism                                 *)
(* (EXISTS_ALGEQUIV_ATKIN_LEHNER_HECKE_ALPHA_BETA_H_BAR); the case of the    *)
(* trivial subgroup is EXISTS_ALGEQUIV_X1X0_FUNCTION_FIELD_C_ATKIN_LEHNER.   *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 18 theorems of this file are kept.  *)

let mg_ops_exchange_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ops_posdet.ml";;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
needs "FLT/modcurve_starbank.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/mf_zetaeven.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/cyclotomicembed.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/mf_cyclofixed.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/mf_qcoeffadjoin.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/mf_qcoeffdvd.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/modcurve_alintegral.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_joins.ml";;
type_invention_error := true;;

let mg_ops_exchange_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* A variant of prove without its test on the hypotheses of the result (the  *)
(* theorems that are proved with it have none).                              *)

let mg_ops_exchange_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ -> failwith "mg_ops_exchange_prove: justification failed";;

(* ------------------------------------------------------------------------- *)
(* Modular forms under subgroups and scalar matrices.                        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_SLASH_INVARIANT = prove
 (`!k G (f:complex->complex) am z.
     modular_form k G f /\ am IN G /\ z IN upper_halfplane
         ==> modular_slash (&k) am f z = f z`,
  REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`am:mat2`; `z:complex`]) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID]);;

let MODULAR_FORM_SUBGROUP = prove
 (`!k G G' (f:complex->complex).
     modular_form k G f /\ G' SUBSET G ==> modular_form k G' f`,
  REWRITE_TAC[MODULAR_FORM_ALT] THEN MESON_TAC[MODULAR_FORM_MULT_SUBSET]);;

(* The slash by g diag(l,1) is the slash by g followed by z |-> l z.         *)

let SLASH_HECKE_DIAG_COMPOSE = prove
 (`!l k (gg:mat2) (f:complex->complex).
     modular_slash (&k)
         (ring_matrix_mul integer_ring gg (ring_mat2 (&l) (&0) (&0) (&1))) f =
     (\z. modular_slash (&k) gg f
      (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1)) z))`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2;
              SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2] THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_MUL_RID; INT_ADD_RID; INT_ADD_LID;
              INT_MUL_LZERO] THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_LID; COMPLEX_ADD_RID; COMPLEX_DIV_1;
              COMPLEX_MUL_ASSOC]);;

(* The slash by a scalar multiple of a matrix.                               *)

let SLASH_SCALAR_MUL = prove
 (`!k n a b c d (f:complex->complex) z.
     ~(n = 0)
     ==> modular_slash (&k) (ring_mat2 (&n * a) (&n * b) (&n * c) (&n * d)) f z
         =
         inv(Cx(&n) pow k) * modular_slash (&k) (ring_mat2 a b c d) f z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
              int_mul_th; int_of_num_th;
              CX_MUL] THEN
  SUBGOAL_THEN `~(Cx(&n) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SPEC_TAC(`Cx(&n)`,`e:complex`) THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_RING
   `(e * p) * z + e * q = e * (p * z + q):complex`] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_INV_MUL; complex_div;
              GSYM COMPLEX_MUL_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The matrices g diag(l,1), g in Gamma_0(M) with l dividing d(g).           *)
(* ------------------------------------------------------------------------- *)

let EXCHANGE_MATRIX_DET = prove
 (`!M l gg. gg IN congruence_subgroup_0 M
           ==> ring_matrix_det integer_ring
               (ring_matrix_mul integer_ring gg
                (ring_mat2 (&l) (&0) (&0) (&1))) = &l`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2;
              INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  CONV_TAC INT_RING);;

(* The adjugate is again of this form.                                       *)

let EXCHANGE_MATRIX_ADJ = prove
 (`!M l gg. gg IN congruence_subgroup_0 M /\ (&l:int) divides gg$2$2
           ==> ?g'. g' IN congruence_subgroup_0 M /\ (&l:int) divides g'$2$2 /\
                    mat2_adj
                        (ring_matrix_mul integer_ring gg
                         (ring_mat2 (&l) (&0) (&0) (&1))) =
                    ring_matrix_mul integer_ring g'
                        (ring_mat2 (&l) (&0) (&0) (&1))`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT]
  THEN
  MAP_EVERY X_GEN_TAC
   [`M:num`; `l:num`; `x:int`; `y:int`; `u:int`; `v:int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `v':int` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [int_divides]) THEN
  EXISTS_TAC `(ring_mat2 v' (--y) (--u) (&l * x):mat2)` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT; mat2_adj;
              INTEGER_MATRIX_MUL_MAT2; 
              MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [UNDISCH_TAC `x * &l * v' - y * u:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `(&M:int) divides u` THEN CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE]);;

(* It normalizes Gamma_H(M) INTER Gamma_0(M l).                              *)

let GAMMAH_INTER_GAMMA0_EXCHANGE_CONJ = prove
 (`!M (H:num->bool) l gg am.
     gg IN congruence_subgroup_0 M /\ (&l:int) divides gg$2$2 /\
     am IN gammaH M H INTER congruence_subgroup_0 (M * l)
     ==> ?bm. bm IN gammaH M H INTER congruence_subgroup_0 (M * l) /\
             ring_matrix_mul integer_ring
                 (ring_matrix_mul integer_ring gg
                  (ring_mat2 (&l) (&0) (&0) (&1))) am =
             ring_matrix_mul integer_ring bm
                 (ring_matrix_mul integer_ring gg
                  (ring_mat2 (&l) (&0) (&0) (&1)))`,
  REWRITE_TAC[FORALL_MAT2; IN_INTER] THEN
  REWRITE_TAC[IN_GAMMAH; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2;
              GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC
   [`M:num`; `H:num->bool`; `l:num`; `x:int`; `y:int`; `u:int`; `v:int`;
    `a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?t:int. c = (&M * &l) * t` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_divides]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  EXISTS_TAC
   `(ring_mat2 ((x * a + y * (&M * t)) * v - (x * (&l * b) + y * d) * u)
     ((x * (&l * b) + y * d) * x - (x * a + y * (&M * t)) * y)
         ((u * a + v * (&M * t)) * v - (u * (&l * b) + v * d) * u)
             ((u * (&l * b) + v * d) * x - (u * a + v * (&M * t)) * y):mat2)`
             THEN
  REWRITE_TAC[IN_GAMMAH; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
              GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [UNDISCH_TAC `(x:int) * v - y * u = &1` THEN
    UNDISCH_TAC `(a:int) * d - b * (&M * &l) * t = &1` THEN
    CONV_TAC INT_RING;
    EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x:int) * v - y * u = &1`; `(&M:int) divides u`;
      `((d:int) == &h) (mod &M)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC [`(&M:int) divides u`; `(&l:int) divides v`] THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The slash by g diag(l,1) on the forms of Gamma_H(M) INTER Gamma_0(M l).   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_EXCHANGE_SLASH = prove
 (`!M (H:num->bool) l k (f:complex->complex) gg.
     ~(l = 0) /\
         modular_form k (gammaH M H INTER congruence_subgroup_0 (M * l)) f /\
     gg IN congruence_subgroup_0 M /\ (&l:int) divides gg$2$2
     ==> modular_form k (gammaH M H INTER congruence_subgroup_0 (M * l))
           (modular_slash (&k)
            (ring_matrix_mul integer_ring gg (ring_mat2 (&l) (&0) (&0) (&1)))
                f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `gammaH M H INTER congruence_subgroup_0 (M * l)`;
                 `gammaH M H INTER congruence_subgroup_0 (M * l)`;
                 `ring_matrix_mul integer_ring (gg:mat2)
                     (ring_mat2 (&l) (&0) (&0) (&1):mat2)`;
                     `f:complex->complex`]
         MODULAR_FORM_SLASH_CONJ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`M:num`; `l:num`; `gg:mat2`] EXCHANGE_MATRIX_DET) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
      MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET_TRANS; INTER_SUBSET];
      MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET_TRANS; INTER_SUBSET];
      X_GEN_TAC `am:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMAH_INTER_GAMMA0_EXCHANGE_CONJ THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;

(* In even weight a nonzero integer multiple of the slashed form has an      *)
(* integral q-expansion.                                                     *)

let EXCHANGE_SLASH_INTEGRAL_EVEN = prove
 (`!M (H:num->bool) l k (f:complex->complex) p gg.
     ~(M = 0) /\ ~(l = 0) /\ 1 IN H /\ EVEN k /\
     modular_form k (gammaH M H INTER congruence_subgroup_0 (M * l)) f /\
     is_integral_qexp f p /\ gg IN congruence_subgroup_0 M /\
         (&l:int) divides gg$2$2
     ==> ?D p1. ~(D = &0) /\
                is_integral_qexp
                 (\z. Cx(real_of_int D) *
                      modular_slash (&k)
                          (ring_matrix_mul integer_ring gg
                           (ring_mat2 (&l) (&0) (&0) (&1))) f z) p1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `l:num`; `k:num`; `f:complex->complex`;
                 `p:(1->num)->int`; `gg:mat2`]
    EXISTS_ISINTEGRALQEXP_SMUL_ATKINLEHNERSLASH_OF_EVEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_SUBGROUP THEN
    EXISTS_TAC `gammaH M H INTER congruence_subgroup_0 (M * l)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMA1_SUBSET_GAMMAH) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    REWRITE_TAC[SLASH_HECKE_DIAG_COMPOSE]]);;

(* ------------------------------------------------------------------------- *)
(* The automorphism f/g |-> (f|W)/(g|W), W = g diag(l,1), of the rational    *)
(* function field of Gamma_H(M) INTER Gamma_0(M l).                          *)
(* ------------------------------------------------------------------------- *)

let EXISTS_EXCHANGE_AUT_XH = prove
 (`!M (H:num->bool) l gg.
     ~(M = 0) /\ ~(l = 0) /\ 1 IN H /\
     gg IN congruence_subgroup_0 M /\ (&l:int) divides gg$2$2
     ==> ?sg. sg IN group_carrier
                (galois_group
                  (rational_field,
                   qexp_function_field_c rational_field
                     (gammaH M H INTER congruence_subgroup_0 (M * l)))
                  (laurent_const rational_field)) /\
              !w f f' pf pg.
                modular_form w (gammaH M H INTER congruence_subgroup_0 (M * l))
                    f /\
                modular_form w (gammaH M H INTER congruence_subgroup_0 (M * l))
                    f' /\
                is_integral_qexp f pf /\ is_integral_qexp f' pg /\
                ~(int_series_c rational_field pg =
                  ring_0 (laurent_field rational_field))
                ==> laurent_coeffmap (rational_field,complex_ring) Cx
                     (sg (ring_div (laurent_field rational_field)
                           (int_series_c rational_field pf)
                           (int_series_c rational_field pg))) =
                    ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1)
                          (modular_slash (&w)
                           (ring_matrix_mul integer_ring gg
                            (ring_mat2 (&l) (&0) (&0) (&1))) f)
                          (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1)
                          (modular_slash (&w)
                           (ring_matrix_mul integer_ring gg
                            (ring_mat2 (&l) (&0) (&0) (&1))) f')
                          (m one)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `l:num`; `gg:mat2`] EXCHANGE_MATRIX_ADJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':mat2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `G = gammaH M H INTER congruence_subgroup_0 (M * l)` THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
      (G:mat2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    ASM_SIMP_TAC[IN_INTER; MAT2_TPOW_IN_GAMMAH;
                 CONGRUENCE_SUBGROUP_0_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gx. gx IN congruence_subgroup_0 M /\ (&l:int) divides gx$2$2
         ==> &0 <
             ring_matrix_det integer_ring
                 (ring_matrix_mul integer_ring gx
                  (ring_mat2 (&l) (&0) (&0) (&1):mat2)) /\
             (!k h. modular_form k G h
                    ==> modular_form k G
                         (modular_slash (&k)
                          (ring_matrix_mul integer_ring gx
                           (ring_mat2 (&l) (&0) (&0) (&1):mat2)) h)) /\
             (!w f f' pf pg.
                modular_form w G f /\ modular_form w G f' /\
                is_integral_qexp f pf /\ is_integral_qexp f' pg /\
                ~(int_series_c rational_field pg =
                  ring_0 (laurent_field rational_field))
                ==> ?y. y IN ring_carrier
                              (qexp_function_field_c rational_field G) /\
                        laurent_coeffmap (rational_field,complex_ring) Cx y =
                        ring_div (laurent_field complex_ring)
                         (laurent_embed complex_ring
                           (\m:1->num. qcoefficient (&1)
                              (modular_slash (&w)
                               (ring_matrix_mul integer_ring gx
                                (ring_mat2 (&l) (&0) (&0) (&1):mat2)) f)
                              (m one)))
                         (laurent_embed complex_ring
                           (\m:1->num. qcoefficient (&1)
                              (modular_slash (&w)
                               (ring_matrix_mul integer_ring gx
                                (ring_mat2 (&l) (&0) (&0) (&1):mat2)) f')
                              (m one))))`
  (LABEL_TAC "gen") THENL
   [X_GEN_TAC `gx:mat2` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`M:num`; `l:num`; `gx:mat2`] EXCHANGE_MATRIX_DET) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN
      MATCH_MP_TAC MODULAR_FORM_EXCHANGE_SLASH THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC FORM_RATIO_SLASH_RATIONAL_OF_EVEN_CMUL THEN
      MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC EXCHANGE_SLASH_INTEGRAL_EVEN THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `H:num->bool`; `p:(1->num)->int`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`G:mat2->bool`; `ring_matrix_mul integer_ring (gg:mat2)
          (ring_mat2 (&l) (&0) (&0) (&1):mat2)`]
    QEXP_FUNCTION_FIELD_C_SLASH_AUTOMORPHISM_POSDET) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "gen" (fun th ->
      MP_TAC(SPEC `gg:mat2` th) THEN MP_TAC(SPEC `g':mat2` th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The matrix W = [1 t; M l d0] diag(l,1) with l d0 - M t = 1: on a form f   *)
(* of Gamma_H(M) the slash by W is f(l z), and on f(l z) it is l^-w times    *)
(* the slash of f by [l t; M d0].                                            *)
(* ------------------------------------------------------------------------- *)

let EXCHANGE_SLASH_ALPHA_POINT = prove
 (`!M (H:num->bool) l t d0 w (f:complex->complex) z.
     ~(l = 0) /\ 1 IN H /\ &l * d0 - &M * t:int = &1 /\
     modular_form w (gammaH M H) f /\ z IN upper_halfplane
     ==> modular_slash (&w)
         (ring_matrix_mul integer_ring (ring_mat2 (&1) t (&M) (&l * d0))
                                      (ring_mat2 (&l) (&0) (&0) (&1))) f z =
         f(Cx(&l) * z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_HECKE_DIAG_COMPOSE] THEN
  REWRITE_TAC[GSYM MOEBIUS_HECKE_DIAG_MATRIX] THEN
  MATCH_MP_TAC MODULAR_FORM_SLASH_INVARIANT THEN
  EXISTS_TAC `gammaH M H` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_GAMMAH] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&l * d0 - &M * t:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE;
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&l * d0 - &M * t:int = &1` THEN CONV_TAC INTEGER_RULE];
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
    REWRITE_TAC[INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO;
                INT_OF_NUM_LT] THEN
    ASM_ARITH_TAC]);;

let EXCHANGE_SLASH_BETA_POINT = prove
 (`!M l t d0 w (f:complex->complex) z.
     ~(l = 0) /\ &l * d0 - &M * t:int = &1 /\ z IN upper_halfplane
     ==> modular_slash (&w)
         (ring_matrix_mul integer_ring (ring_mat2 (&1) t (&M) (&l * d0))
                                      (ring_mat2 (&l) (&0) (&0) (&1)))
                                          (\z. f(Cx(&l) * z)) z =
         inv(Cx(&l) pow w) *
             modular_slash (&w) (ring_mat2 (&l) t (&M) d0) f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. (f:complex->complex)(Cx(&l) * z)) =
       modular_slash (&w) (ring_mat2 (&l) (&0) (&0) (&1):mat2) f`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2;
                FRACTIONAL_LINEAR_MAT2;
                int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                COMPLEX_ADD_RID; COMPLEX_DIV_1; COMPLEX_POW_ONE;
                COMPLEX_INV_1; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`w:num`; `(ring_mat2 (&l) (&0) (&0) (&1):mat2)`;
    `ring_matrix_mul integer_ring (ring_mat2 (&1) t (&M) (&l * d0):mat2)
        (ring_mat2 (&l) (&0) (&0) (&1):mat2)`;
    `f:complex->complex`; `z:complex`] SLASH_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                  INT_SUB_RZERO; INT_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      MP_TAC(SPECL [`M:num`; `l:num`; `(ring_mat2 (&1) t (&M) (&l * d0):mat2)`]
        EXCHANGE_MATRIX_DET) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN CONJ_TAC THENL
         [UNDISCH_TAC `&l * d0 - &M * t:int = &1` THEN CONV_TAC INT_RING;
          CONV_TAC INTEGER_RULE];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_OF_NUM_LT] THEN
        ASM_ARITH_TAC]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring (ring_mat2 (&l) (&0) (&0) (&1):mat2)
             (ring_matrix_mul integer_ring
              (ring_mat2 (&1) t (&M) (&l * d0):mat2)
              (ring_mat2 (&l) (&0) (&0) (&1):mat2)) =
    (ring_mat2 (&l * &l) (&l * t) (&l * &M) (&l * d0):mat2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC SLASH_SCALAR_MUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The q-dilation of a ratio of integral forms of Gamma_H(M) is the ratio    *)
(* of the dilated forms, which are integral forms of the smaller group.      *)
(* ------------------------------------------------------------------------- *)

let XH_RATIO_DILATE = prove
 (`!M (H:num->bool) l w (f:complex->complex) (f':complex->complex) pf pg.
     ~(l = 0) /\ 1 IN H /\
     modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) f' /\
     is_integral_qexp f pf /\ is_integral_qexp f' pg /\
     ~(int_series_c rational_field pg = ring_0 (laurent_field rational_field))
     ==> modular_form w (gammaH M H INTER congruence_subgroup_0 (M * l))
           (\z. f(Cx(&l) * z)) /\
         modular_form w (gammaH M H INTER congruence_subgroup_0 (M * l))
           (\z. f'(Cx(&l) * z)) /\
         is_integral_qexp (\z. f(Cx(&l) * z))
           (\m. if l divides m one then pf (\v:1. m one DIV l) else &0) /\
         is_integral_qexp (\z. f'(Cx(&l) * z))
           (\m. if l divides m one then pg (\v:1. m one DIV l) else &0) /\
         ~(int_series_c rational_field
            (\m. if l divides m one then pg (\v:1. m one DIV l) else &0) =
           ring_0 (laurent_field rational_field)) /\
         laurent_qexpand rational_field l
          (ring_div (laurent_field rational_field)
            (int_series_c rational_field pf)
            (int_series_c rational_field pg)) =
         ring_div (laurent_field rational_field)
          (int_series_c rational_field
            (\m. if l divides m one then pf (\v:1. m one DIV l) else &0))
          (int_series_c rational_field
            (\m. if l divides m one then pg (\v:1. m one DIV l) else &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `l:num`; `pf:(1->num)->int`;
                 `pg:(1->num)->int`] LAURENT_QEXPAND_DIV_INT_SERIES_C) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!h. modular_form w (gammaH M H) h
        ==> modular_form w (gammaH M H INTER congruence_subgroup_0 (M * l))
              (\z. h(Cx(&l) * z))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
           [`w:num`; `gammaH M H`; `gammaH M H INTER
            congruence_subgroup_0 (M * l)`;
                   `l:num`; `h:complex->complex`]
      MODULAR_FORM_DILATE_STRETCH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MESON_TAC[GAMMAH_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS];
        MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET_TRANS; INTER_SUBSET];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMAH_INTER_GAMMA0_STRETCH THEN
        ASM_REWRITE_TAC[]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC IS_INTEGRAL_QEXP_DILATE THEN
  MAP_EVERY EXISTS_TAC [`w:num`; `gammaH M H`] THEN
  ASM_SIMP_TAC[MAT2_TPOW_IN_GAMMAH]);;

(* ------------------------------------------------------------------------- *)
(* The automorphism of W sends x to x(q^l) and x(q^l) to the slash of x by   *)
(* [l t; M d0], for x in the rational function field of Gamma_H(M).          *)
(* ------------------------------------------------------------------------- *)

let EXCHANGE_AUT_XH_PROPERTIES = mg_ops_exchange_prove
 (`!M (H:num->bool) l t d0
    (sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool))
    (sd:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)).
     ~(M = 0) /\ ~(l = 0) /\ zmod_unit_subgroup M H /\
     &l * d0 - &M * t:int = &1 /\
     sg IN group_carrier
            (galois_group
              (rational_field,
               qexp_function_field_c rational_field
                 (gammaH M H INTER congruence_subgroup_0 (M * l)))
              (laurent_const rational_field)) /\
     (!w f f' pf pg.
        modular_form w (gammaH M H INTER congruence_subgroup_0 (M * l)) f /\
        modular_form w (gammaH M H INTER congruence_subgroup_0 (M * l)) f' /\
        is_integral_qexp f pf /\ is_integral_qexp f' pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,complex_ring) Cx
             (sg (ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1)
                  (modular_slash (&w)
                   (ring_matrix_mul integer_ring
                    (ring_mat2 (&1) t (&M) (&l * d0):mat2)
                                                (ring_mat2 (&l) (&0) (&0)
                                                    (&1):mat2)) f)
                  (m one)))
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1)
                  (modular_slash (&w)
                   (ring_matrix_mul integer_ring
                    (ring_mat2 (&1) t (&M) (&l * d0):mat2)
                                                (ring_mat2 (&l) (&0) (&0)
                                                    (&1):mat2)) f')
                  (m one)))) /\
     sd IN group_carrier
            (galois_group
              (rational_field,
               qexp_function_field_c rational_field (gammaH M H))
              (laurent_const rational_field)) /\
     (!w f f' pf pg.
        modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) f' /\
        is_integral_qexp f pf /\ is_integral_qexp f' pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,complex_ring) Cx
             (sd (ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1)
                  (modular_slash (&w) (ring_mat2 (&l) t (&M) d0:mat2) f)
                      (m one)))
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1)
                  (modular_slash (&w) (ring_mat2 (&l) t (&M) d0:mat2) f')
                      (m one))))
     ==> !x. x IN ring_carrier
                   (qexp_function_field_c rational_field (gammaH M H))
             ==> sg x = laurent_qexpand rational_field l x /\
                 sg (laurent_qexpand rational_field l x) = sd x`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgf")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sdf"))) THEN
  SUBGOAL_THEN `1 IN (H:num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (ring_mat2 (&1) n (&0) (&1):mat2) IN
      gammaH M H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAT2_TPOW_IN_GAMMAH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `gammaH M H subgroup_of modular_group /\ sl2_t IN gammaH M H`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_SUBGROUP; GSYM MAT2_TPOW_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mat2 (&1) t (&M) (&l * d0):mat2) IN congruence_subgroup_0 M /\
    (&l:int) divides (ring_mat2 (&1) t (&M) (&l * d0):mat2)$2$2 /\
    (ring_mat2 (&l) t (&M) d0:mat2) IN congruence_subgroup_0 M /\
    &0 < ring_matrix_det integer_ring (ring_mat2 (&l) t (&M) d0:mat2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_DET_MAT2]
    THEN REPEAT CONJ_TAC THEN
    FIRST
     [UNDISCH_TAC `&l * d0 - &M * t:int = &1` THEN CONV_TAC INT_RING;
      UNDISCH_TAC `&l * d0 - &M * t:int = &1` THEN INT_ARITH_TAC;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v s (h:complex->complex).
       s IN congruence_subgroup_0 M /\ modular_form v (gammaH M H) h
       ==> modular_form v (gammaH M H) (modular_slash (&v) s h)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `W =
       ring_matrix_mul integer_ring (ring_mat2 (&1) t (&M) (&l * d0):mat2)
           (ring_mat2 (&l) (&0) (&0) (&1):mat2)` THEN
  ABBREV_TAC `G = gammaH M H INTER congruence_subgroup_0 (M * l)` THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (W:mat2)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `l:num`; `(ring_mat2 (&1) t (&M) (&l * d0):mat2)`]
      EXCHANGE_MATRIX_DET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
      (G:mat2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[IN_INTER] THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v (h:complex->complex).
       modular_form v G h ==> modular_form v G (modular_slash (&v) W h)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`M:num`; `H:num->bool`; `l:num`; `v:num`;
                   `h:complex->complex`;
                   `(ring_mat2 (&1) t (&M) (&l * d0):mat2)`]
      MODULAR_FORM_EXCHANGE_SLASH) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field rational_field) /\
    field(laurent_field complex_ring) /\
    ring_homomorphism(rational_field,complex_ring) Cx`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN
  DISCH_THEN(LABEL_TAC "inj") THEN
  SUBGOAL_THEN
   `!Ga y. y IN ring_carrier(qexp_function_field_c rational_field Ga)
           ==> y IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; GSYM SUBSET;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v (fa:complex->complex) (fb:complex->complex) pa pb.
       modular_form v G fa /\ modular_form v G fb /\
       is_integral_qexp fa pa /\ is_integral_qexp fb pb /\
       ~(int_series_c rational_field pb =
         ring_0 (laurent_field rational_field))
       ==> ring_div (laurent_field rational_field)
             (int_series_c rational_field pa)
             (int_series_c rational_field pb) IN
           ring_carrier (qexp_function_field_c rational_field G)`
  (LABEL_TAC "rin") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `G:mat2->bool`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`v:num`; `fa:complex->complex`;
      `fb:complex->complex`; `pa:(1->num)->int`; `pb:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`gammaH M H`; `x:((1->num)->real)#((1->num)->real)->bool`]
    MEM_QEXP_FIELD_RAT_IFF_MEM_INT_FORM_RATIOS) THEN
  ASM_REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `f':complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int` STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `modular_form w G (f:complex->complex) /\
    modular_form w G (f':complex->complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULAR_FORM_SUBGROUP THEN
    EXISTS_TAC `gammaH M H` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `H:num->bool`; `l:num`; `w:num`;
                 `f:complex->complex`; `f':complex->complex`;
                 `pf:(1->num)->int`; `pg:(1->num)->int`] XH_RATIO_DILATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `pfl = \m. if l divides m one then (pf:(1->num)->int) (\v:1. m one DIV l)
              else &0` THEN
  ABBREV_TAC
   `pgl = \m. if l divides m one then (pg:(1->num)->int) (\v:1. m one DIV l)
              else &0` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `f':complex->complex`;
                 `pf:(1->num)->int`; `pg:(1->num)->int`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`\z. (f:complex->complex)(Cx(&l) * z)`;
                 `\z. (f':complex->complex)(Cx(&l) * z)`;
                 `pfl:(1->num)->int`; `pgl:(1->num)->int`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field rational_field)
      (int_series_c rational_field pf) (int_series_c rational_field pg) IN
    ring_carrier(qexp_function_field_c rational_field G) /\
    ring_div (laurent_field rational_field)
      (int_series_c rational_field pfl) (int_series_c rational_field pgl) IN
    ring_carrier(qexp_function_field_c rational_field G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "rin" MATCH_MP_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`w:num`; `f:complex->complex`; `f':complex->complex`];
      MAP_EVERY EXISTS_TAC
       [`w:num`; `\z. (f:complex->complex)(Cx(&l) * z)`;
        `\z. (f':complex->complex)(Cx(&l) * z)`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field rational_field)
      (int_series_c rational_field pfl) (int_series_c rational_field pgl) IN
    ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier(qexp_function_field_c rational_field G)
         ==> (sg:(((1->num)->real)#((1->num)->real)->bool)->
                 (((1->num)->real)#((1->num)->real)->bool)) y IN
             ring_carrier(laurent_field rational_field)) /\
    (!y. y IN ring_carrier(qexp_function_field_c rational_field (gammaH M H))
         ==> (sd:(((1->num)->real)#((1->num)->real)->bool)->
                 (((1->num)->real)#((1->num)->real)->bool)) y IN
             ring_carrier(laurent_field rational_field))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
    DISCH_TAC THENL
     [MP_TAC(ISPECL
       [`laurent_const rational_field`;
        `sg:(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->real)#((1->num)->real)->bool)`;
        `rational_field`; `qexp_function_field_c rational_field G`;
        `y:((1->num)->real)#((1->num)->real)->bool`]
       GALOIS_GROUP_IN_CARRIER);
      MP_TAC(ISPECL
       [`laurent_const rational_field`;
        `sd:(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->real)#((1->num)->real)->bool)`;
        `rational_field`;
        `qexp_function_field_c rational_field (gammaH M H)`;
        `y:((1->num)->real)#((1->num)->real)->bool`]
       GALOIS_GROUP_IN_CARRIER)] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THENL
   [USE_THEN "sgf" (MP_TAC o SPECL
     [`w:num`; `f:complex->complex`; `f':complex->complex`;
      `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (modular_slash (&w) W (f:complex->complex)) =
      qcoefficient (&1) (\z. f(Cx(&l) * z)) /\
      qcoefficient (&1) (modular_slash (&w) W (f':complex->complex)) =
      qcoefficient (&1) (\z. f'(Cx(&l) * z))`
     (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`M:num`; `H:num->bool`; `l:num`; `t:int`; `d0:int`;
        `w:num`; `f:complex->complex`; `z:complex`]
        EXCHANGE_SLASH_ALPHA_POINT);
      MP_TAC(ISPECL [`M:num`; `H:num->bool`; `l:num`; `t:int`; `d0:int`;
        `w:num`; `f':complex->complex`; `z:complex`]
        EXCHANGE_SLASH_ALPHA_POINT)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "sgf" (MP_TAC o SPECL
   [`w:num`; `\z. (f:complex->complex)(Cx(&l) * z)`;
    `\z. (f':complex->complex)(Cx(&l) * z)`;
    `pfl:(1->num)->int`; `pgl:(1->num)->int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "sdf" (MP_TAC o SPECL
   [`w:num`; `f:complex->complex`; `f':complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `~(!n. qcoefficient (&1)
           (modular_slash (&w) W (\z. (f':complex->complex)(Cx(&l) * z))) n =
               Cx(&0)) /\
    ~(!n. qcoefficient (&1)
           (modular_slash (&w) (ring_mat2 (&l) t (&M) d0:mat2)
            (f':complex->complex)) n =
          Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THENL
     [EXISTS_TAC `G:mat2->bool`; EXISTS_TAC `gammaH M H`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC QEXP1_RATIO_EQ_CROSS THEN REPEAT CONJ_TAC THEN
  FIRST
   [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `G:mat2->bool`] THEN
    ASM_SIMP_TAC[] THEN NO_TAC;
    MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `gammaH M H`] THEN
    ASM_SIMP_TAC[] THEN NO_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`M:num`; `l:num`; `t:int`; `d0:int`; `w:num`;
                   `f:complex->complex`; `z:complex`]
      EXCHANGE_SLASH_BETA_POINT) THEN
    MP_TAC(ISPECL [`M:num`; `l:num`; `t:int`; `d0:int`; `w:num`;
                   `f':complex->complex`; `z:complex`]
      EXCHANGE_SLASH_BETA_POINT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Ring homomorphisms out of a base change that agree on the constants and   *)
(* on the image of the rational field agree.                                 *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_HOMS_EQ = prove
 (`!(k:B ring) (h:real->B) f0
    (r:(((1->num)->B)#((1->num)->B)->bool)ring)
    (ph:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) ps.
     field k /\
     ring_homomorphism (laurent_base_change (rational_field,k) h f0,r) ph /\
     ring_homomorphism (laurent_base_change (rational_field,k) h f0,r) ps /\
     (!c. c IN ring_carrier k
          ==> ph (laurent_const k c) = ps (laurent_const k c)) /\
     (!y. y IN ring_carrier f0
          ==> ph (laurent_coeffmap (rational_field,k) h y) =
              ps (laurent_coeffmap (rational_field,k) h y))
     ==> !x. x IN ring_carrier (laurent_base_change (rational_field,k) h f0)
             ==> ph x = ps x`,
  REWRITE_TAC[laurent_base_change] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_GENERATED THEN
  EXISTS_TAC `r:(((1->num)->B)#((1->num)->B)->bool)ring` THEN
  ASM_SIMP_TAC[LAURENT_FIELD] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The exchange automorphism over an algebraically closed field.             *)
(* ------------------------------------------------------------------------- *)

let EXISTS_ALGEQUIV_ATKIN_LEHNER_HECKE_ALPHA_BETA_H_BAR =
 mg_ops_exchange_prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     prime l /\ ~(l divides M) /\ hecke_diamond_inputs_h_all k h M H
     ==> ?w. w IN group_carrier
                   (galois_group
                     (k,laurent_base_change (rational_field,k) h
                          (xh_top_function_field_c rational_field M H
                             (M * l)))
                     (laurent_const k)) /\
             (!x. x IN ring_carrier
                        (laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                  ==> w (hecke_alpha_h_bar k M H l x) =
                      hecke_beta_h_bar k M H l x) /\
             (!x. x IN ring_carrier
                        (laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                  ==> w (hecke_beta_h_bar k M H l x) =
                      hecke_alpha_h_bar k M H l
                        (diamond_aut_h_bar k h M H l x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0) /\ coprime(l:num,M)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `?t d0:int. &l * d0 - &M * t = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(l:num,M)` THEN REWRITE_TAC[num_coprime] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    HECKE_INPUTS_H_ALONG_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [hecke_inputs_h_along] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 2 cs; el 3 cs]) THEN
  SUBGOAL_THEN
   `hecke_beta_h_bar (k:B ring) M H l = laurent_qexpand k l /\
    hecke_alpha_h_bar (k:B ring) M H l = I`
   (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; hecke_beta_h_bar; hecke_beta_h_bar_of;
                    hecke_beta_h_bar_ring_hom_of; hecke_alpha_h_bar; I_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o
    REWRITE_RULE[xh_function_field; xh_function_field_c;
                 xh_top_function_field_c] o
    GEN_REWRITE_RULE I [hecke_beta_h_defined]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[xh_function_field; xh_function_field_c;
                              xh_top_function_field_c]) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c;
              xh_top_function_field_c; I_THM] THEN
  ABBREV_TAC `H' = {n | &n IN (H:int->bool)}` THEN
  ABBREV_TAC
   `FK = laurent_base_change (rational_field,k) (h:real->B)
           (qexp_function_field_c rational_field (gammaH M H'))` THEN
  ABBREV_TAC
   `KK = laurent_base_change (rational_field,k) (h:real->B)
           (qexp_function_field_c rational_field
              (gammaH M H' INTER congruence_subgroup_0 (M * l)))` THEN
  SUBGOAL_THEN `1 IN (H':num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `H':num->bool`; `l:num`;
                 `(ring_mat2 (&1) t (&M) (&l * d0):mat2)`]
                 EXISTS_EXCHANGE_AUT_XH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [UNDISCH_TAC `&l * d0 - &M * t:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgf"))) THEN
  MP_TAC(ISPECL [`M:num`; `H':num->bool`; `(ring_mat2 (&l) t (&M) d0:mat2)`]
    EXISTS_SLASH_AUT_XH_RATIO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN CONJ_TAC THENL
     [UNDISCH_TAC `&l * d0 - &M * t:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sd:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sdf"))) THEN
  MP_TAC(ISPECL
   [`M:num`; `H':num->bool`; `l:num`; `t:int`; `d0:int`;
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
    `sd:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
   EXCHANGE_AUT_XH_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pq")] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `gammaH M H' INTER congruence_subgroup_0 (M * l)`;
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
   QEXP_FUNCTION_FIELD_C_BASE_CHANGE_AUT_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `w:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`
    (CONJUNCTS_THEN2
      (fun th -> ASSUME_TAC th THEN
                 STRIP_ASSUME_TAC(REWRITE_RULE
                  [GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] th))
      (LABEL_TAC "wcov" o REWRITE_RULE[is_base_change_aut_of]))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    EXISTS_IS_DIAMOND_AUT_H_BAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> ASSUME_TAC th THEN
               STRIP_ASSUME_TAC(REWRITE_RULE
                [GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] th))
    ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
    `(ring_mat2 (&l) t (&M) d0:mat2)`;
    `sd:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
    `diamond_aut_h_bar (k:B ring) h M H l`]
   DIAMOND_AUT_H_BAR_COVERS_SLASH_AUT) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MAT2_COMPONENT; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [UNDISCH_TAC `&l * d0 - &M * t:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[is_base_change_aut_of] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cov") THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier
               (qexp_function_field_c rational_field (gammaH M H'))
         ==> y IN ring_carrier
                   (qexp_function_field_c rational_field
                      (gammaH M H' INTER congruence_subgroup_0 (M * l)))) /\
    (!y. y IN ring_carrier
               (qexp_function_field_c rational_field (gammaH M H'))
         ==> y IN ring_carrier(laurent_field rational_field))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN CONJ_TAC THENL
     [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (FK,KK)
      (I:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) /\
    ring_homomorphism (FK,KK) (laurent_qexpand (k:B ring) l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]);
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finite_extension])] THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (FK,KK)
      (w:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) /\
    ring_homomorphism (FK,KK)
      (\x. (w:(((1->num)->B)#((1->num)->B)->bool)->
              (((1->num)->B)#((1->num)->B)->bool))
           (laurent_qexpand (k:B ring) l x)) /\
    ring_homomorphism (FK,KK) (diamond_aut_h_bar (k:B ring) h M H l)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`FK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `I:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`]
       RING_HOMOMORPHISM_COMPOSE) THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[I_O_ID];
      MP_TAC(ISPECL
       [`FK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `laurent_qexpand (k:B ring) l`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`]
       RING_HOMOMORPHISM_COMPOSE) THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[o_DEF];
      MP_TAC(ISPECL
       [`FK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `FK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `diamond_aut_h_bar (k:B ring) h M H l`;
        `I:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`]
       RING_HOMOMORPHISM_COMPOSE) THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[I_O_ID]];
    ALL_TAC] THEN
  EXISTS_TAC
   `w:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->B)#((1->num)->B)->bool)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`;
      `qexp_function_field_c rational_field (gammaH M H')`;
      `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `w:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`;
      `laurent_qexpand (k:B ring) l`]
     LAURENT_BASE_CHANGE_HOMS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
      X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD]];
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`;
      `qexp_function_field_c rational_field (gammaH M H')`;
      `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `\x. (w:(((1->num)->B)#((1->num)->B)->bool)->
              (((1->num)->B)#((1->num)->B)->bool))
           (laurent_qexpand (k:B ring) l x)`;
      `diamond_aut_h_bar (k:B ring) h M H l`]
     LAURENT_BASE_CHANGE_HOMS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
      X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`; `l:num`;
                     `y:((1->num)->real)#((1->num)->real)->bool`]
        LAURENT_COEFFMAP_QEXPAND) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The case of the trivial subgroup: the diamond automorphism of X_H(M) for  *)
(* H = 1 is the diamond automorphism of X_1(M).                              *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_H_BAR_TRIVIAL = prove
 (`!(k:B ring) (h:real->B) M d.
     field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
     coprime(d,M) /\
     (?s'. s' IN group_carrier
                  (galois_group (k,x1_function_field_bar k h M)
                                (laurent_const k)) /\
           is_base_change_aut_of k h (x1_function_field M)
             (diamond_aut M d) s')
     ==> diamond_aut_h_bar k h M {&1} d = diamond_aut_bar k h M d`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[x1_function_field_bar] THEN DISCH_THEN(LABEL_TAC "ex") THEN
  SUBGOAL_THEN `{n | &n IN {&1:int}} = {1}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `{&1:int}`; `d:num`]
    EXISTS_IS_DIAMOND_AUT_H_BAR) THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `d:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gd:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`M:num`; `{1}`; `gd:mat2`] EXISTS_SLASH_AUT_XH_RATIO) THEN
  ASM_REWRITE_TAC[IN_SING; GAMMAH_TRIVIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sd:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sdf"))) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `{&1:int}`; `d:num`; `gd:mat2`;
    `sd:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
    `diamond_aut_h_bar (k:B ring) h M {&1} d`]
   DIAMOND_AUT_H_BAR_COVERS_SLASH_AUT) THEN
  ASM_REWRITE_TAC[IN_SING; GAMMAH_TRIVIAL] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[is_base_change_aut_of]) THEN
  SUBGOAL_THEN `congruence_subgroup_1 M INTER congruence_subgroup_0 M =
      congruence_subgroup_1 M` ASSUME_TAC THENL
   [MP_TAC(SPEC `M:num` GAMMA1_SUBSET_GAMMA0) THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `M:num`; `d:num`; `gd:mat2`;
    `sd:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
   SLASH_AUT_EQ_DIAMOND_AUT_X1) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_THEN(LABEL_TAC "sdeq") THEN
  SUBGOAL_THEN `xh_function_field M {&1} = x1_function_field M`
  SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[xh_function_field; xh_function_field_c;
                    x1_function_field; x1_function_field_c; GAMMAH_TRIVIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC BASE_CHANGE_AUT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`k:B ring`; `h:real->B`; `x1_function_field M`; `diamond_aut M d`] THEN
  ASM_REWRITE_TAC[GSYM x1_function_field_bar;
                  DIAMOND_AUT_BAR_IN_GALOIS_GROUP] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[is_base_change_aut_of] THEN
    X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[diamond_aut_bar; base_change_aut] THEN
    USE_THEN "ex" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ex" (MP_TAC o SELECT_RULE) THEN SIMP_TAC[]]);;

the_interface := mg_ops_exchange_saved_interface;;
type_invention_error := mg_ops_exchange_saved_tie;;
