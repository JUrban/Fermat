(* ========================================================================= *)
(* The slash automorphism of a q-expansion function field for a matrix of    *)
(* positive determinant.                                                     *)
(*                                                                           *)
(* Let G contain the translation T and let gm be an integer matrix of        *)
(* positive determinant such that the slash by gm and the slash by its       *)
(* adjugate keep the modular forms of G and send ratios of forms with        *)
(* integral q-expansions to elements of the rational q-expansion field of G. *)
(* Then f/g |-> (f|gm)/(g|gm) is an automorphism of that field over the      *)
(* rationals (QEXP_FUNCTION_FIELD_C_SLASH_AUTOMORPHISM_POSDET). The slash by *)
(* the adjugate undoes the slash by gm up to the factor det(gm)^-k, which    *)
(* cancels in ratios of forms of equal weight. The rationality hypothesis    *)
(* follows when a nonzero integer multiple of every slashed form of even     *)
(* weight with integral q-expansion has an integral q-expansion              *)
(* (FORM_RATIO_SLASH_RATIONAL_OF_EVEN_CMUL).                                 *)
(* ========================================================================= *)

let mg_ops_posdet_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ops_inputs_h.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_eisgn.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_gamma1eisint.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/modcurve_gamma0unitsfaith.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/finflat.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/integralextend.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/hopfpointcount.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/qbarclosure.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_frickeconj.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_frickeconj2.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/mf_frickesum.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_basechangegal.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_dazlevel.ml";;
type_invention_error := true;;

let mg_ops_posdet_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Ratios of q-expansions that agree after cross multiplication.             *)
(* ------------------------------------------------------------------------- *)

let QEXP1_RATIO_EQ_CROSS = prove
 (`!f gg f' g':complex->complex.
     qexp1 f /\ qexp1 gg /\ qexp1 f' /\ qexp1 g' /\
     ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
         ~(!n. qcoefficient (&1) g' n = Cx(&0)) /\
     (!z. z IN upper_halfplane ==> f z * g' z = f' z * gg z)
     ==> ring_div (laurent_field complex_ring)
          (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)))
          (laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) gg (m one))) =
         ring_div (laurent_field complex_ring)
          (laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) f' (m one)))
          (laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) g' (m one)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LAURENT_EMBED_QCOEFF_EQ_0]) THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_CROSS; LAURENT_EMBED_QCOEFF_IN] THEN
  ASM_SIMP_TAC[GSYM QEXP1_LAURENT_SERIES_MUL] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  GEN_TAC THEN AP_THM_TAC THEN
  MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The slash by the adjugate undoes the slash up to a power of the           *)
(* determinant.                                                              *)
(* ------------------------------------------------------------------------- *)

let SLASH_SLASH_ADJ_POSDET = prove
 (`!k am (f:complex->complex) z.
     &0 < ring_matrix_det integer_ring am /\ z IN upper_halfplane
     ==> modular_slash (&k) (mat2_adj am) (modular_slash (&k) am f) z =
         inv(Cx(real_of_int(ring_matrix_det integer_ring am)) pow k) * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `am:mat2`; `mat2_adj am`; `f:complex->complex`;
                 `z:complex`] SLASH_MUL) THEN
  ASM_REWRITE_TAC[MAT2_DET_ADJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
  `~(Cx(real_of_int(ring_matrix_det integer_ring (am:mat2))) = Cx(&0))` MP_TAC
  THENL
   [REWRITE_TAC[CX_INJ] THEN
    UNDISCH_TAC `&0 < ring_matrix_det integer_ring (am:mat2)` THEN
    REWRITE_TAC[int_lt; int_of_num_th] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring am (mat2_adj am) =
       (ring_mat2 (ring_matrix_det integer_ring am) (&0) (&0)
           (ring_matrix_det integer_ring am):mat2)`
  SUBST1_TAC THENL
   [SPEC_TAC(`am:mat2`,`am:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; mat2_adj; INTEGER_MATRIX_MUL_MAT2;
                INTEGER_MATRIX_DET_MAT2; MAT2_EQ] THEN
    REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_MAT2;
              FRACTIONAL_LINEAR_MAT2;
              int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID] THEN
  DISCH_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

let SLASH_ADJ_SLASH_POSDET = prove
 (`!k am (f:complex->complex) z.
     &0 < ring_matrix_det integer_ring am /\ z IN upper_halfplane
     ==> modular_slash (&k) am (modular_slash (&k) (mat2_adj am) f) z =
         inv(Cx(real_of_int(ring_matrix_det integer_ring am)) pow k) * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `mat2_adj am`; `f:complex->complex`; `z:complex`]
    SLASH_SLASH_ADJ_POSDET) THEN
  ASM_REWRITE_TAC[MAT2_DET_ADJ; MAT2_ADJ_ADJ]);;

(* ------------------------------------------------------------------------- *)
(* Slashing keeps a nonzero q-expansion nonzero.                             *)
(* ------------------------------------------------------------------------- *)

let FORM_SLASH_QCOEFF_NONZERO_POSDET = prove
 (`!G k gm (h:complex->complex).
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\
         &0 < ring_matrix_det integer_ring gm /\
     modular_form k G h /\ modular_form k G (modular_slash (&k) gm h) /\
     ~(!n. qcoefficient (&1) h n = Cx(&0))
     ==> ~(!n. qcoefficient (&1) (modular_slash (&k) gm h) n = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(!n. qcoefficient (&1) (h:complex->complex) n = Cx(&0))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> modular_slash (&k) gm (h:complex->complex) z = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
           [`modular_slash (&k) gm (h:complex->complex)`; `\z:complex. Cx(&0)`]
      QEXP1_UHP_EQ) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`0`; `G:mat2->bool`] THEN
      ASM_REWRITE_TAC[MODULAR_FORM_CONST];
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01; FUN_EQ_THM] THEN
      ASM_REWRITE_TAC[COND_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) (h:complex->complex) =
      qcoefficient (&1) (\z. Cx(&0))`
  MP_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `fractional_linear (mat2_adj gm) z IN
        upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[MAT2_DET_ADJ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num`; `gm:mat2`; `h:complex->complex`; `z:complex`]
      SLASH_SLASH_ADJ_POSDET) THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SLASH_APPLY] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear (mat2_adj gm) z`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; COMPLEX_POW_EQ_0;
                CX_INJ] THEN
    SUBGOAL_THEN `~(real_of_int(ring_matrix_det integer_ring (gm:mat2)) = &0)`
     (fun th -> SIMP_TAC[th]) THEN
    UNDISCH_TAC `&0 < ring_matrix_det integer_ring (gm:mat2)` THEN
    REWRITE_TAC[int_lt; int_of_num_th] THEN REAL_ARITH_TAC;
    SIMP_TAC[QCOEFF_CONST; REAL_LT_01; FUN_EQ_THM; COND_ID]]);;

(* A map on ratios of q-expansions of forms of G that sends E f / E g to
   E(f|gm) / E(g|gm) for every representing pair. *)

let FORM_RATIO_SLASH_PULL_EXISTS_POSDET = prove
 (`!G gm. ring_mat2 (&1) (&1) (&0) (&1) IN G /\
  &0 < ring_matrix_det integer_ring gm /\
          (!k h. modular_form k G h
           ==> modular_form k G (modular_slash (&k) gm h))
          ==> ?p. !w f gg.
                modular_form w G f /\ modular_form w G gg /\
                ~(!n. qcoefficient (&1) gg n = Cx(&0))
                ==> p (ring_div (laurent_field complex_ring)
                        (laurent_embed complex_ring
                          (\m:1->num. qcoefficient (&1) f (m one)))
                        (laurent_embed complex_ring
                          (\m:1->num. qcoefficient (&1) gg (m one)))) =
                    ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                        (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                        (m one)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\x. @y. ?w (f:complex->complex) (gg:complex->complex).
              modular_form w G f /\ modular_form w G gg /\
              ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
              x = ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) f (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) gg (m one))) /\
              y = ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                      (m one)))` THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `y:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
  REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w':num` (X_CHOOSE_THEN `f':complex->complex`
      (X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FORM_RATIO_SLASH_WELLDEFINED THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC
     [`w:num`; `f:complex->complex`; `gg:complex->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* Such a map keeps the set of ratios, sums, products and constants. *)

let FORM_RATIO_SLASH_PULL_HOM_POSDET = prove
 (`!G gm p s.
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\
         &0 < ring_matrix_det integer_ring gm /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!w f gg. modular_form w G f /\ modular_form w G gg /\
              ~(!n. qcoefficient (&1) gg n = Cx(&0))
              ==> p (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) gg (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                      (m one)))) /\
     s = {x | ?k f gg. modular_form k G f /\ modular_form k G gg /\
                      ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) gg (m one)))}
     ==> (!x. x IN s ==> p x IN s) /\
         (!x y. x IN s /\ y IN s
                ==> p(ring_add (laurent_field complex_ring) x y) =
                    ring_add (laurent_field complex_ring) (p x) (p y) /\
                    p(ring_mul (laurent_field complex_ring) x y) =
                    ring_mul (laurent_field complex_ring) (p x) (p y)) /\
         (!c. p(laurent_const complex_ring c) = laurent_const complex_ring c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pf")
     SUBST1_TAC)))) THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `!k (f:complex->complex). modular_form k G f ==> qexp1 f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k (h:complex->complex). modular_form k G h /\
      ~(!n. qcoefficient (&1) h n = Cx(&0))
      ==> ~(!n. qcoefficient (&1) (modular_slash (&k) gm h) n = Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `f:complex->complex`
      (X_CHOOSE_THEN `gg:complex->complex` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    USE_THEN "pf" (MP_TAC o SPECL [`k:num`; `f:complex->complex`;
      `gg:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`k:num`; `modular_slash (&k) gm (f:complex->complex)`;
      `modular_slash (&k) gm (gg:complex->complex)`] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `f:complex->complex`
       (X_CHOOSE_THEN `gg:complex->complex` STRIP_ASSUME_TAC)))
     (X_CHOOSE_THEN `k':num` (X_CHOOSE_THEN `f':complex->complex`
       (X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `gg:complex->complex`;
                   `f':complex->complex`; `g':complex->complex`]
      QEXP1_RATIO_ADD_MUL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `modular_form (k + k') G
        (\z. (f:complex->complex) z * (g':complex->complex) z +
             (f':complex->complex) z * (gg:complex->complex) z) /\
      modular_form (k + k') G (\z. gg z * g' z) /\
      modular_form (k + k') G (\z. f z * f' z)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULAR_FORM_ADD THEN CONJ_TAC THENL
         [ALL_TAC; ONCE_REWRITE_TAC[ADD_SYM]] THEN
        MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "pf" (fun th ->
      MAP_EVERY (fun t -> MP_TAC(SPECL t th) THEN ANTS_TAC THENL
        [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC])
       [[`k:num`; `f:complex->complex`; `gg:complex->complex`];
        [`k':num`; `f':complex->complex`; `g':complex->complex`];
        [`k + k':num`;
         `\z. (f:complex->complex) z * (g':complex->complex) z +
              (f':complex->complex) z * (gg:complex->complex) z`;
         `\z. (gg:complex->complex) z * (g':complex->complex) z`];
        [`k + k':num`; `\z. (f:complex->complex) z * (f':complex->complex) z`;
         `\z. (gg:complex->complex) z * (g':complex->complex) z`]]) THEN
    SUBGOAL_THEN
     `modular_slash (&(k + k')) gm
         (\z. (f:complex->complex) z * (g':complex->complex) z +
                             (f':complex->complex) z * (gg:complex->complex) z)
                                 =
      (\z. modular_slash (&k) gm f z * modular_slash (&k') gm g' z +
           modular_slash (&k') gm f' z * modular_slash (&k) gm gg z) /\
      modular_slash (&(k + k')) gm (\z. gg z * g' z) =
      (\z. modular_slash (&k) gm gg z * modular_slash (&k') gm g' z) /\
      modular_slash (&(k + k')) gm (\z. f z * f' z) =
      (\z. modular_slash (&k) gm f z * modular_slash (&k') gm f' z)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
      REWRITE_TAC[MODULAR_SLASH_NUM; COMPLEX_POW_ADD; COMPLEX_INV_MUL] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`modular_slash (&k) gm (f:complex->complex)`;
                   `modular_slash (&k) gm (gg:complex->complex)`;
                   `modular_slash (&k') gm (f':complex->complex)`;
                   `modular_slash (&k') gm (g':complex->complex)`]
      QEXP1_RATIO_ADD_MUL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
    GEN_TAC THEN
    SUBGOAL_THEN
     `laurent_const complex_ring c =
      ring_div (laurent_field complex_ring)
       (laurent_embed complex_ring
        (\m:1->num. qcoefficient (&1) (\z. c) (m one)))
       (laurent_embed complex_ring
         (\m:1->num. qcoefficient (&1) (\z. Cx(&1)) (m one)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CONJUNCT2 LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
      MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_DIV_1 THEN
      MESON_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_ADD_CONST];
      ALL_TAC] THEN
    USE_THEN "pf" (MP_TAC o SPECL [`0`; `\z:complex. (c:complex)`;
      `\z:complex. Cx(&1)`]) THEN
    REWRITE_TAC[MODULAR_FORM_CONST] THEN ANTS_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `0`) THEN
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01] THEN CONV_TAC COMPLEX_RING;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[MODULAR_SLASH_NUM; complex_pow; COMPLEX_INV_1; COMPLEX_MUL_LID;
                ETA_AX] THEN
    REWRITE_TAC[CONJUNCT2 LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_DIV_1 THEN
    MESON_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_ADD_CONST]]);;

(* It commutes with negation and inversion. *)

let FORM_RATIO_SLASH_PULL_NEG_INV_POSDET = prove
 (`!G gm p s.
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\
         &0 < ring_matrix_det integer_ring gm /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!w f gg. modular_form w G f /\ modular_form w G gg /\
              ~(!n. qcoefficient (&1) gg n = Cx(&0))
              ==> p (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) gg (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                      (m one)))) /\
     s = {x | ?k f gg. modular_form k G f /\ modular_form k G gg /\
                      ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) gg (m one)))}
     ==> !x. x IN s
             ==> p(ring_neg (laurent_field complex_ring) x) =
                 ring_neg (laurent_field complex_ring) (p x) /\
                 p(ring_inv (laurent_field complex_ring) x) =
                 ring_inv (laurent_field complex_ring) (p x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP FORM_RATIO_SLASH_PULL_HOM_POSDET th) THEN
    STRIP_ASSUME_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
    (CONJUNCTS_THEN2 (LABEL_TAC "am") (LABEL_TAC "cst"))) THEN
  MP_TAC(ISPECL [`G:mat2->bool`;
    `s:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
    FORM_RATIOS_C_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> try fst(dest_const t) = "subfield_of"
                                with Failure _ -> false)) (concl th)
    then STRIP_ASSUME_TAC(REWRITE_RULE[subfield_of; subring_of; SUBSET] th)
    else NO_TAC) THEN
  SUBGOAL_THEN `p(ring_0(laurent_field complex_ring)) =
                ring_0(laurent_field complex_ring)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "cst" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `p(ring_1(laurent_field complex_ring)) =
                ring_1(laurent_field complex_ring)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "cst" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `x:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`laurent_field complex_ring`;
      `(p:(((1->num)->complex)#((1->num)->complex)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool)) x`;
      `(p:(((1->num)->complex)#((1->num)->complex)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool))
        (ring_neg (laurent_field complex_ring) x)`] RING_ADD_EQ_0) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "am" (MP_TAC o SPECL
     [`x:(((1->num)->complex)#((1->num)->complex)->bool)`;
      `ring_neg (laurent_field complex_ring)
        (x:(((1->num)->complex)#((1->num)->complex)->bool))`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN `ring_add (laurent_field complex_ring) x
                   (ring_neg (laurent_field complex_ring) x) =
                  ring_0 (laurent_field complex_ring)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_ADD_RNEG]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ASM_CASES_TAC `x = ring_0(laurent_field complex_ring)` THEN
    ASM_REWRITE_TAC[RING_INV_0] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_SIMP_TAC[IN_SUBFIELD_INV] THEN
    USE_THEN "am" (MP_TAC o SPECL
     [`x:(((1->num)->complex)#((1->num)->complex)->bool)`;
      `ring_inv (laurent_field complex_ring)
        (x:(((1->num)->complex)#((1->num)->complex)->bool))`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBFIELD_INV];
                    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    SUBGOAL_THEN `ring_mul (laurent_field complex_ring) x
                   (ring_inv (laurent_field complex_ring) x) =
                  ring_1 (laurent_field complex_ring)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* When the slashed ratios of integral forms are rational, the map keeps the
   image of the rational q-expansion field. *)

let QEXP_FUNCTION_FIELD_C_SLASH_PULL_RATIONAL_POSDET =
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!G gm p s.
     ((ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
      &0 < ring_matrix_det integer_ring gm /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!w f gg. modular_form w G f /\ modular_form w G gg /\
              ~(!n. qcoefficient (&1) gg n = Cx(&0))
              ==> p (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) gg (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                      (m one)))) /\
     s = {x | ?k f gg. modular_form k G f /\ modular_form k G gg /\
                      ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) gg (m one)))}) /\
     (!w f gg pf pg.
        modular_form w G f /\ modular_form w G gg /\
        is_integral_qexp f pf /\ is_integral_qexp gg pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
                laurent_coeffmap (rational_field,complex_ring) Cx y =
                ring_div (laurent_field complex_ring)
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                    (m one)))
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                    (m one))))
     ==> !x. x IN ring_carrier(qexp_function_field_c rational_field G)
             ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G)
                 /\
                     laurent_coeffmap (rational_field,complex_ring) Cx y =
                     p(laurent_coeffmap (rational_field,complex_ring) Cx x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> LABEL_TAC "H" th THEN
    MP_TAC(MATCH_MP FORM_RATIO_SLASH_PULL_HOM_POSDET th) THEN
    MP_TAC(MATCH_MP FORM_RATIO_SLASH_PULL_NEG_INV_POSDET th))
   (LABEL_TAC "rat")) THEN
  DISCH_THEN(LABEL_TAC "ni") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
    (CONJUNCTS_THEN2 (LABEL_TAC "am") (LABEL_TAC "cst"))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(qexp_function_field_c rational_field G)
        ==> laurent_coeffmap (rational_field,complex_ring) Cx x IN s`
  (LABEL_TAC "c7") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_COEFFMAP_CX_RATIO THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "H" (LABEL_TAC "pf" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2) THEN
  REMOVE_THEN "H" (K ALL_TAC) THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field complex_ring`;
                 `laurent_coeffmap (rational_field,complex_ring) Cx`]
    FIELD_HOMOMORPHISM_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ring_carrier(qexp_function_field_c rational_field G)
                subfield_of laurent_field rational_field` ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subfield_of; subring_of;
    SUBSET]) THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c rational_field G) SUBSET
    {x | x IN ring_carrier(qexp_function_field_c rational_field G) /\
         ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
             laurent_coeffmap (rational_field,complex_ring) Cx y =
             p(laurent_coeffmap (rational_field,complex_ring) Cx x)}`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
  [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
   CONJ_TAC THENL
    [X_GEN_TAC `c:real` THEN DISCH_TAC THEN
     MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
     REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
     SUBGOAL_THEN `laurent_const rational_field c IN
                   ring_carrier(qexp_function_field_c rational_field G)`
     ASSUME_TAC THENL
      [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
       MATCH_MP_TAC
        (REWRITE_RULE[SUBSET] SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
       REWRITE_TAC[IN_INTER; IN_UNION; IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
       DISJ1_TAC THEN EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     ASM_REWRITE_TAC[] THEN EXISTS_TAC `laurent_const rational_field c` THEN
     ASM_REWRITE_TAC[] THEN
     MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `c:real`]
       LAURENT_COEFFMAP_CONST) THEN
     REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom;
                 ASSUME `c IN ring_carrier rational_field`] THEN
     DISCH_THEN SUBST1_TAC THEN USE_THEN "cst" (fun th -> REWRITE_TAC[th]);
     X_GEN_TAC `x:(((1->num)->real)#((1->num)->real)->bool)` THEN
     DISCH_TAC THEN CONJ_TAC THENL
      [MP_TAC(ISPECL [`rational_field`; `G:mat2->bool`]
         QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
       REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET] THEN
       DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     UNDISCH_TAC `x IN int_form_ratios_c rational_field G` THEN
     REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
     DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
       (X_CHOOSE_THEN `gg:complex->complex` (X_CHOOSE_THEN
        `pf:(1->num)->int` (X_CHOOSE_THEN `pg:(1->num)->int`
         STRIP_ASSUME_TAC))))) THEN
     FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
       try fst(dest_var(lhs(concl th))) = "x" with Failure _ -> false)) THEN
     MP_TAC(ISPECL [`f:complex->complex`; `gg:complex->complex`;
                    `pf:(1->num)->int`; `pg:(1->num)->int`]
       LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
     USE_THEN "pf" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
       `gg:complex->complex`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
     USE_THEN "rat" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
       `gg:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]];
   SUBGOAL_THEN `p(ring_0(laurent_field complex_ring)) =
                 ring_0(laurent_field complex_ring) /\
                 p(ring_1(laurent_field complex_ring)) =
                 ring_1(laurent_field complex_ring)` STRIP_ASSUME_TAC THENL
    [MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
     REWRITE_TAC[FIELD_COMPLEX_RING] THEN
     DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (CONJUNCT1 th))
       THEN MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 (CONJUNCT1 th))) THEN
     REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
     REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
     USE_THEN "cst" (fun th -> REWRITE_TAC[th]);
     ALL_TAC] THEN
   MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN
   CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
   CONJ_TAC THENL [CONJ_TAC THENL [(REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);
       CONJ_TAC THENL [(CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     EXISTS_TAC `ring_0(laurent_field rational_field)` THEN
     ASM_REWRITE_TAC[]); CONJ_TAC THENL [(CONJ_TAC THENL [ASM_REWRITE_TAC[];
         ALL_TAC] THEN
     EXISTS_TAC `ring_1(laurent_field rational_field)` THEN
     ASM_REWRITE_TAC[]); CONJ_TAC THENL [(X_GEN_TAC
         `x:(((1->num)->real)#((1->num)->real)->bool)` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
       `z:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC)) THEN
     CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
     EXISTS_TAC `ring_neg (laurent_field rational_field) z` THEN
     ASM_SIMP_TAC[]); CONJ_TAC THENL [(MAP_EVERY X_GEN_TAC
      [`x:(((1->num)->real)#((1->num)->real)->bool)`;
       `y:(((1->num)->real)#((1->num)->real)->bool)`] THEN
     DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
         `z1:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
         `z2:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC)))
     THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
     EXISTS_TAC `ring_add (laurent_field rational_field) z1 z2` THEN
     ASM_SIMP_TAC[]); (MAP_EVERY X_GEN_TAC
      [`x:(((1->num)->real)#((1->num)->real)->bool)`;
       `y:(((1->num)->real)#((1->num)->real)->bool)`] THEN
     DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
         `z1:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
         `z2:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC)))
     THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
     EXISTS_TAC `ring_mul (laurent_field rational_field) z1 z2` THEN
     ASM_SIMP_TAC[])]]]]]; (X_GEN_TAC
         `x:(((1->num)->real)#((1->num)->real)->bool)` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
       `z:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC)) THEN
     CONJ_TAC THENL [ASM_SMT_TAC[IN_SUBFIELD_INV]; ALL_TAC] THEN
     EXISTS_TAC `ring_inv (laurent_field rational_field) z` THEN
     ASM_SIMP_TAC[IN_SUBFIELD_INV])]]);;

(* The induced ring endomorphism of the rational q-expansion field. *)

let QEXP_FUNCTION_FIELD_C_SLASH_PULL_HOM_POSDET =
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!G gm p s.
     ((ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
      &0 < ring_matrix_det integer_ring gm /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!w f gg. modular_form w G f /\ modular_form w G gg /\
              ~(!n. qcoefficient (&1) gg n = Cx(&0))
              ==> p (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) gg (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                      (m one)))) /\
     s = {x | ?k f gg. modular_form k G f /\ modular_form k G gg /\
                      ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) gg (m one)))}) /\
     (!w f gg pf pg.
        modular_form w G f /\ modular_form w G gg /\
        is_integral_qexp f pf /\ is_integral_qexp gg pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
                laurent_coeffmap (rational_field,complex_ring) Cx y =
                ring_div (laurent_field complex_ring)
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                    (m one)))
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                    (m one))))
     ==> ?sg. (!x. ~(x IN ring_carrier(qexp_function_field_c rational_field
         G)) ==> sg x = x) /\
              (!x. x IN ring_carrier(qexp_function_field_c rational_field G)
                   ==> sg x IN ring_carrier(qexp_function_field_c
                       rational_field G) /\
                       laurent_coeffmap (rational_field,complex_ring) Cx (sg
                           x) = p(laurent_coeffmap
                           (rational_field,complex_ring) Cx x)) /\
              ring_homomorphism(qexp_function_field_c rational_field G,
                                qexp_function_field_c rational_field G) sg`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th0 -> LABEL_TAC "psi"
    (MATCH_MP QEXP_FUNCTION_FIELD_C_SLASH_PULL_RATIONAL_POSDET th0) THEN
    MP_TAC th0) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> LABEL_TAC "H" th THEN
    MP_TAC(MATCH_MP FORM_RATIO_SLASH_PULL_HOM_POSDET th) THEN
    MP_TAC(MATCH_MP FORM_RATIO_SLASH_PULL_NEG_INV_POSDET th))
   (LABEL_TAC "rat")) THEN
  DISCH_THEN(LABEL_TAC "ni") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
    (CONJUNCTS_THEN2 (LABEL_TAC "am") (LABEL_TAC "cst"))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(qexp_function_field_c rational_field G)
        ==> laurent_coeffmap (rational_field,complex_ring) Cx x IN s`
  (LABEL_TAC "c7") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_COEFFMAP_CX_RATIO THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "H" (LABEL_TAC "pf" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2) THEN
  REMOVE_THEN "H" (K ALL_TAC) THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field complex_ring`;
                 `laurent_coeffmap (rational_field,complex_ring) Cx`]
    FIELD_HOMOMORPHISM_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ring_carrier(qexp_function_field_c rational_field G)
                subfield_of laurent_field rational_field` ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subfield_of; subring_of;
    SUBSET]) THEN
  SUBGOAL_THEN
   `ring_0 (qexp_function_field_c rational_field G) =
      ring_0 (laurent_field rational_field) /\
    ring_1 (qexp_function_field_c rational_field G) =
      ring_1 (laurent_field rational_field) /\
    ring_neg (qexp_function_field_c rational_field G) =
      ring_neg (laurent_field rational_field) /\
    ring_add (qexp_function_field_c rational_field G) =
      ring_add (laurent_field rational_field) /\
    ring_mul (qexp_function_field_c rational_field G) =
      ring_mul (laurent_field rational_field)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_THEN(LABEL_TAC "inj") THEN
  USE_THEN "psi" (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `sg0:(((1->num)->real)#((1->num)->real)->bool)->
                       (((1->num)->real)#((1->num)->real)->bool)` (LABEL_TAC
                           "sgdef")) THEN
  EXISTS_TAC
   `\x. if x IN ring_carrier(qexp_function_field_c rational_field G)
        then (sg0:(((1->num)->real)#((1->num)->real)->bool)->
                  (((1->num)->real)#((1->num)->real)->bool)) x else x` THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN `p(ring_0(laurent_field complex_ring)) =
                  ring_0(laurent_field complex_ring) /\
                  p(ring_1(laurent_field complex_ring)) =
                  ring_1(laurent_field complex_ring)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING] THEN
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (CONJUNCT1 th))
        THEN MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 (CONJUNCT1 th))) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      USE_THEN "cst" (fun th -> REWRITE_TAC[th]);
      ALL_TAC]  THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL]]);;

(* The pulls by gm and by its adjugate are mutually inverse: the factor      *)
(* det(gm)^-k cancels in a ratio of forms of weight k.                       *)

let FORM_RATIO_SLASH_PULL_ADJ_INVERSE_POSDET = prove
 (`!G gm p q s.
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\
         &0 < ring_matrix_det integer_ring gm /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!k h. modular_form k G h
            ==> modular_form k G (modular_slash (&k) (mat2_adj gm) h)) /\
     (!w f gg. modular_form w G f /\ modular_form w G gg /\
              ~(!n. qcoefficient (&1) gg n = Cx(&0))
              ==> p (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) gg (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                      (m one)))) /\
     (!w f gg. modular_form w G f /\ modular_form w G gg /\
              ~(!n. qcoefficient (&1) gg n = Cx(&0))
              ==> q (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) gg (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num.
                        qcoefficient (&1) (modular_slash (&w) (mat2_adj gm) f)
                            (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1)
                      (modular_slash (&w) (mat2_adj gm) gg) (m
                         one)))) /\
     s = {x | ?k f gg. modular_form k G f /\ modular_form k G gg /\
                      ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) gg (m one)))}
     ==> !z. z IN s ==> p(q z) = z /\ q(p z) = z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "pf") (CONJUNCTS_THEN2 (LABEL_TAC "qf")
      SUBST1_TAC)))))) THEN
  SUBGOAL_THEN `&0 <
      ring_matrix_det integer_ring(mat2_adj gm)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MAT2_DET_ADJ]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `f:complex->complex`
    (X_CHOOSE_THEN `gg:complex->complex` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    try fst(dest_var(lhs(concl th))) = "z" with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `!am bm. &0 < ring_matrix_det integer_ring am /\
       &0 < ring_matrix_det integer_ring bm /\
          (!k h. modular_form k G h
           ==> modular_form k G (modular_slash (&k) am h)) /\
          (!k h. modular_form k G h
           ==> modular_form k G (modular_slash (&k) bm h)) /\
          (!k (h:complex->complex) z. z IN upper_halfplane
                 ==> modular_slash (&k) am (modular_slash (&k) bm h) z =
                     inv(Cx(real_of_int(ring_matrix_det integer_ring
                                        (gm:mat2))) pow k) * h z)
          ==> modular_form k G (modular_slash (&k) bm (f:complex->complex)) /\
              modular_form k G (modular_slash (&k) bm (gg:complex->complex)) /\
              ~(!n. qcoefficient (&1) (modular_slash (&k) bm gg) n = Cx(&0)) /\
              ring_div (laurent_field complex_ring)
               (laurent_embed complex_ring
                 (\m:1->num. qcoefficient (&1)
                  (modular_slash (&k) am (modular_slash (&k) bm f)) (m one)))
               (laurent_embed complex_ring
                 (\m:1->num.
                    qcoefficient (&1)
                        (modular_slash (&k) am (modular_slash (&k) bm gg))
                            (m one))) =
              ring_div (laurent_field complex_ring)
               (laurent_embed complex_ring
                 (\m:1->num. qcoefficient (&1) f (m one)))
               (laurent_embed complex_ring
                 (\m:1->num. qcoefficient (&1) gg (m one)))`
  (LABEL_TAC "aux") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `modular_form k G (modular_slash (&k) bm (f:complex->complex)) /\
      modular_form k G (modular_slash (&k) bm (gg:complex->complex))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(!n. qcoefficient (&1) (modular_slash (&k) bm (gg:complex->complex)) n =
        Cx(&0))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC QEXP1_RATIO_EQ_CROSS THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
        MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN
        ASM_SIMP_TAC[] THEN NO_TAC) THENL
     [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  USE_THEN "aux" (MP_TAC o SPECL [`gm:mat2`; `mat2_adj gm`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SLASH_ADJ_SLASH_POSDET]; STRIP_TAC] THEN
  USE_THEN "aux" (MP_TAC o SPECL [`mat2_adj gm`; `gm:mat2`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SLASH_SLASH_ADJ_POSDET]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "qf" (MP_TAC o SPECL [`k:num`; `f:complex->complex`;
      `gg:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pf"
    (MP_TAC o SPECL [`k:num`; `modular_slash (&k) (mat2_adj gm) f`;
      `modular_slash (&k) (mat2_adj gm) (gg:complex->complex)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "pf" (MP_TAC o SPECL [`k:num`; `f:complex->complex`;
      `gg:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "qf" (MP_TAC o SPECL [`k:num`; `modular_slash (&k) gm f`;
      `modular_slash (&k) gm (gg:complex->complex)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]]);;

(* The slash automorphism of the rational q-expansion function field for a
   matrix of positive determinant. *)

let QEXP_FUNCTION_FIELD_C_SLASH_AUTOMORPHISM_POSDET =
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!G gm.
     (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
         &0 < ring_matrix_det integer_ring gm /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!k h. modular_form k G h
            ==> modular_form k G (modular_slash (&k) (mat2_adj gm) h)) /\
     (!w f gg pf pg.
        modular_form w G f /\ modular_form w G gg /\
        is_integral_qexp f pf /\ is_integral_qexp gg pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
                laurent_coeffmap (rational_field,complex_ring) Cx y =
                ring_div (laurent_field complex_ring)
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                    (m one)))
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                    (m one)))) /\
     (!w f gg pf pg.
        modular_form w G f /\ modular_form w G gg /\
        is_integral_qexp f pf /\ is_integral_qexp gg pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
                laurent_coeffmap (rational_field,complex_ring) Cx y =
                ring_div (laurent_field complex_ring)
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1)
                    (modular_slash (&w) (mat2_adj gm) f)
                    (m one)))
                 (laurent_embed complex_ring
                   (\m:1->num.
                      qcoefficient (&1) (modular_slash (&w) (mat2_adj gm) gg)
                          (m one))))
     ==> ?sg. sg IN group_carrier
                 (galois_group(rational_field,
                               qexp_function_field_c rational_field G)
                              (laurent_const rational_field)) /\
              !w f gg pf pg.
                modular_form w G f /\ modular_form w G gg /\
                is_integral_qexp f pf /\ is_integral_qexp gg pg /\
                ~(int_series_c rational_field pg =
                  ring_0 (laurent_field rational_field))
                ==> laurent_coeffmap (rational_field,complex_ring) Cx
                     (sg (ring_div (laurent_field rational_field)
                           (int_series_c rational_field pf)
                           (int_series_c rational_field pg))) =
                    ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                        (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                        (m one)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ratp") (LABEL_TAC "ratq")))))) THEN
  SUBGOAL_THEN `&0 <
      ring_matrix_det integer_ring(mat2_adj gm)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MAT2_DET_ADJ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `gm:mat2`]
    FORM_RATIO_SLASH_PULL_EXISTS_POSDET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `p:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)` (LABEL_TAC "pf")) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `mat2_adj gm`]
    FORM_RATIO_SLASH_PULL_EXISTS_POSDET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `q:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)` (LABEL_TAC "qf")) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `gm:mat2`;
      `p:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)`;
    `{x | ?k f gg. modular_form k G f /\ modular_form k G gg /\
                ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                x = ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) f (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) gg (m one)))}`]
                           QEXP_FUNCTION_FIELD_C_SLASH_PULL_HOM_POSDET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
      num)->real)->bool)` (CONJUNCTS_THEN2 (LABEL_TAC "sg1")
    (CONJUNCTS_THEN2 (LABEL_TAC "sg2") (LABEL_TAC "sg3")))) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `mat2_adj gm`;
      `q:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)`;
    `{x | ?k f gg. modular_form k G f /\ modular_form k G gg /\
                ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                x = ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) f (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) gg (m one)))}`]
                           QEXP_FUNCTION_FIELD_C_SLASH_PULL_HOM_POSDET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `sq:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
      num)->real)->bool)` (CONJUNCTS_THEN2 (LABEL_TAC "sq1")
    (CONJUNCTS_THEN2 (LABEL_TAC "sq2") (LABEL_TAC "sq3")))) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `gm:mat2`;
      `p:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)`;
    `q:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool)`; `{x | ?k f gg. modular_form k G f
        /\ modular_form k G gg /\
                ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                x = ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) f (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) gg (m one)))}`]
                           FORM_RATIO_SLASH_PULL_ADJ_INVERSE_POSDET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pq")] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `gm:mat2`;
      `p:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)`;
    `{x | ?k f gg. modular_form k G f /\ modular_form k G gg /\
                ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                x = ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) f (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) gg (m one)))}`]
                           FORM_RATIO_SLASH_PULL_HOM_POSDET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "cst" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(qexp_function_field_c rational_field G) ==>
       laurent_coeffmap (rational_field,complex_ring) Cx x IN {x | ?k f gg.
       modular_form k G f /\ modular_form k G gg /\
                ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                x = ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) f (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) gg (m one)))}`
  (LABEL_TAC "c7") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_COEFFMAP_CX_RATIO THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_THEN(LABEL_TAC "inj") THEN
  SUBGOAL_THEN `ring_carrier(qexp_function_field_c rational_field G) SUBSET
      ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!x.
      sg((sq:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
      real)#((1->num)->real)->bool)) x) = x) /\ (!x.
      sq((sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
      real)#((1->num)->real)->bool)) x) = x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `x:(((1->num)->real)#((1->num)->real)->bool)` THEN
    ASM_CASES_TAC `x IN ring_carrier(qexp_function_field_c rational_field G)`
        THEN ASM_SIMP_TAC[] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
      `sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
      num)->real)->bool)` THEN CONJ_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PERMUTES_BIJECTIONS THEN EXISTS_TAC
         `sq:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
         real)#((1->num)->real)->bool)` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
      EXISTS_TAC
          `sq:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
          real)#((1->num)->real)->bool)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:real` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
      SUBGOAL_THEN `laurent_const rational_field c IN
          ring_carrier(qexp_function_field_c rational_field G)`
      ASSUME_TAC THENL
       [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBFIELD_GENERATED_SUBSET_CARRIER)
            THEN
        REWRITE_TAC[IN_INTER; IN_UNION; IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
        DISJ1_TAC THEN EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "inj" MATCH_MP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `c:real`]
        LAURENT_COEFFMAP_CONST) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom;
                  ASSUME `c IN ring_carrier rational_field`] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "cst" (fun th -> REWRITE_TAC[th])];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg) IN
                       ring_carrier(qexp_function_field_c rational_field G)`
                       ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `G:mat2->bool`]
        QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C] THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
        `gg:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `gg:complex->complex`;
                   `pf:(1->num)->int`; `pg:(1->num)->int`]
      LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    USE_THEN "pf" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
      `gg:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* If a nonzero integer multiple of every slashed form of weight w with
   integral q-expansion has an integral q-expansion, the slashed ratios of
   weight w are rational. *)

let FORM_RATIO_SLASH_RATIONAL_OF_CMUL_POSDET =
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!G am w (f:complex->complex) (gg:complex->complex) pf pg.
     (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
         &0 < ring_matrix_det integer_ring am /\
     (!h. modular_form w G h ==> modular_form w G (modular_slash (&w) am h)) /\
     (!h p. modular_form w G h /\ is_integral_qexp h p
            ==> ?D p1. ~(D = &0) /\
                       is_integral_qexp
                        (\z. Cx(real_of_int D) * modular_slash (&w) am h z)
                                        p1) /\
     modular_form w G f /\ modular_form w G gg /\
     is_integral_qexp f pf /\ is_integral_qexp gg pg /\
     ~(int_series_c rational_field pg = ring_0 (laurent_field rational_field))
     ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
             laurent_coeffmap (rational_field,complex_ring) Cx y =
             ring_div (laurent_field complex_ring)
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) am f)
                 (m one)))
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) am gg)
                 (m one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h p. modular_form w G h /\ is_integral_qexp h p
          ==> ?D h1 p1. ~(D = &0) /\ modular_form w G h1 /\
                        is_integral_qexp h1 p1 /\
                        (!z. z IN upper_halfplane
                             ==> h1 z =
                                 Cx(real_of_int D) *
                                     modular_slash (&w) am h z)`
  (LABEL_TAC "cm") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`h:complex->complex`; `p:(1->num)->int`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`D:int`; `\z. Cx(real_of_int D) *
      modular_slash (&w) am (h:complex->complex) z`;
      `p1:(1->num)->int`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULAR_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "cm" (fun th ->
    MP_TAC(SPECL [`f:complex->complex`; `pf:(1->num)->int`] th) THEN
    MP_TAC(SPECL [`gg:complex->complex`; `pg:(1->num)->int`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D':int` (X_CHOOSE_THEN `g1:complex->complex`
    (X_CHOOSE_THEN `q1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `D:int` (X_CHOOSE_THEN `f1:complex->complex`
    (X_CHOOSE_THEN `p1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `!k (h:complex->complex). modular_form k G h
                ==> qexp1 h` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form w G (modular_slash (&w) am (f:complex->complex))
      /\
                modular_form w G (modular_slash (&w) am (gg:complex->complex))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (f1:complex->complex) /\ qexp1 (g1:complex->complex) /\
                qexp1 (modular_slash (&w) am (f:complex->complex)) /\
                qexp1 (modular_slash (&w) am (gg:complex->complex))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `w:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `gg:complex->complex`;
                 `pf:(1->num)->int`; `pg:(1->num)->int`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `~(!n. qcoefficient (&1) (modular_slash (&w) am (gg:complex->complex)) n =
      Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
    EXISTS_TAC `G:mat2->bool` THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Fq = \z. Cx(real_of_int D') * (f1:complex->complex) z` THEN
  ABBREV_TAC `Gq = \z. Cx(real_of_int D) * (g1:complex->complex) z` THEN
  SUBGOAL_THEN
   `modular_form w G Fq /\ modular_form w G Gq /\
    is_integral_qexp Fq (\m:1->num. (D':int) * (p1:(1->num)->int) m) /\
        is_integral_qexp Gq (\m:1->num. (D:int) * (q1:(1->num)->int) m) /\
    !z. z IN upper_halfplane
        ==> Fq z * modular_slash (&w) am (gg:complex->complex) z =
            modular_slash (&w) am (f:complex->complex) z * Gq z`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Fq"; "Gq"] THEN
    SIMP_TAC[MODULAR_FORM_CMUL;
      ASSUME `modular_form w G (f1:complex->complex)`;
      ASSUME `modular_form w G (g1:complex->complex)`] THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    SIMP_TAC[QCOEFF_CMUL_QEXP1; ASSUME `qexp1 (f1:complex->complex)`;
             ASSUME `qexp1 (g1:complex->complex)`] THEN
    REWRITE_TAC[REWRITE_RULE[IS_INTEGRAL_QEXP]
                 (ASSUME `is_integral_qexp (f1:complex->complex) p1`);
                REWRITE_RULE[IS_INTEGRAL_QEXP]
                 (ASSUME `is_integral_qexp (g1:complex->complex) q1`);
                int_mul_th; CX_MUL] THEN
    SIMP_TAC[ASSUME `!z. z IN upper_halfplane ==> (f1:complex->complex) z =
                         Cx(real_of_int D) * modular_slash (&w) am f z`;
             ASSUME `!z. z IN upper_halfplane ==> (g1:complex->complex) z =
                         Cx(real_of_int D') * modular_slash (&w) am gg z`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int D = &0) /\ ~(real_of_int D' = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(!n. qcoefficient (&1) Gq n = Cx(&0))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `qcoefficient (&1) Gq =
      \n. Cx(real_of_int D) *
          Cx(real_of_int D') *
          qcoefficient (&1) (modular_slash (&w) am (gg:complex->complex)) n`
    SUBST1_TAC THENL
     [EXPAND_TAC "Gq" THEN ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1] THEN
      SUBGOAL_THEN
       `qcoefficient (&1) (g1:complex->complex) =
        qcoefficient (&1)
         (\z. Cx(real_of_int D') *
          modular_slash (&w) am (gg:complex->complex) z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
             [`Cx(real_of_int D')`; `modular_slash (&w) am
              (gg:complex->complex)`]
        QCOEFF_CMUL_QEXP1) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ];
    ALL_TAC] THEN
  EXISTS_TAC `ring_div (laurent_field rational_field)
               (int_series_c rational_field (\m:1->num. (D':int) *
                   (p1:(1->num)->int) m))
               (int_series_c rational_field (\m:1->num. (D:int) *
                   (q1:(1->num)->int) m))` THEN
  SUBGOAL_THEN `~(int_series_c rational_field (\m:1->num. (D:int) *
      (q1:(1->num)->int) m) =
                  ring_0 (laurent_field rational_field))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(!n. qcoefficient (&1) Gq n = Cx(&0))` THEN
    REWRITE_TAC[GSYM LAURENT_EMBED_QCOEFF_EQ_0] THEN
    MP_TAC(ISPECL [`Gq:complex->complex`; `\m:1->num. (D:int) *
        (q1:(1->num)->int) m`]
      INT_SERIES_C_COMPLEX_OF_INTEGRAL_QEXP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
                   `\m:1->num. (D:int) * (q1:(1->num)->int) m`]
                       LAURENT_COEFFMAP_INT_SERIES_C) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `G:mat2->bool`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `Fq:complex->complex`;
      `Gq:complex->complex`; `\m:1->num. (D':int) * (p1:(1->num)->int) m`;
      `\m:1->num. (D:int) * (q1:(1->num)->int) m`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fq:complex->complex`; `Gq:complex->complex`;
                 `\m:1->num. (D':int) * (p1:(1->num)->int) m`; `\m:1->num.
                     (D:int) * (q1:(1->num)->int) m`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 Fq /\ qexp1 Gq` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `w:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_CROSS; LAURENT_EMBED_QCOEFF_IN;
               LAURENT_EMBED_QCOEFF_EQ_0] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`Fq:complex->complex`;
      `modular_slash (&w) am (gg:complex->complex)`] QEXP1_LAURENT_SERIES_MUL)
      THEN
    MP_TAC(ISPECL
           [`modular_slash (&w) am (f:complex->complex)`;
            `Gq:complex->complex`]
      QEXP1_LAURENT_SERIES_MUL)) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
  AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  ASM_SIMP_TAC[]);;

(* The same from integrality in even weights only: f/g = (f g)/(g g).        *)

let FORM_RATIO_SLASH_RATIONAL_OF_EVEN_CMUL = prove
 (`!G am w (f:complex->complex) (gg:complex->complex) pf pg.
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\
         &0 < ring_matrix_det integer_ring am /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) am h))
         /\
     (!k h p. EVEN k /\ modular_form k G h /\ is_integral_qexp h p
              ==> ?D p1. ~(D = &0) /\
                         is_integral_qexp
                          (\z. Cx(real_of_int D) * modular_slash (&k) am h z)
                              p1) /\
     modular_form w G f /\ modular_form w G gg /\
     is_integral_qexp f pf /\ is_integral_qexp gg pg /\
     ~(int_series_c rational_field pg = ring_0 (laurent_field rational_field))
     ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
             laurent_coeffmap (rational_field,complex_ring) Cx y =
             ring_div (laurent_field complex_ring)
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) am f)
                 (m one)))
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) am gg)
                 (m one)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k (h:complex->complex). modular_form k G h ==> qexp1 h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form w G (modular_slash (&w) am (f:complex->complex)) /\
    modular_form w G (modular_slash (&w) am (gg:complex->complex))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (f:complex->complex) /\ qexp1 (gg:complex->complex) /\
    qexp1 (modular_slash (&w) am (f:complex->complex)) /\
    qexp1 (modular_slash (&w) am (gg:complex->complex))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `gg:complex->complex`;
                 `pf:(1->num)->int`; `pg:(1->num)->int`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `~(!n. qcoefficient (&1) (modular_slash (&w) am (gg:complex->complex)) n =
      Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h p. modular_form (w + w) G h /\ is_integral_qexp h p
          ==> ?D p1. ~(D = &0) /\
                     is_integral_qexp
                      (\z. Cx(real_of_int D) * modular_slash (&(w + w)) am h z)
                          p1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `p:(1->num)->int` THEN ASM_REWRITE_TAC[EVEN_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(int_series_c rational_field
       (ring_mul (powser_ring integer_ring (:1)) (pg:(1->num)->int) pg) =
      ring_0 (laurent_field rational_field))`
  ASSUME_TAC THENL
   [SIMP_TAC[INT_SERIES_C_MUL; FIELD_RATIONAL_FIELD] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_INT_SERIES_C FIELD_RATIONAL_FIELD) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                POWSER_RING_INTEGER_RING_CARRIER] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 LAURENT_FIELD; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:mat2->bool`; `am:mat2`; `w + w`;
    `\z. (f:complex->complex) z * (gg:complex->complex) z`;
    `\z. (gg:complex->complex) z * gg z`;
    `ring_mul (powser_ring integer_ring (:1)) (pf:(1->num)->int) pg`;
    `ring_mul (powser_ring integer_ring (:1)) (pg:(1->num)->int) pg`]
   FORM_RATIO_SLASH_RATIONAL_OF_CMUL_POSDET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FORM_PRODUCT; IS_INTEGRAL_QEXP_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[SLASH_PRODUCT] THEN
  MATCH_MP_TAC QEXP1_RATIO_EQ_CROSS THEN REPEAT CONJ_TAC THEN
  FIRST
   [ASM_SIMP_TAC[QEXP1_MUL; ETA_AX] THEN NO_TAC;
    MP_TAC(ISPECL
     [`modular_slash (&w) am (gg:complex->complex)`; `modular_slash (&w) am
      (gg:complex->complex)`;
      `modular_slash (&w) am (gg:complex->complex)`; `modular_slash (&w) am
          (gg:complex->complex)`]
     QEXP1_RATIO_ADD_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

the_interface := mg_ops_posdet_saved_interface;;
type_invention_error := mg_ops_posdet_saved_tie;;
