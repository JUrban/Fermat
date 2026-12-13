(* ========================================================================= *)
(* The Fricke automorphism of X_H(M) and the diamond operators.              *)
(*                                                                           *)
(* Let W = (0 -1; M 0). For g in Gamma_0(M) the matrix g W g is d W with d   *)
(* in Gamma_1(M) (GAMMA0_FRICKE_CONJ), so on a modular form f of Gamma_H(M)  *)
(* the slashes satisfy ((f|g)|W)|g = f|W (SLASH_GAMMA0_FRICKE_GAMMA0). An    *)
(* automorphism wf of the function field of X_H(M) over k with the slash     *)
(* property of the Fricke automorphism (FRICKE_AUT_XH of                     *)
(* FLT/mg_pair_fricke_aut.ml: x q(g) = q(f) gives wf(x) q(g|W) =             *)
(* q(f|W) after an embedding of k into the complex numbers) therefore        *)
(* satisfies <d> o wf o <d> = wf for the diamond automorphism <d> of every d *)
(* prime to M (FRICKE_DIAMOND_FIELD), and the same holds for the actions on  *)
(* the Jacobian (FRICKE_PIC0_DIAMOND).                                       *)
(* ========================================================================= *)

let mg_pair_fricke_dia_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pair_fricke_pic0.ml";;
type_invention_error := true;;

let mg_pair_fricke_dia_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The slash of two functions that agree on the upper half plane.            *)
(* ------------------------------------------------------------------------- *)

let SLASH_EQ_UHP = prove
 (`!k gm (f:complex->complex) f' z.
     &0 < ring_matrix_det integer_ring gm /\ z IN upper_halfplane /\
         (!u. u IN upper_halfplane ==> f u = f' u)
     ==> modular_slash (&k) gm f z = modular_slash (&k) gm f' z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation of the Fricke matrix by Gamma_0(M): g W g = d W with d in     *)
(* Gamma_1(M).                                                               *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_FRICKE_CONJ = prove
 (`!M gm. gm IN congruence_subgroup_0 M
          ==> ?dl. dl IN congruence_subgroup_1 M /\
                   ring_matrix_mul integer_ring
                       (ring_matrix_mul integer_ring gm
                        (ring_mat2 (&0) (-- &1) (&M) (&0))) gm =
                   ring_matrix_mul integer_ring dl
                       (ring_mat2 (&0) (-- &1) (&M) (&0))`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`M:num`; `a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` SUBST_ALL_TAC) THEN
  EXISTS_TAC
   `(ring_mat2 (a * d - b * b * &M) (a * (b - e)) (-- d * &M * (b - e))
     (a * d - &M * e * e):mat2)` THEN
  REWRITE_TAC[IN_GAMMA1; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
  REPEAT CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE;
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    CONV_TAC INT_RING;
    CONV_TAC INT_RING;
    CONV_TAC INT_RING;
    CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Hence on a form of Gamma_H(M): ((f|g)|W)|g = f|W for g in Gamma_0(M).     *)
(* ------------------------------------------------------------------------- *)

let SLASH_GAMMA0_FRICKE_GAMMA0 = prove
 (`!w M Hs gm (f:complex->complex) z.
     ~(M = 0) /\ 1 IN Hs /\ modular_form w (gammaH M Hs) f /\
     gm IN congruence_subgroup_0 M /\ z IN upper_halfplane
     ==> modular_slash (&w) gm
         (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0))
          (modular_slash (&w) gm f)) z =
         modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0)) f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `M:num` FRICKE_MAT_DET_POS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (gm:mat2) = &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `gm:mat2`] GAMMA0_IN_SL2Z) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `gm:mat2`] GAMMA0_FRICKE_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `dl IN gammaH M Hs` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA1_SUBSET_GAMMAH; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (dl:mat2) = &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `Hs:num->bool`] GAMMAH_SUBSET_SL2Z) THEN
    REWRITE_TAC[SUBSET; MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <
       ring_matrix_det
           integer_ring(ring_matrix_mul integer_ring gm
                        (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)) /\
    &0 < ring_matrix_det integer_ring gm /\
        &0 < ring_matrix_det integer_ring (dl:mat2)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_LID; INT_LT_01]; ALL_TAC]
   THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `modular_slash (&w) gm
       (modular_slash (&w)
        (ring_matrix_mul integer_ring gm
         (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)) f)
            z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SLASH_EQ_UHP THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SLASH_MUL THEN ASM_REWRITE_TAC[INT_LT_01];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`w:num`; `ring_matrix_mul integer_ring (gm:mat2)
    (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)`; `gm:mat2`;
    `f:complex->complex`; `z:complex`] SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_LT_01] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`w:num`; `dl:mat2`; `(ring_mat2 (&0) (-- &1) (&M) (&0):mat2)`;
                 `f:complex->complex`; `z:complex`] SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SLASH_EQ_UHP THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
  UNDISCH_TAC `modular_form w (gammaH M Hs) (f:complex->complex)` THEN
  REWRITE_TAC[MODULAR_FORM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The Fricke automorphism and the diamond automorphisms of the field.       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Every element of the function field of X_H(M) over k is, after iota, a    *)
(* ratio of the q-expansions of two forms of Gamma_H(M).                     *)
(* ------------------------------------------------------------------------- *)

let XH_FUNCTION_FIELD_BAR_COEFFMAP_RATIO = prove
 (`!(k:B ring) (h:real->B) (iota:B->complex) M (H:int->bool) y.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ring_homomorphism (k,complex_ring) iota /\
     zmod_unit_subgroup M {n | &n IN H} /\
     y IN ring_carrier (laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
     ==> y IN ring_carrier(laurent_field k) /\
         ?w f gg. modular_form w (gammaH M {n | &n IN H}) f /\
                  modular_form w (gammaH M {n | &n IN H}) gg /\
                  ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                  ring_mul (laurent_field complex_ring)
                   (laurent_coeffmap (k,complex_ring) iota y)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) gg (m one))) =
                  laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) f (m one))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  SUBGOAL_THEN
   `laurent_base_change (rational_field,k:B ring) (h:real->B)
     (xh_function_field M (H:int->bool)) =
    qexp_function_field_c k (gammaH M {n | &n IN H})`
  SUBST1_TAC THENL
   [REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `iota:B->complex`; `gammaH M {n | &n IN (H:int->bool)}`;
    `{x | ?w f gg. modular_form w (gammaH M {n | &n IN (H:int->bool)}) f /\
                   modular_form w (gammaH M {n | &n IN H}) gg /\
                   ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                   x = ring_div (laurent_field complex_ring)
                        (laurent_embed complex_ring
                          (\m:1->num. qcoefficient (&1) f (m one)))
                        (laurent_embed complex_ring
                          (\m:1->num. qcoefficient (&1) gg (m one)))}`;
    `y:((1->num)->B)#((1->num)->B)->bool`]
   QEXP_FUNCTION_FIELD_C_COEFFMAP_RATIO) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN
    ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_DIV_MUL_SELF THEN
  ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_EQ_0] THEN
  MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The diamond law on the field: for d prime to M and an automorphism wf     *)
(* with the slash property of the Fricke automorphism,                       *)
(* <d> (wf (<d> x)) = wf x.                                                  *)
(* ------------------------------------------------------------------------- *)

let FRICKE_DIAMOND_FIELD = prove
 (`!(k:B ring) (h:real->B) (iota:B->complex) M (H:int->bool) wf d x.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ring_homomorphism (k,complex_ring) iota /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     wf IN group_carrier
            (galois_group
              (k,laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
              (laurent_const k)) /\
     (!x w f gg.
        x IN ring_carrier (laurent_base_change (rational_field,k) h
                            (xh_function_field M H)) /\
        modular_form w (gammaH M {n | &n IN H}) f /\
        modular_form w (gammaH M {n | &n IN H}) gg /\
        ring_mul (laurent_field complex_ring)
         (laurent_coeffmap (k,complex_ring) iota x)
         (laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) gg (m one))) =
        laurent_embed complex_ring
         (\m:1->num. qcoefficient (&1) f (m one))
        ==> ring_mul (laurent_field complex_ring)
             (laurent_coeffmap (k,complex_ring) iota (wf x))
             (slash_qexp_c w gg (ring_mat2 (&0) (-- &1) (&M) (&0))) =
            slash_qexp_c w f (ring_mat2 (&0) (-- &1) (&M) (&0))) /\
     coprime(d,M) /\
     x IN ring_carrier (laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
     ==> diamond_aut_h_bar k h M H d
          (wf (diamond_aut_h_bar k h M H d x)) = wf x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "spec") STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `d:num`]
    EXISTS_IS_DIAMOND_AUT_H_BAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
  ABBREV_TAC
   `dm:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool) =
    diamond_aut_h_bar k h M H d` THEN
  MP_TAC(SPECL [`M:num`; `d:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!y w f gg.
        y IN ring_carrier (laurent_base_change (rational_field,k) h
                            (xh_function_field M H)) /\
        modular_form w (gammaH M {n | &n IN H}) f /\
        modular_form w (gammaH M {n | &n IN H}) gg /\
        ring_mul (laurent_field complex_ring)
         (laurent_coeffmap (k,complex_ring) iota y)
         (laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) gg (m one))) =
        laurent_embed complex_ring
         (\m:1->num. qcoefficient (&1) f (m one))
        ==> ring_mul (laurent_field complex_ring)
             (laurent_coeffmap (k,complex_ring) iota
               ((dm:(((1->num)->B)#((1->num)->B)->bool)->
                    (((1->num)->B)#((1->num)->B)->bool)) y))
             (slash_qexp_c w gg gm) =
            slash_qexp_c w f gm`
  (LABEL_TAC "dspec") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `iota:B->complex`; `M:num`; `H:int->bool`;
      `d:num`;
      `dm:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)`;
      `gm:mat2`; `y:((1->num)->B)#((1->num)->B)->bool`; `w:num`;
      `f:complex->complex`; `gg:complex->complex`]
     DIAMOND_AUT_H_BAR_SLASH_SPEC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(dm:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) x IN
    ring_carrier (laurent_base_change (rational_field,k) h
                   (xh_function_field M H)) /\
    (wf:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) (dm x) IN
    ring_carrier (laurent_base_change (rational_field,k) h
                   (xh_function_field M H)) /\
    dm (wf (dm x)) IN
    ring_carrier (laurent_base_change (rational_field,k) h
                   (xh_function_field M H)) /\
    wf x IN
    ring_carrier (laurent_base_change (rational_field,k) h
                   (xh_function_field M H))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `iota:B->complex`; `M:num`;
                 `H:int->bool`; `x:((1->num)->B)#((1->num)->B)->bool`]
    XH_FUNCTION_FIELD_BAR_COEFFMAP_RATIO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `gg:complex->complex` STRIP_ASSUME_TAC)) o CONJUNCT2) THEN
  SUBGOAL_THEN
   `modular_form w (gammaH M {n | &n IN (H:int->bool)})
       (modular_slash (&w) gm f) /\
    modular_form w (gammaH M {n | &n IN H}) (modular_slash (&w) gm gg) /\
    modular_form w (gammaH M {n | &n IN H})
     (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
      (modular_slash (&w) gm f)) /\
    modular_form w (gammaH M {n | &n IN H})
     (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
      (modular_slash (&w) gm gg)) /\
    modular_form w (gammaH M {n | &n IN H})
     (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) gg)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FORM_GAMMAH_SLASH_GAMMA0;
                 MODULAR_FORM_GAMMAH_SLASH_FRICKE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. modular_form w (gammaH M {n | &n IN (H:int->bool)}) u
        ==> qcoefficient (&1)
             (modular_slash (&w) gm
              (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
               (modular_slash (&w) gm u))) =
            qcoefficient (&1)
                (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) u)`
  (LABEL_TAC "sl") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC SLASH_GAMMA0_FRICKE_GAMMA0 THEN
    EXISTS_TAC `{n | &n IN (H:int->bool)}` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  REMOVE_THEN "sl" (fun th ->
    MP_TAC(SPEC `f:complex->complex` th) THEN
    MP_TAC(SPEC `gg:complex->complex` th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `integral_domain (laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!n. qcoefficient (&1)
      (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) gg) n =
          Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
    EXISTS_TAC `gammaH M {n | &n IN (H:int->bool)}` THEN
    ASM_SIMP_TAC[FRICKE_MAT_DET_POS] THEN
    MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier
              (laurent_base_change (rational_field,k:B ring) (h:real->B)
                (xh_function_field M (H:int->bool)))
        ==> laurent_coeffmap (k,complex_ring) iota y IN
            ring_carrier (laurent_field complex_ring) /\
            y IN ring_carrier (laurent_field k)`
  (LABEL_TAC "car") THENL
   [X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `iota:B->complex`; `M:num`;
                   `H:int->bool`; `y:((1->num)->B)#((1->num)->B)->bool`]
      XH_FUNCTION_FIELD_BAR_COEFFMAP_RATIO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field (k:B ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  USE_THEN "dspec" (MP_TAC o SPECL
   [`x:((1->num)->B)#((1->num)->B)->bool`; `w:num`; `f:complex->complex`;
    `gg:complex->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[slash_qexp_c] THEN DISCH_TAC THEN
  USE_THEN "spec" (MP_TAC o SPECL
   [`(dm:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) x`; `w:num`;
    `modular_slash (&w) gm (f:complex->complex)`;
    `modular_slash (&w) gm (gg:complex->complex)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[slash_qexp_c] THEN DISCH_TAC THEN
  USE_THEN "dspec" (MP_TAC o SPECL
   [`(wf:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool))
     (dm (x:((1->num)->B)#((1->num)->B)->bool))`; `w:num`;
    `modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
        (modular_slash (&w) gm (f:complex->complex))`;
    `modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
        (modular_slash (&w) gm (gg:complex->complex))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[slash_qexp_c] THEN DISCH_TAC THEN
  USE_THEN "spec" (MP_TAC o SPECL
   [`x:((1->num)->B)#((1->num)->B)->bool`; `w:num`; `f:complex->complex`;
    `gg:complex->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[slash_qexp_c] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,complex_ring) iota
     ((dm:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)) (wf (dm x))) =
    laurent_coeffmap (k,complex_ring) iota
     (wf (x:((1->num)->B)#((1->num)->B)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_field complex_ring`;
      `laurent_embed complex_ring
        (\m:1->num.
           qcoefficient (&1)
               (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) gg)
            (m one))`] THEN
    ASM_SIMP_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* The diamond law on the Jacobian.                                          *)
(* ========================================================================= *)

let FRICKE_PIC0_DIAMOND = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) wf d x.
     field k /\
     (!y. y IN ring_carrier (laurent_base_change (rational_field,k) h
                              (xh_function_field M H))
          ==> diamond_aut_h_bar k h M H d
               (wf (diamond_aut_h_bar k h M H d y)) = wf y) /\
     x IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))
     ==> diamond_h_bar k h M H d
          (IMAGE (frag_extend (frag_of o IMAGE wf))
            (diamond_h_bar k h M H d x)) =
         IMAGE (frag_extend (frag_of o IMAGE wf)) x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[diamond_h_bar; IMAGE_FRAG_EXTEND_IMAGE_COMPOSE] THEN
  MATCH_MP_TAC XH_PIC0_IMAGE_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`] THEN
  ASM_REWRITE_TAC[o_THM]);;

the_interface := mg_pair_fricke_dia_saved_interface;;
type_invention_error := mg_pair_fricke_dia_saved_tie;;
