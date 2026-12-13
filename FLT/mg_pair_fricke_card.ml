(* ========================================================================= *)
(* The Fricke automorphism of X_H(M) on the Jacobian: the law for the Hecke  *)
(* correspondences, and the four laws together.                              *)
(*                                                                           *)
(* Let W_N = (0 -1; N 0). The slash by W_(M l) of a function f is the slash  *)
(* by W_M followed by z |-> l z (SLASH_FRICKE_MUL_LEVEL), so on q-expansions *)
(* it is the slash by W_M followed by q |-> q^l                              *)
(* (LAURENT_EMBED_SLASH_FRICKE_MUL_LEVEL). The group Gamma_H(M) INTER        *)
(* Gamma_0(M l) is a Gamma_H'(M l) (XH_TOP_FUNCTION_FIELD_GAMMAH), so its    *)
(* function field over k has a Fricke automorphism wt (FRICKE_AUT_EXISTS of  *)
(* FLT/mg_pair_fricke_aut.ml). With the Fricke automorphism wf of the        *)
(* field of X_H(M) it satisfies wt(x) = (wf x)(q^l) for x in the field of    *)
(* X_H(M) (FRICKE_TOP_LEG_ALPHA), and since both are involutions also        *)
(* wt(x(q^l)) = wf x: wt exchanges the two degeneracy maps of the Hecke      *)
(* correspondence at l up to wf. By the lemma on correspondences and         *)
(* automorphisms (CURVE_PIC0_CORRESPONDENCE_IMAGE of                         *)
(* FLT/curvepushpull.ml) the action Wf of wf on the Jacobian carries         *)
(* the Hecke correspondence to its transpose: T^t o Wf = Wf o T              *)
(* (FRICKE_PIC0_HECKE).                                                      *)
(*                                                                           *)
(* The last theorem collects the four laws of the Fricke automorphism on the *)
(* Jacobian of X_H(M) over an algebraically closed field k that is algebraic *)
(* over the rationals: the Hecke law, the diamond law <d> Wf <d> = Wf        *)
(* (FLT/mg_pair_fricke_dia.ml), the involution and the law for the           *)
(* Frobenius elements Wf Sg = Sg <l> Wf (FLT/mg_pair_fricke_pic0.ml).        *)
(* ========================================================================= *)

let mg_pair_fricke_card_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pair_fricke_dia.ml";;
type_invention_error := false;;
needs "FLT/mg_ffk_joins.ml";;
type_invention_error := true;;

let mg_pair_fricke_card_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The q-expansion of z |-> g(l z) is the q-expansion of g with q replaced   *)
(* by q^l.                                                                   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_EMBED_QCOEFF_DILATE = prove
 (`!l (gf:complex->complex).
     ~(l = 0) /\ qexp1 gf
     ==> laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (\z. gf(Cx(&l) * z)) (m one)) =
         laurent_qexpand complex_ring l
          (laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) gf (m one)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
         [`0`; `l:num`; `(ring_matrix_1 integer_ring:int^2^2)`;
          `(ring_matrix_1 integer_ring:int^2^2)`; `gf:complex->complex`]
    LAURENT_EMBED_SLASH_DILATE) THEN
  REWRITE_TAC[SLASH_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT;
                  IN_MODULAR_GROUP_MAT2] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The slash by W_(M l) is the slash by W_M followed by z |-> l z.           *)
(* ------------------------------------------------------------------------- *)

let SLASH_FRICKE_MUL_LEVEL = prove
 (`!w M l (f:complex->complex) z.
     modular_slash (&w) (ring_mat2 (&0) (-- &1) (&(M * l)) (&0)) f z =
     modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0)) f (Cx(&l) * z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
              int_of_num_th;
              GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_LID; COMPLEX_ADD_RID; GSYM COMPLEX_MUL_ASSOC]);;

let LAURENT_EMBED_SLASH_FRICKE_MUL_LEVEL = prove
 (`!w M l (f:complex->complex).
     ~(l = 0) /\
         qexp1 (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0)) f)
     ==> laurent_embed complex_ring
          (\m:1->num.
             qcoefficient (&1)
              (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&(M * l)) (&0)) f)
                  (m one)) =
         laurent_qexpand complex_ring l
          (laurent_embed complex_ring
            (\m:1->num.
               qcoefficient (&1)
                   (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0)) f)
                (m one)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_slash (&w) (ring_mat2 (&0) (-- &1) (&(M * l)) (&0):int^2^2)
       (f:complex->complex) =
    (\z. modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):int^2^2) f
     (Cx(&l) * z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; SLASH_FRICKE_MUL_LEVEL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:num`; `modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):int^2^2)
    (f:complex->complex)`]
   LAURENT_EMBED_QCOEFF_DILATE) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The top field of the Hecke correspondence at l and its Fricke             *)
(* automorphism.                                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Gamma_H(M) INTER Gamma_0(M l) is a Gamma_Hs(M l), so the top field of the *)
(* correspondence at l is the function field of such a group.                *)
(* ------------------------------------------------------------------------- *)

let XH_TOP_FUNCTION_FIELD_GAMMAH = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
     field k /\ ring_homomorphism(rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ ~(l = 0)
     ==> ?Hs. zmod_unit_subgroup (M * l) Hs /\
              gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * l) =
              gammaH (M * l) Hs /\
              laurent_base_change (rational_field,k) h
               (xh_top_function_field_c rational_field M H (M * l)) =
              qexp_function_field_c k (gammaH (M * l) Hs)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `{n | &n IN (H:int->bool)}`]
    GAMMAH_CONGRUENCE_TYPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`M * l:num`;
    `gammaH M {n | &n IN (H:int->bool)} INTER congruence_subgroup_0 (M * l)`]
   EXISTS_EQ_GAMMAH_OF_GAMMA1_LE_OF_LE_GAMMA0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; INTER_SUBSET] THEN
    MATCH_MP_TAC GAMMA1_SUBSET_GAMMAH_INTER_GAMMA0 THEN CONJ_TAC THENL
     [CONV_TAC NUMBER_RULE; ASM_SMT_TAC[zmod_unit_subgroup]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H':int->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `{n | &n IN (H':int->bool)}` THEN
  ASM_REWRITE_TAC[xh_top_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C]);;

(* ------------------------------------------------------------------------- *)
(* The first leg: for automorphisms wf of the field of X_H(M) and wt of the  *)
(* top field with the slash properties for W_M and W_(M l), and x in the     *)
(* field of X_H(M): wt(x) = (wf x)(q^l).                                     *)
(* ------------------------------------------------------------------------- *)

let FRICKE_TOP_LEG_ALPHA = prove
 (`!(k:B ring) (h:real->B) (iota:B->complex) M (H:int->bool) Hs l wf wt x.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ring_homomorphism (k,complex_ring) iota /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ ~(l = 0) /\
     gammaH M {n | &n IN H} INTER congruence_subgroup_0 (M * l) =
         gammaH (M * l) Hs /\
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
     wt IN group_carrier
            (galois_group
              (k,qexp_function_field_c k (gammaH (M * l) Hs))
              (laurent_const k)) /\
     (!x w f gg.
        x IN ring_carrier (qexp_function_field_c k (gammaH (M * l) Hs)) /\
        modular_form w (gammaH (M * l) Hs) f /\
        modular_form w (gammaH (M * l) Hs) gg /\
        ring_mul (laurent_field complex_ring)
         (laurent_coeffmap (k,complex_ring) iota x)
         (laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) gg (m one))) =
        laurent_embed complex_ring
         (\m:1->num. qcoefficient (&1) f (m one))
        ==> ring_mul (laurent_field complex_ring)
             (laurent_coeffmap (k,complex_ring) iota (wt x))
             (laurent_embed complex_ring
               (\m:1->num.
                  qcoefficient (&1)
                   (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&(M * l)) (&0))
                    gg)
                   (m one))) =
            laurent_embed complex_ring
             (\m:1->num.
                qcoefficient (&1)
                 (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&(M * l)) (&0))
                  f)
                 (m one))) /\
     x IN ring_carrier (laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
     ==> wt x = laurent_qexpand k l (wf x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "grp") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "spec") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tspec") ASSUME_TAC))))))))))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `iota:B->complex`; `M:num`;
                 `H:int->bool`; `x:((1->num)->B)#((1->num)->B)->bool`]
    XH_FUNCTION_FIELD_BAR_COEFFMAP_RATIO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `gg:complex->complex` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `(wf:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) x IN
    ring_carrier (laurent_base_change (rational_field,k) h
                   (xh_function_field M H))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `iota:B->complex`; `M:num`;
                 `H:int->bool`;
                 `(wf:(((1->num)->B)#((1->num)->B)->bool)->
                      (((1->num)->B)#((1->num)->B)->bool)) x`]
    XH_FUNCTION_FIELD_BAR_COEFFMAP_RATIO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `gammaH (M * l) Hs SUBSET gammaH M {n | &n IN (H:int->bool)}`
  ASSUME_TAC THENL
   [USE_THEN "grp" (SUBST1_TAC o SYM) THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier
     (laurent_base_change (rational_field,k:B ring) (h:real->B)
       (xh_function_field M (H:int->bool))) SUBSET
    ring_carrier (qexp_function_field_c k (gammaH (M * l) Hs))`
  ASSUME_TAC THENL
   [REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier (qexp_function_field_c k (gammaH (M * l) Hs))`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form w (gammaH (M * l) Hs) f /\
    modular_form w (gammaH (M * l) Hs) gg`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M {n | &n IN (H:int->bool)}` THEN
    ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):int^2^2) IN
      gammaH M {n | &n IN (H:int->bool)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form w (gammaH M {n | &n IN (H:int->bool)})
     (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):int^2^2) f) /\
    modular_form w (gammaH M {n | &n IN H})
     (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):int^2^2) gg)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FORM_GAMMAH_SLASH_FRICKE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_embed complex_ring
     (\m:1->num.
        qcoefficient (&1)
         (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&(M * l)) (&0):int^2^2)
          f)
             (m one)) =
    laurent_qexpand complex_ring l
     (laurent_embed complex_ring
       (\m:1->num.
          qcoefficient (&1)
              (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):int^2^2) f)
           (m one))) /\
    laurent_embed complex_ring
     (\m:1->num.
        qcoefficient (&1)
         (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&(M * l)) (&0):int^2^2)
          gg)
             (m one)) =
    laurent_qexpand complex_ring l
     (laurent_embed complex_ring
       (\m:1->num.
          qcoefficient (&1)
              (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):int^2^2)
               gg)
           (m one)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LAURENT_EMBED_SLASH_FRICKE_MUL_LEVEL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `gammaH M {n | &n IN (H:int->bool)}`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!n. qcoefficient (&1)
      (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):int^2^2) gg) n =
          Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
    EXISTS_TAC `gammaH M {n | &n IN (H:int->bool)}` THEN
    ASM_SIMP_TAC[FRICKE_MAT_DET_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:num`]
    RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  MP_TAC(ISPECL [`k:B ring`; `l:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(wt:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) x IN
    ring_carrier (laurent_field k) /\
    laurent_qexpand k l
     ((wf:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)) x) IN
    ring_carrier (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `(wt:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->B)#((1->num)->B)->bool)) x IN
        ring_carrier (qexp_function_field_c k (gammaH (M * l) Hs))`
      MP_TAC THENL
       [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,complex_ring) iota
     ((wt:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)) x) IN
    ring_carrier (laurent_field complex_ring) /\
    laurent_coeffmap (k,complex_ring) iota
     (laurent_qexpand k l
       ((wf:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->B)#((1->num)->B)->bool)) x)) IN
    ring_carrier (laurent_field complex_ring) /\
    laurent_coeffmap (k,complex_ring) iota
     ((wf:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)) x) IN
    ring_carrier (laurent_field complex_ring) /\
    laurent_qexpand complex_ring l
     (laurent_embed complex_ring
       (\m:1->num.
          qcoefficient (&1)
              (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):int^2^2)
               gg)
           (m one))) IN
    ring_carrier (laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `laurent_field (k:B ring)`;
      EXISTS_TAC `laurent_field (k:B ring)`;
      EXISTS_TAC `laurent_field (k:B ring)`;
      EXISTS_TAC `laurent_field complex_ring`] THEN
    ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_qexpand complex_ring l
       (laurent_embed complex_ring
         (\m:1->num.
            qcoefficient (&1)
                (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):int^2^2)
                 gg)
             (m one))) =
      ring_0 (laurent_field complex_ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_EQ_0; FIELD_COMPLEX_RING;
                 LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_EQ_0];
    ALL_TAC] THEN
  USE_THEN "tspec" (MP_TAC o SPECL
   [`x:((1->num)->B)#((1->num)->B)->bool`; `w:num`; `f:complex->complex`;
    `gg:complex->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "spec" (MP_TAC o SPECL
   [`x:((1->num)->B)#((1->num)->B)->bool`; `w:num`; `f:complex->complex`;
    `gg:complex->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[slash_qexp_c] THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_qexpand complex_ring l`) THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`; `laurent_field complex_ring`;
    `laurent_qexpand complex_ring l`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; LAURENT_EMBED_QCOEFF_IN]) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `complex_ring`; `iota:B->complex`; `l:num`;
    `(wf:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) x`]
   LAURENT_COEFFMAP_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,complex_ring) iota
     ((wt:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)) x) =
    laurent_coeffmap (k,complex_ring) iota
     (laurent_qexpand k l
       ((wf:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->B)#((1->num)->B)->bool)) x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_field complex_ring`;
      `laurent_qexpand complex_ring l
        (laurent_embed complex_ring
          (\m:1->num.
             qcoefficient (&1)
                 (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):int^2^2)
                  gg)
              (m one)))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The Hecke law on the Jacobian.                                            *)
(* ========================================================================= *)

let XH_FUNCTION_FIELD_BAR_SUBSET_TOP = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
     field k /\ ring_homomorphism(rational_field,k) h
     ==> ring_carrier (laurent_base_change (rational_field,k) h
                        (xh_function_field M H)) SUBSET
         ring_carrier
          (laurent_base_change (rational_field,k) h
            (xh_top_function_field_c rational_field M H (M * l)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c;
              xh_top_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* For an automorphism wf of the field of X_H(M) over k that is an           *)
(* involution with the slash property of the Fricke automorphism, and a      *)
(* nonzero l with the inputs of the Hecke correspondence at l: on the        *)
(* Jacobian the transpose of the correspondence after Wf is Wf after the     *)
(* correspondence.                                                           *)
(* ------------------------------------------------------------------------- *)

let FRICKE_PIC0_HECKE = prove
 (`!(k:B ring) (h:real->B) (iota:B->complex) M (H:int->bool) wf l x.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ring_homomorphism (k,complex_ring) iota /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     wf IN group_carrier
            (galois_group
              (k,laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
              (laurent_const k)) /\
     (!y. y IN ring_carrier (laurent_base_change (rational_field,k) h
                              (xh_function_field M H))
          ==> wf (wf y) = y) /\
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
     hecke_inputs_h_along k h M H l /\
     finite_extension
      (laurent_base_change (rational_field,k) h
        (xh_function_field M H),
       laurent_base_change (rational_field,k) h
        (xh_top_function_field_c rational_field M H (M * l)))
      (hecke_alpha_h_bar k M H l) /\
     x IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))
     ==> hecke_pic0_h_bar_transpose k h M H l
          (IMAGE (frag_extend (frag_of o IMAGE wf)) x) =
         IMAGE (frag_extend (frag_of o IMAGE wf))
          (hecke_pic0_h_bar k h M H l x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2 (LABEL_TAC "spec")
   (CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))))) THEN
  REWRITE_TAC[hecke_inputs_h_along] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `qbar_setting (k:B ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC QBAR_SETTING_ALGEBRAIC_CLOSURE_RATIONAL THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    XH_FUNCTION_FIELD_BAR_SUBSET_TOP) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(LABEL_TAC "sub") THEN
  MP_TAC(ISPECL
   [`laurent_const (k:B ring)`;
    `wf:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `k:B ring`;
    `laurent_base_change (rational_field,k:B ring) (h:real->B)
      (xh_function_field M (H:int->bool))`]
   IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    XH_TOP_FUNCTION_FIELD_GAMMAH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Hs:num->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "grp") (ASSUME_TAC o SYM)))) THEN
  MP_TAC(ISPECL [`k:B ring`; `iota:B->complex`; `M * l:num`; `Hs:num->bool`]
    FRICKE_AUT_EXISTS) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `wt:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "tinv") (LABEL_TAC "tspec")))) THEN
  MP_TAC(ISPECL
   [`laurent_const (k:B ring)`;
    `wt:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `k:B ring`;
    `laurent_base_change (rational_field,k:B ring) (h:real->B)
      (xh_top_function_field_c rational_field M (H:int->bool) (M * l))`]
   IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier
              (laurent_base_change (rational_field,k:B ring) (h:real->B)
                (xh_function_field M (H:int->bool)))
        ==> (wt:(((1->num)->B)#((1->num)->B)->bool)->
                (((1->num)->B)#((1->num)->B)->bool)) y =
            laurent_qexpand k l
             ((wf:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->B)#((1->num)->B)->bool)) y)`
  (LABEL_TAC "lega") THENL
   [X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `iota:B->complex`; `M:num`; `H:int->bool`;
      `Hs:num->bool`; `l:num`;
      `wf:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)`;
      `wt:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)`;
      `y:((1->num)->B)#((1->num)->B)->bool`]
     FRICKE_TOP_LEG_ALPHA) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier
              (laurent_base_change (rational_field,k:B ring) (h:real->B)
                (xh_function_field M (H:int->bool)))
        ==> (wt:(((1->num)->B)#((1->num)->B)->bool)->
                (((1->num)->B)#((1->num)->B)->bool))
             (laurent_qexpand k l y) =
            (wf:(((1->num)->B)#((1->num)->B)->bool)->
                (((1->num)->B)#((1->num)->B)->bool)) y`
  (LABEL_TAC "legb") THENL
   [X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(wf:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)) y IN
      ring_carrier (laurent_base_change (rational_field,k) h
                     (xh_function_field M H))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_qexpand k l (y:((1->num)->B)#((1->num)->B)->bool) =
      (wt:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool))
       ((wf:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->B)#((1->num)->B)->bool)) y)`
    SUBST1_TAC THENL
     [USE_THEN "lega" (MP_TAC o SPEC
       `(wf:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->B)#((1->num)->B)->bool)) y`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "inv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "tinv" MATCH_MP_TAC THEN USE_THEN "sub" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier
               (laurent_base_change (rational_field,k:B ring) (h:real->B)
                 (xh_function_field M (H:int->bool)))
         ==> (wt:(((1->num)->B)#((1->num)->B)->bool)->
                 (((1->num)->B)#((1->num)->B)->bool))
              (hecke_beta_h_bar k M H l y) =
             hecke_alpha_h_bar k M H l
              ((wf:(((1->num)->B)#((1->num)->B)->bool)->
                   (((1->num)->B)#((1->num)->B)->bool)) y)) /\
    (!y. y IN ring_carrier (laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
         ==> wt (hecke_alpha_h_bar k M H l y) =
             hecke_beta_h_bar k M H l (wf y)) /\
    (!c. c IN ring_carrier k
         ==> hecke_alpha_h_bar k M H l (laurent_const k c) =
             hecke_beta_h_bar k M H l (laurent_const k c))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[hecke_alpha_h_bar; hecke_beta_h_bar; hecke_beta_h_bar_of;
                    hecke_beta_h_bar_ring_hom_of] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension
     (laurent_base_change (rational_field,k:B ring) (h:real->B)
       (xh_function_field M (H:int->bool)),
      laurent_base_change (rational_field,k) h
       (xh_top_function_field_c rational_field M H (M * l)))
     (hecke_beta_h_bar k M H l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `laurent_base_change (rational_field,k:B ring) (h:real->B)
      (xh_function_field M (H:int->bool))`;
    `laurent_base_change (rational_field,k:B ring) (h:real->B)
      (xh_top_function_field_c rational_field M (H:int->bool) (M * l))`;
    `laurent_const (k:B ring)`;
    `hecke_beta_h_bar (k:B ring) M H l`;
    `hecke_alpha_h_bar (k:B ring) M H l`;
    `hecke_alpha_h_bar (k:B ring) M H l`;
    `hecke_beta_h_bar (k:B ring) M H l`;
    `wf:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `I:B->B`;
    `wt:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   CURVE_PIC0_CORRESPONDENCE_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM]; ALL_TAC] THEN
  REWRITE_TAC[hecke_pic0_h_bar_transpose; hecke_pic0_h_bar;
              hecke_div_h_bar_transpose; hecke_div_h_bar] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ========================================================================= *)
(* The four laws of the Fricke automorphism on the Jacobian of X_H(M).       *)
(* ========================================================================= *)

let EXISTS_FRICKE_ALGEQUIV_XH_FUNCTION_FIELD_BAR = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H}
     ==> ?wf.
          wf IN group_carrier
                 (galois_group
                   (k,laurent_base_change (rational_field,k) h
                        (xh_function_field M H))
                   (laurent_const k)) /\
          (!l x.
             prime l /\ hecke_inputs_h_along k h M H l /\
             finite_extension
              (laurent_base_change (rational_field,k) h
                 (xh_function_field M H),
               laurent_base_change (rational_field,k) h
                 (xh_top_function_field_c rational_field M H (M * l)))
              (hecke_alpha_h_bar k M H l) /\
             x IN group_carrier
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k))
             ==> hecke_pic0_h_bar_transpose k h M H l
                  (IMAGE (frag_extend (frag_of o IMAGE wf)) x) =
                 IMAGE (frag_extend (frag_of o IMAGE wf))
                  (hecke_pic0_h_bar k h M H l x)) /\
          (!d x.
             coprime(d,M) /\
             x IN group_carrier
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k))
             ==> diamond_h_bar k h M H d
                  (IMAGE (frag_extend (frag_of o IMAGE wf))
                    (diamond_h_bar k h M H d x)) =
                 IMAGE (frag_extend (frag_of o IMAGE wf)) x) /\
          (!x. x IN group_carrier
                     (curve_pic0
                       (k,laurent_base_change (rational_field,k) h
                            (xh_function_field M H))
                       (laurent_const k))
               ==> IMAGE (frag_extend (frag_of o IMAGE wf))
                    (IMAGE (frag_extend (frag_of o IMAGE wf)) x) = x) /\
          (!l v m sg x.
             prime l /\ ~(l divides M) /\
             valuation_lies_over k (v,m) l /\
             sg IN group_carrier(galois_group (rational_field,k) h) /\
             is_frobenius_at (rational_field,k) h (v,m) l sg /\
             x IN group_carrier
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k))
             ==> IMAGE (frag_extend (frag_of o IMAGE wf))
                  (IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x) =
                 IMAGE (frag_extend
                   (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                  (diamond_h_bar k h M H l
                    (IMAGE (frag_extend (frag_of o IMAGE wf)) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
    ALGEBRAIC_CLOSURE_RATIONAL_COMPLEX_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `iota:B->complex`
   (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `iota:B->complex`; `M:num`;
                 `H:int->bool`] FRICKE_AUT_XH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `wf:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     (CONJUNCTS_THEN2 (LABEL_TAC "spec") (LABEL_TAC "gal"))))) THEN
  EXISTS_TAC
   `wf:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_PIC0_HECKE THEN
    EXISTS_TAC `iota:B->complex` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_PIC0_DIAMOND THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC FRICKE_DIAMOND_FIELD THEN
    EXISTS_TAC `iota:B->complex` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_PIC0_INVOLUTION THEN
    MAP_EVERY EXISTS_TAC
     [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_PIC0_FROBENIUS THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_pair_fricke_card_saved_interface;;
type_invention_error := mg_pair_fricke_card_saved_tie;;
