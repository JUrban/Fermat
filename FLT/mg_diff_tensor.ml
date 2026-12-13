(* ========================================================================= *)
(* The regular differentials of X_1(M) over an algebraically closed field k  *)
(* that is algebraic over the rationals, and the cusp forms of weight 2 on   *)
(* Gamma_1(M), through q-expansions and a complex embedding io of k:         *)
(* every regular differential has the q-expansion of a cusp form; the        *)
(* q-expansions of the regular differentials span the q-expansions of the    *)
(* cusp forms over C; differentials that are independent over k have         *)
(* q-expansions that are independent over C                                  *)
(* (REGULAR_DIFFERENTIALS_X1_FUNCTION_FIELD_BAR_CUSP_FORM).                  *)
(*                                                                           *)
(* A regular differential x dJ gives two integrality statements for x; its   *)
(* complex image is a ratio of forms g / h, and g E4^2 E6 / (h Delta) is a   *)
(* cusp form of weight 2 by the comparison of orders and the bounds at the   *)
(* cusps. The span: the cusp forms have a basis with rational                *)
(* q-coefficients (GAMMA1_CUSP_BASIS_QCOEFF_RATIONAL_EVEN), each form of     *)
(* which is the q-expansion of a differential, which is regular.             *)
(* Independence: LAURENT_COEFFMAP_FAMILY_INDEPENDENT_LT.                     *)
(* ========================================================================= *)

let mg_diff_tensor_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_diff_regint.ml";;
needs "FLT/level_n_conjugate.ml";;
type_invention_error := true;;

let mg_diff_tensor_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgd_la",`:((1->num)->A)#((1->num)->A)->bool`);;
new_type_abbrev("mgd_lb",`:((1->num)->B)#((1->num)->B)->bool`);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism of abelian groups carries finite sums to finite sums (the  *)
(* lemma GROUP_HOMOMORPHISM_GROUP_SUM_FINITE of FLT/matrixadjoinint.ml).     *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_GROUP_SUM_FINITE_ABELIAN = prove
 (`!(G:A group) (H:B group) (g:A->B) (k:K->bool) (u:K->A).
     abelian_group G /\ abelian_group H /\ group_homomorphism (G,H) g /\
     FINITE k /\ (!i. i IN k ==> u i IN group_carrier G)
     ==> g (group_sum G k u) = group_sum H k (\i. g (u i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPEAT DISCH_TAC THEN
  UNDISCH_TAC `!i. i IN k ==> (u:K->A) i IN group_carrier G` THEN
  UNDISCH_TAC `FINITE (k:K->bool)` THEN
  SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS] THEN
    ASM_SMT_TAC[group_homomorphism];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `t:K->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:A->B) (u (i:K)) IN group_carrier H` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `i:K`; `t:K->bool`; `u:K->A`]
    ABELIAN_GROUP_SUM_CLAUSES) THEN
  MP_TAC(ISPECL [`H:B group`; `i:K`; `t:K->bool`; `\j:K. (g:A->B) (u j)`]
    ABELIAN_GROUP_SUM_CLAUSES) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[group_homomorphism; GROUP_SUM]);;


(* ------------------------------------------------------------------------- *)
(* The q-expansion of a combination of differentials with constant           *)
(* coefficients.                                                             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DIFF_QEXP_GROUP_SUM_SMUL = prove
 (`!(k:A ring) l n a om.
        field_extension (k,l) (laurent_const k) /\
        ring_homomorphism (l,laurent_field k) I /\
        transcendental_over (k,l) (laurent_const k) (modular_jq k) /\
        separable_extension
         (subfield_generated l
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          l) I /\
        (!i. i < n
             ==> a i IN ring_carrier k /\
                 om i IN
                 group_carrier(FST(kahler_module (k,l) (laurent_const k))))
        ==> modular_diff_qexp k l
              (group_sum (FST(kahler_module (k,l) (laurent_const k)))
                 {i | i < n}
                 (\i. SND(kahler_module (k,l) (laurent_const k))
                        (laurent_const k (a i)) (om i))) =
            ring_sum (laurent_field k) {i | i < n}
              (\i. ring_mul (laurent_field k) (laurent_const k (a i))
                     (modular_diff_qexp k l (om i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`]
    QEXPANSION_DIFF_ALONG_VAL_EQ_DIFF_QEXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "qd") THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> laurent_const k ((a:num->A) i) IN ring_carrier (l:mgd_la ring) /\
            SND(kahler_module (k,l) (laurent_const k))
               (laurent_const k (a i)) (om i) IN
            group_carrier(FST(kahler_module (k,l) (laurent_const k)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      DISCH_TAC THEN MATCH_MP_TAC KAHLER_MODULE_SMUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "qd" (fun th -> SIMP_TAC[GSYM th; GROUP_SUM]) THEN
  MP_TAC(ISPECL
   [`FST(kahler_module (k:A ring,l:mgd_la ring) (laurent_const k))`;
    `ring_additive_group(laurent_field (k:A ring))`;
    `qexpansion_diff_along (k:A ring,l:mgd_la ring) (laurent_const k) k I`;
    `{i:num | i < n}`;
    `\i:num. SND(kahler_module (k:A ring,l:mgd_la ring) (laurent_const k))
               (laurent_const k (a i)) (om i)`]
   GROUP_HOMOMORPHISM_GROUP_SUM_FINITE_ABELIAN) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM;
                ABELIAN_RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`l:mgd_la ring`;
        `FST(kahler_module (k:A ring,l:mgd_la ring) (laurent_const k))`;
        `SND(kahler_module (k:A ring,l:mgd_la ring) (laurent_const k))`]
       MODULE_IMP_ABELIAN_GROUP) THEN
      REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE];
      MP_TAC(ISPECL
       [`k:A ring`; `l:mgd_la ring`; `k:A ring`; `laurent_const (k:A ring)`;
        `I:A->A`; `I:mgd_la->mgd_la`]
       IS_QEXPANSION_DIFF_ALONG_QEXPANSION_DIFF_ALONG) THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_REFL; I_THM] THEN
      SIMP_TAC[is_qexpansion_diff_along]];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "qd" (fun th -> ASM_SIMP_TAC[th; MODULAR_DIFF_QEXP_SMUL]));;

(* ------------------------------------------------------------------------- *)
(* Differentials of X_1(M) that are independent over k have q-expansions     *)
(* whose complex images are independent over C.                              *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_QEXP_INDEPENDENT = prove
 (`!(k:B ring) (h:real->B) M (io:B->complex) n om c.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     ring_homomorphism (k,complex_ring) io /\
     (!i. i < n
          ==> om i IN curve_regular_differentials
                       (k,x1_function_field_bar k h M) (laurent_const k)) /\
     (!a. (!i. i < n ==> a i IN ring_carrier k) /\
          group_sum
           (FST(kahler_module (k,x1_function_field_bar k h M)
                              (laurent_const k)))
           {i | i < n}
           (\i. SND(kahler_module (k,x1_function_field_bar k h M)
                                  (laurent_const k))
                  (laurent_const k (a i)) (om i)) =
          group_id
           (FST(kahler_module (k,x1_function_field_bar k h M)
                              (laurent_const k)))
          ==> !i. i < n ==> a i = ring_0 k) /\
     ring_sum (laurent_field complex_ring) {i | i < n}
       (\i. ring_mul (laurent_field complex_ring)
              (laurent_const complex_ring (c i))
              (laurent_coeffmap (k,complex_ring) io
                 (modular_diff_qexp k
                    (x1_function_field_bar k h M) (om i)))) =
     ring_0 (laurent_field complex_ring)
     ==> !i. i < n ==> c i = Cx(&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_regular_differentials; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_DIFF_QEXP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC `fl = x1_function_field_bar (k:B ring) h M` THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (om:num->(mgd_lb->mgd_lb)->bool) i IN
            group_carrier(FST(kahler_module (k,fl) (laurent_const k)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `complex_ring`; `io:B->complex`;
    `\i:num. modular_diff_qexp k (fl:mgd_lb ring) (om i)`; `n:num`]
   LAURENT_COEFFMAP_FAMILY_INDEPENDENT_LT) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_DIFF_QEXP_IN_CARRIER THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `a:num->B` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULAR_DIFF_QEXP_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`k:B ring`; `fl:mgd_lb ring`] THEN
      ASM_REWRITE_TAC[GROUP_SUM; GROUP_ID] THEN
      MP_TAC(ISPECL
       [`k:B ring`; `fl:mgd_lb ring`; `n:num`; `a:num->B`;
        `om:num->(mgd_lb->mgd_lb)->bool`]
       MODULAR_DIFF_QEXP_GROUP_SUM_SMUL) THEN
      ASM_SIMP_TAC[MODULAR_DIFF_QEXP_ZERO]];
    DISCH_THEN(MP_TAC o SPEC `c:num->complex`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansions of the regular differentials of X_1(M) span the          *)
(* q-expansions of the cusp forms of weight 2 on Gamma_1(M) over C.          *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_GAMMA1_QEXP_SPAN_REGULAR_DIFFERENTIALS = prove
 (`!(k:B ring) (h:real->B) M (io:B->complex) (f:complex->complex).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     ring_homomorphism (k,complex_ring) io /\
     cusp_form 2 (congruence_subgroup_1 M) f
     ==> ?n om c.
           (!i. i < n
                ==> om i IN curve_regular_differentials
                             (k,x1_function_field_bar k h M)
                             (laurent_const k)) /\
           laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))
               =
           ring_sum (laurent_field complex_ring) {i | i < n}
             (\i. ring_mul (laurent_field complex_ring)
                    (laurent_const complex_ring (c i))
                    (laurent_coeffmap (k,complex_ring) io
                       (modular_diff_qexp k
                          (x1_function_field_bar k h M) (om i))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `2`] GAMMA1_CUSP_BASIS_QCOEFF_RATIONAL_EVEN) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[fbasis; findep; SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:(complex->complex)->bool`
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "cf")
       (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) (LABEL_TAC "sp")))
     (LABEL_TAC "rat"))) THEN
  USE_THEN "sp" (MP_TAC o SPEC `f:complex->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c0:(complex->complex)->complex`) THEN
  SUBGOAL_THEN
   `!b. b IN bs
        ==> ?om. om IN curve_regular_differentials
                        (k,x1_function_field_bar k h M)
                        (laurent_const (k:B ring)) /\
                 laurent_coeffmap (k,complex_ring) io
                   (modular_diff_qexp k (x1_function_field_bar k h M) om) =
                 laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) b (m one))`
  MP_TAC THENL
   [X_GEN_TAC `b:complex->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `M:num`; `io:B->complex`;
      `b:complex->complex`]
     EXISTS_COEFFMAP_DIFF_QEXP_X1_FUNCTION_FIELD_BAR_EQ_QEXP) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `om:(mgd_lb->mgd_lb)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEM_REGULAR_DIFFERENTIALS_X1_BAR_OF_COEFFMAP_DIFF_QEXP THEN
    MAP_EVERY EXISTS_TAC [`io:B->complex`; `b:complex->complex`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `omb:(complex->complex)->(mgd_lb->mgd_lb)->bool` THEN
  DISCH_THEN(LABEL_TAC "ob") THEN
  MP_TAC(ISPECL [`bs:(complex->complex)->bool`;
                 `CARD(bs:(complex->complex)->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
  ABBREV_TAC `n = CARD(bs:(complex->complex)->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->complex->complex` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `\i:num. (omb:(complex->complex)->(mgd_lb->mgd_lb)->bool) (e i)`;
    `\i:num. (c0:(complex->complex)->complex) (e i)`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `bs:(complex->complex)->bool`;
    `c0:(complex->complex)->complex`] QEXP_LAURENT_SERIES_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[QEXP1_GAMMA1; CUSP_FORM_IMP_MODULAR_FORM];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `bs = IMAGE (e:num->complex->complex) {m | m < n}`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN ASM_SMT_TAC[]);;

remove_type_abbrev "mgd_la";;
remove_type_abbrev "mgd_lb";;
the_interface := mg_diff_tensor_saved_interface;;
type_invention_error := mg_diff_tensor_saved_tie;;
