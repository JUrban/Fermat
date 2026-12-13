(* ========================================================================= *)
(* The orders of the square of a form of weight one on X_1(M) over the       *)
(* complex numbers, at every place of the function field.                    *)
(*                                                                           *)
(* Let w be a nonzero modular form of weight 1 on Gamma_1(M) and v the       *)
(* element of the function field of Gamma_1(M) over C with v theta(j) =      *)
(* E(w)^2, where E is the q-expansion and theta = q d/dq. As theta(j) Delta  *)
(* = -E4^2 E6, v is the quotient of w^2 Delta by -E4^2 E6: in the field of   *)
(* level M it is a fraction of two modular functions p, q with               *)
(* p (-E4^2 E6) = q w^2 Delta on the upper half plane (W1_VF_FRACTION), and  *)
(* the image of an element gm of SL2(Z) moves it to the fraction of the      *)
(* translates, where w is replaced by its slash W under the adjugate of gm   *)
(* (W1_VF_TRANSLATE).                                                        *)
(*                                                                           *)
(* A place P of the function field over a point c of the j-line is the       *)
(* place of a point t0 read through such a translate: E ord_P(j - c) = n     *)
(* and E ord_P(v) = 2 ord_t0(W) + 1 - n, where n = 2 ord E4 + ord E6 + 1 is  *)
(* the order of j - j(t0) at t0 (W1_ORDER_AT_POINT).                         *)
(*                                                                           *)
(* A place P at a pole of j is the place of the q-expansions at width M of   *)
(* a translate: with ord_P(j) = -h and e h = M, e ord_P(v) = 2 n + M, n the  *)
(* order of the q-expansion of W at width M, and the image of T^h fixes the  *)
(* translates (W1_ORDER_AT_POLE).                                            *)
(* ========================================================================= *)

let mg_ig_w1orders_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_w1place.ml";;
type_invention_error := false;;
needs "FLT/mg_diff_orders.ml";;

let mg_ig_w1orders_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The slash of a form of weight one under an element of SL2(Z).             *)
(* ------------------------------------------------------------------------- *)

let W1_SLASH_FACTS = prove
 (`!M G wf a.
     ~(M = 0) /\ principal_congruence_subgroup M SUBSET G /\
         modular_form 1 G wf /\
     ~(!z. z IN upper_halfplane ==> wf z = Cx(&0)) /\
         a IN group_carrier modular_group
     ==> modular_slash (&1) a wf holomorphic_on upper_halfplane /\
         (!z. z IN upper_halfplane
          ==> modular_slash (&1) a wf (z + Cx(&M)) = modular_slash (&1) a wf z)
              /\
         bounded_at_infinity (modular_slash (&1) a wf) /\
         (?z1. z1 IN upper_halfplane /\ ~(modular_slash (&1) a wf z1 = Cx(&0)))
             /\
         (!z. z IN upper_halfplane
          ==> wf (fractional_linear a z) =
              automorphy_factor a z * modular_slash (&1) a wf z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORM] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "sub"; "hol"; "inv"; "bd"; "nz"; "a"] (CONJUNCTS th))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "a" MP_TAC THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC SLASH_PERIODIC_GAMMAN THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`b:mat2`; `u:complex`] THEN STRIP_TAC THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "nz" MP_TAC THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `fractional_linear (mat2_adj a) z0` THEN
    SUBGOAL_THEN `mat2_adj a IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear (mat2_adj a) z0 IN
        upper_halfplane` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[SLASH_APPLY; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0;
                    COMPLEX_POW_EQ_0; ARITH] THEN
    ASM_SIMP_TAC[MOEBIUS_ADJ_INVERSE; AUTOMORPHY_FACTOR_NONZERO_MODULAR];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[SLASH_APPLY; COMPLEX_POW_1] THEN
    MP_TAC(SPECL [`a:mat2`; `z:complex`] AUTOMORPHY_FACTOR_NONZERO_MODULAR)
    THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The element v with v theta(j) = E(w)^2 as a fraction in the field of      *)
(* level M: p (-E4^2 E6) = q w^2 Delta on the upper half plane.              *)
(* ------------------------------------------------------------------------- *)

let W1_VF_FRACTION = prove
 (`!M G (kn:B ring) (f:(complex->complex)->B) Ph wf vf.
     ~(M = 0) /\ sl2_t IN G /\
     field_of_fractions (level_n_ring M,kn) f /\
     ring_homomorphism (qexp_function_field_c complex_ring G,kn) Ph /\
     (!u. u IN ring_carrier(qexp_function_field_c complex_ring G)
          ==> level_n_qemb M kn f (Ph u) =
              laurent_qexpand complex_ring M u) /\
     modular_form 1 G wf /\
     vf IN ring_carrier(qexp_function_field_c complex_ring G) /\
     ring_mul (laurent_field complex_ring) vf
       (laurent_theta complex_ring (modular_jq complex_ring)) =
     ring_pow (laurent_field complex_ring)
       (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one))) 2
     ==> ?p q. p IN ring_carrier(level_n_ring M) /\
               q IN ring_carrier(level_n_ring M) /\
               ~(q = ring_0(level_n_ring M)) /\
               ring_mul kn (f q) (Ph vf) = f p /\
               !z. z IN upper_halfplane
                   ==> p z * (--Cx(&1) *
                              (eisenstein_e 4 z pow 2 * eisenstein_e 6 z)) =
                       q z * (wf z pow 2 * modular_discriminant z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "tG"; "fof"; "hom"; "qe"; "mf"; "vin"; "rel"]
        (CONJUNCTS th))) THEN
  STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  MP_TAC(CONJUNCT2 QEXP_NEG_EISNORM_4_SQ_6_THETA) THEN
  MP_TAC(SPECL [`1`; `G:mat2->bool`; `wf:complex->complex`]
    MODULAR_FORM_SERIES_QSUMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[modular_form_series] THEN
  MP_TAC(SPECL [`12`; `modular_discriminant`] LEVEL_ONE_FORM_QSUMS) THEN
  REWRITE_TAC[MODULAR_FORM_DELTA] THEN
  MP_TAC(SPECL
   [`14`; `\u:complex. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)`]
   LEVEL_ONE_FORM_QSUMS) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL
     [`14`; `group_carrier modular_group`; `--Cx(&1)`;
      `\u:complex. eisenstein_e 4 u pow 2 * eisenstein_e 6 u`]
      MODULAR_FORM_CMUL) THEN
    REWRITE_TAC[EISNORM_4_SQ_6_MODULAR_FORM] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `sF = laurent_embed complex_ring
          (\k:1->num. qcoefficient (&1)
             (\u. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u))
                 (k one))` THEN
  ABBREV_TAC
   `sD = laurent_embed complex_ring
          (\k:1->num. qcoefficient (&1) modular_discriminant (k one))` THEN
  ABBREV_TAC
   `sw = laurent_embed complex_ring
          (\i:1->num. qcoefficient (&1) wf (i one))` THEN
  ABBREV_TAC
   `tJ = laurent_theta complex_ring (modular_jq complex_ring)` THEN
  DISCH_THEN(LABEL_TAC "qF") THEN DISCH_THEN(LABEL_TAC "qD") THEN
  DISCH_THEN(LABEL_TAC "qw") THEN DISCH_THEN(LABEL_TAC "th") THEN
  SUBGOAL_THEN
   `sw IN ring_carrier(laurent_field complex_ring) /\
    sD IN ring_carrier(laurent_field complex_ring) /\
    sF IN ring_carrier(laurent_field complex_ring) /\
    tJ IN ring_carrier(laurent_field complex_ring) /\
    vf IN ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "qw" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[laurent_qsums]);
      USE_THEN "qD" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[laurent_qsums]);
      USE_THEN "qF" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[laurent_qsums]);
      EXPAND_TAC "tJ" THEN
      SIMP_TAC[LAURENT_THETA; MODULAR_JQ; FIELD_COMPLEX_RING];
      MATCH_MP_TAC QEXP_FIELD_COMPLEX_IN_LAURENT THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring) vf sF =
    ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring) sw 2) sD`
  (LABEL_TAC "f5") THENL
   [USE_THEN "th" SUBST1_TAC THEN USE_THEN "rel" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "th" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`complex_ring`; `M:num`]
    RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN(LABEL_TAC "qx") THEN
  MP_TAC(ISPECL
   [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
    `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) vf`;
    `laurent_qexpand complex_ring M
      (ring_mul (laurent_field complex_ring)
        (ring_pow (laurent_field complex_ring) sw 2) sD)`;
    `laurent_qexpand complex_ring M sF`;
    `\z:complex. (wf:complex->complex) z pow 2 * modular_discriminant z`;
    `\u:complex. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)`]
   LEVEL_N_FRACTION_OF_QSUMS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "m0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "fof" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `qexp_function_field_c complex_ring G` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LAURENT_QSUMS_QEXPAND THEN
    USE_THEN "m0" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC LAURENT_QSUMS_MUL THEN
    ASM_REWRITE_TAC[REAL_LT_01; ETA_AX] THEN
    MATCH_MP_TAC LAURENT_QSUMS_POW THEN
    ASM_REWRITE_TAC[REAL_LT_01; ETA_AX];
    MATCH_MP_TAC LAURENT_QSUMS_QEXPAND THEN ASM_REWRITE_TAC[];
    USE_THEN "vin" (fun vin -> USE_THEN "qe" (fun th ->
      REWRITE_TAC[MATCH_MP th vin])) THEN
    USE_THEN "f5" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    USE_THEN "qx" (fun th ->
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    ASM_REWRITE_TAC[]]);;

(* Its image under an element gm of SL2(Z): the fraction of the translates,  *)
(* with the slash of w under the adjugate of gm in the place of w.           *)

let W1_VF_TRANSLATE = prove
 (`!M G (kn:B ring) (f:(complex->complex)->B) sg Ph wf vf gm.
     ~(M = 0) /\ sl2_t IN G /\
     field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg /\
     ring_homomorphism (qexp_function_field_c complex_ring G,kn) Ph /\
     (!u. u IN ring_carrier(qexp_function_field_c complex_ring G)
          ==> level_n_qemb M kn f (Ph u) =
              laurent_qexpand complex_ring M u) /\
     modular_form 1 G wf /\
     vf IN ring_carrier(qexp_function_field_c complex_ring G) /\
     ring_mul (laurent_field complex_ring) vf
       (laurent_theta complex_ring (modular_jq complex_ring)) =
     ring_pow (laurent_field complex_ring)
       (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one))) 2
           /\
     gm IN group_carrier modular_group
     ==> ?tp tq.
           tp IN ring_carrier(level_n_ring M) /\
           tq IN ring_carrier(level_n_ring M) /\
           ~(tq = ring_0(level_n_ring M)) /\
           ring_mul kn (f tq) (sg gm (Ph vf)) = f tp /\
           !z. z IN upper_halfplane
               ==> tp z *
                   (--Cx(&1) * (eisenstein_e 4 z pow 2 * eisenstein_e 6 z)) =
                   tq z *
                       (modular_slash (&1) (mat2_adj gm) wf z pow 2 *
                        modular_discriminant z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "tG"; "fof"; "act"; "hom"; "qe"; "mf"; "vin"; "rel"; "gm"]
        (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `kn:B ring`; `f:(complex->complex)->B`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `wf:complex->complex`;
    `vf:((1->num)->complex)#((1->num)->complex)->bool`] W1_VF_FRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:complex->complex`
   (X_CHOOSE_THEN `q:complex->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "pr") (CONJUNCTS_THEN2 (LABEL_TAC "qr")
       (CONJUNCTS_THEN2 (LABEL_TAC "q0") (CONJUNCTS_THEN2 (LABEL_TAC "fr")
         (LABEL_TAC "pt"))))))) THEN
  SUBGOAL_THEN
   `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) vf IN
    ring_carrier kn`
  (LABEL_TAC "yk") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `qexp_function_field_c complex_ring G` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
    `gm:mat2`;
    `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) vf`;
    `p:complex->complex`; `q:complex->complex`;
    `\z:complex. (wf:complex->complex) z pow 2 * modular_discriminant z`;
    `\u:complex. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)`]
   LEVEL_N_FRACTION_TRANSLATE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `mat2_adj gm IN
      group_carrier modular_group` (LABEL_TAC "a") THENL
   [ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
  ABBREV_TAC `a = mat2_adj gm` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t1") (CONJUNCTS_THEN2
   (LABEL_TAC "t2") (CONJUNCTS_THEN2 (LABEL_TAC "t3") (CONJUNCTS_THEN2
     (LABEL_TAC "t4") (LABEL_TAC "pt2"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`level_n_translate a (p:complex->complex)`;
    `level_n_translate a (q:complex->complex)`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "t1" ACCEPT_TAC; USE_THEN "t2" ACCEPT_TAC;
    USE_THEN "t3" ACCEPT_TAC; USE_THEN "t4" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "pt2" (MP_TAC o SPEC `z:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor a z = Cx(&0))` ASSUME_TAC THENL
   [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO_MODULAR THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `eisenstein_e 4 (fractional_linear a z) =
       automorphy_factor a z pow 4 * eisenstein_e 4 z /\
    eisenstein_e 6 (fractional_linear a z) =
        automorphy_factor a z pow 6 * eisenstein_e 6 z /\
    modular_discriminant (fractional_linear a z) =
        automorphy_factor a z pow 12 * modular_discriminant z /\
    (wf:complex->complex) (fractional_linear a z) =
        automorphy_factor a z * modular_slash (&1) a wf z`
  (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_TRANSFORM THEN
      EXISTS_TAC `group_carrier modular_group` THEN
      ASM_SIMP_TAC[EISNORM_MODULAR_FORM; ARITH; ETA_AX];
      MATCH_MP_TAC MODULAR_FORM_TRANSFORM THEN
      EXISTS_TAC `group_carrier modular_group` THEN
      ASM_SIMP_TAC[EISNORM_MODULAR_FORM; ARITH; ETA_AX];
      MATCH_MP_TAC MODULAR_FORM_TRANSFORM THEN
      EXISTS_TAC `group_carrier modular_group` THEN
      ASM_REWRITE_TAC[MODULAR_FORM_DELTA; ETA_AX];
      REWRITE_TAC[SLASH_APPLY; COMPLEX_POW_1] THEN
      UNDISCH_TAC `~(automorphy_factor a z = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_RING
   `tp * (--Cx(&1) * ((j pow 4 * e4) pow 2 * (j pow 6 * e6))) =
    tq * ((j * w) pow 2 * (j pow 12 * d))
    ==> j pow 14 * (tp * (--Cx(&1) * (e4 pow 2 * e6))) =
        j pow 14 * (tq * (w pow 2 * d))`)) THEN
  ASM_REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; COMPLEX_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A function of period h that a series represents at width M has its        *)
(* order (and every exponent of the series) in (M / h) Z: M divides ord *    *)
(* h.                                                                        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSUMS_PERIOD_ORD = prove
 (`!M s fn h.
     ~(M = 0) /\ laurent_qsums (&M) s fn /\
     ~(s = ring_0(laurent_field complex_ring)) /\
     (!z. z IN upper_halfplane ==> fn (z + Cx(&h)) = fn z)
     ==> ?k:int. laurent_ord complex_ring s * &h = &M * k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "qs"; "nz"; "per"] (CONJUNCTS th))) THEN
  USE_THEN "qs"
   (LABEL_TAC "sin" o CONJUNCT1 o REWRITE_RULE[laurent_qsums]) THEN
  MP_TAC(ISPECL [`&M:real`;
                 `s:((1->num)->complex)#((1->num)->complex)->bool`;
                 `fn:complex->complex`; `&h:real`]
    LAURENT_QSUMS_TRANSLATE) THEN
  ANTS_TAC THENL [USE_THEN "qs" ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `s' = laurent_of complex_ring
          (\m. laurent_coeff complex_ring m s *
               nome (&M) (Cx(real_of_int m) * Cx(&h)))` THEN
  POP_ASSUM(LABEL_TAC "ds") THEN DISCH_THEN(LABEL_TAC "qs'") THEN
  SUBGOAL_THEN
   `s':((1->num)->complex)#((1->num)->complex)->bool = s`
  (LABEL_TAC "ss") THENL
   [MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&M:real`; `fn:complex->complex`] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
    MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
    EXISTS_TAC `\z:complex. (fn:complex->complex) (z + Cx(&h))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `s:((1->num)->complex)#((1->num)->complex)->bool`]
    LAURENT_ORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FIELD_COMPLEX_RING]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  ABBREV_TAC `n = laurent_ord complex_ring s` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cn") (LABEL_TAC "c0")) THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `\m:int. laurent_coeff complex_ring m s *
             nome (&M) (Cx(real_of_int m) * Cx(&h))`; `n:int`]
   LAURENT_OF) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    USE_THEN "c0" (fun th -> FIRST_ASSUM(fun ii ->
      REWRITE_TAC[MATCH_MP th ii; COMPLEX_MUL_LZERO]));
    ALL_TAC] THEN
  USE_THEN "ds" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ss" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o SPEC `n:int` o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_FIELD
   `c = c * q ==> ~(c = Cx(&0)) ==> q = Cx(&1)`)) THEN
  USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[nome] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * (Cx(real_of_int n) * Cx(&h)) / Cx(&M) =
    ii * Cx(&2 * pi * (real_of_int n * &h / &M))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[CEXP_EQ_1; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:real` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `int_of_real m` THEN
  REWRITE_TAC[int_eq; int_mul_th; int_of_num_th] THEN
  ASM_SIMP_TAC[REAL_OF_INT_OF_REAL] THEN
  MP_TAC PI_NZ THEN
  UNDISCH_TAC `&2 * pi * (real_of_int n * &h / &M) = &2 * m * pi` THEN
  SUBGOAL_THEN `~(&M = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* v is not 0.                                                               *)
(* ------------------------------------------------------------------------- *)

let W1_VF_NONZERO = prove
 (`!G wf vf.
     sl2_t IN G /\ modular_form 1 G wf /\
     ~(!z. z IN upper_halfplane ==> wf z = Cx(&0)) /\
     ring_mul (laurent_field complex_ring) vf
       (laurent_theta complex_ring (modular_jq complex_ring)) =
     ring_pow (laurent_field complex_ring)
       (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one))) 2
     ==> ~(vf = ring_0(laurent_field complex_ring))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["tG"; "mf"; "nz"; "rel"] (CONJUNCTS th))) THEN
  DISCH_THEN(LABEL_TAC "v0") THEN
  STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  MP_TAC(SPEC `wf:complex->complex` LAURENT_EMBED_QCOEFF_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`1`; `G:mat2->bool`] THEN
    ASM_REWRITE_TAC[MAT2_TPOW_1];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`;
    `laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one))`;
    `2`]
   INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REWRITE_RULE[modular_form_series]
                 MODULAR_FORM_SERIES_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "rel" (SUBST1_TAC o SYM) THEN USE_THEN "v0" SUBST1_TAC THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN
  SIMP_TAC[LAURENT_THETA; MODULAR_JQ; FIELD_COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* A place P over a point c of the j-line: with n = 1, 2, 3 the order of     *)
(* j - j(t0) at a point t0 over c, E ord_P(j - c) = n and                    *)
(* E ord_P(v) + n = 2 a + 1, a the order at t0 of a slash of w.              *)
(* ------------------------------------------------------------------------- *)

let W1_ORDER_AT_POINT = prove
 (`!M G (kn:B ring) (f:(complex->complex)->B) sg Ph wf vf P c.
     ~(M = 0) /\ G subgroup_of modular_group /\
         congruence_subgroup_1 M SUBSET G /\
     field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg /\
     ring_homomorphism (qexp_function_field_c complex_ring G,kn) Ph /\
     (!u. u IN ring_carrier(qexp_function_field_c complex_ring G)
          ==> level_n_qemb M kn f (Ph u) =
              laurent_qexpand complex_ring M u) /\
     (!a. Ph (laurent_const complex_ring a) = f (level_n_const a)) /\
     Ph (modular_jq complex_ring) = f level_n_jgen /\
     modular_form 1 G wf /\ ~(!z. z IN upper_halfplane ==> wf z = Cx(&0)) /\
     vf IN ring_carrier(qexp_function_field_c complex_ring G) /\
     ring_mul (laurent_field complex_ring) vf
       (laurent_theta complex_ring (modular_jq complex_ring)) =
     ring_pow (laurent_field complex_ring)
       (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one))) 2
           /\
     curve_place (complex_ring,qexp_function_field_c complex_ring G)
                 (laurent_const complex_ring) P /\
     &0 < curve_ord (qexp_function_field_c complex_ring G) P
            (ring_sub (qexp_function_field_c complex_ring G)
               (modular_jq complex_ring) (laurent_const complex_ring c))
     ==> ?E a n.
           0 < E /\ 1 <= n /\ n <= 3 /\
           (c = Cx(&1728) ==> n = 2) /\ (c = Cx(&0) ==> n = 3) /\
           (~(c = Cx(&0)) /\ ~(c = Cx(&1728)) ==> n = 1) /\
           &E * curve_ord (qexp_function_field_c complex_ring G) P
                 (ring_sub (qexp_function_field_c complex_ring G)
                    (modular_jq complex_ring)
                    (laurent_const complex_ring c)) = &n /\
           &E * curve_ord (qexp_function_field_c complex_ring G) P vf + &n =
           &2 * &a + &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "sub"; "g1"; "fof"; "act"; "hom"; "qe"; "pc"; "pj"; "mf";
         "nz"; "vin"; "rel"; "pp"; "op"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `G:mat2->bool`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "gN" (el 0 cs) THEN LABEL_TAC "tG" (el 1 cs) THEN
    LABEL_TAC "fe" (el 4 cs) THEN LABEL_TAC "jin" (el 5 cs)) THEN
  X_CHOOSE_THEN `t0:complex` (CONJUNCTS_THEN2 (LABEL_TAC "t0")
   (SUBST_ALL_TAC o SYM)) (SPEC `c:complex` KLEIN_J_SURJECTIVE) THEN
  ABBREV_TAC `fb = qexp_function_field_c complex_ring G` THEN
  POP_ASSUM(LABEL_TAC "dfb") THEN
  SUBGOAL_THEN
   `field (fb:(((1->num)->complex)#((1->num)->complex)->bool)ring) /\
    field (kn:B ring)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ffb") (LABEL_TAC "fk")) THENL
   [ASM_SMT_TAC[field_extension; field_of_fractions]; ALL_TAC] THEN
  USE_THEN "fof" (MP_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fhom") (LABEL_TAC "finj")) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`]
    LEVEL_N_EXISTS_PLACE_ANALYTIC_ORDER_AT_EQ_MUL_ORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:B->bool` (X_CHOOSE_THEN `e0:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "pw") (CONJUNCTS_THEN2 (LABEL_TAC "e0")
     (LABEL_TAC "mo"))))) THEN
  MP_TAC(SPECL [`M:num`; `klein_j t0`] LEVEL_N_JSUB) THEN
  ABBREV_TAC `jsub =
      RESTRICTION upper_halfplane (\t. klein_j t - klein_j t0)` THEN
  POP_ASSUM(LABEL_TAC "djs") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "js1")
   (CONJUNCTS_THEN2 (LABEL_TAC "js2") (LABEL_TAC "js3"))) THEN
  SUBGOAL_THEN
   `ring_sub kn ((f:(complex->complex)->B) level_n_jgen)
                (f (level_n_const (klein_j t0))) = f jsub`
  (LABEL_TAC "xj") THENL
   [USE_THEN "js2" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    USE_THEN "fhom" (fun th ->
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB th)) THEN
    REWRITE_TAC[LEVEL_N_JGEN_IN_RING; LEVEL_N_CONST_IN_RING];
    ALL_TAC] THEN
  X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 (LABEL_TAC "jm")
   (CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "ncases")))
   (MATCH_MP JINV_SUB_ORDER_CASES (ASSUME `t0 IN upper_halfplane`)) THEN
  SUBGOAL_THEN `eventually (\w:complex. w IN upper_halfplane) (at t0)`
  (LABEL_TAC "ev")
  THENL
   [MATCH_MP_TAC EVENTUALLY_IN_OPEN THEN ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&e0 * curve_ord kn w0 ((f:(complex->complex)->B) jsub) = &n`
  (LABEL_TAC "jn") THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`\z. klein_j z - klein_j t0`; `t0:complex`] THEN
    USE_THEN "jm" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
    EXISTS_TAC `jsub:complex->complex` THEN CONJ_TAC THENL
     [USE_THEN "mo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EVENTUALLY_MONO THEN
      EXISTS_TAC `\w:complex. w IN upper_halfplane` THEN
      USE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "djs" (SUBST1_TAC o SYM) THEN SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < curve_ord kn w0 ((f:(complex->complex)->B) jsub)`
  (LABEL_TAC "jpos") THENL
   [MP_TAC(SPECL [`e0:num`;
                  `curve_ord kn w0 ((f:(complex->complex)->B) jsub)`;
                  `n:num`] INT_DIVISOR_BOUNDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "n1" MP_TAC THEN ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `modular_jq complex_ring`; `klein_j t0`; `w0:B->bool`;
    `P:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
   LEVEL_N_PLACE_RESTRICTION) THEN
  USE_THEN "dfb" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "xj" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` (X_CHOOSE_THEN `e1:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "gm") (CONJUNCTS_THEN2 (LABEL_TAC "e1")
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "eord")
       (K ALL_TAC))))))) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `gm:mat2`]
    LEVEL_N_ACTION_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP])
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "gtr"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gperm")
   (CONJUNCTS_THEN2 (LABEL_TAC "gaut") (K ALL_TAC))) THEN
  SUBGOAL_THEN `ring_monomorphism (kn,kn) ((sg:mat2->B->B) gm)` MP_TAC THENL
   [USE_THEN "gaut" MP_TAC THEN REWRITE_TAC[ring_automorphism] THEN
    REWRITE_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ghom") (LABEL_TAC "ginj")) THEN
  SUBGOAL_THEN `mat2_adj gm IN
      group_carrier modular_group` (LABEL_TAC "a") THENL
   [ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:mat2->B->B) gm ((f:(complex->complex)->B) jsub) = f jsub`
  (LABEL_TAC "gj") THENL
   [USE_THEN "xj" (SUBST1_TAC o SYM) THEN
    USE_THEN "ghom" (fun th -> MP_TAC(ISPECL
     [`(f:(complex->complex)->B) level_n_jgen`;
      `(f:(complex->complex)->B) (level_n_const (klein_j t0))`]
     (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN
      USE_THEN "fhom" (fun th -> MATCH_MP_TAC(MATCH_MP
        (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
      REWRITE_TAC[LEVEL_N_JGEN_IN_RING; LEVEL_N_CONST_IN_RING];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "gtr" (fun th ->
      REWRITE_TAC[MATCH_MP th (SPEC `M:num` LEVEL_N_JGEN_IN_RING);
                  MATCH_MP th (SPECL [`M:num`; `klein_j t0`]
                                LEVEL_N_CONST_IN_RING)]) THEN
    USE_THEN "a" (fun th ->
      REWRITE_TAC[MATCH_MP LEVEL_N_TRANSLATE_CLAUSES th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub fb (modular_jq complex_ring)
                (laurent_const complex_ring (klein_j t0)) IN ring_carrier fb /\
    (Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B)
      (ring_sub fb (modular_jq complex_ring)
                   (laurent_const complex_ring (klein_j t0))) =
    (f:(complex->complex)->B) jsub`
  (CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "py")) THENL
   [SUBGOAL_THEN
     `laurent_const complex_ring (klein_j t0) IN ring_carrier fb`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `complex_ring` THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      USE_THEN "fe" (ACCEPT_TAC o
        MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM);
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    USE_THEN "hom" (fun th -> MP_TAC(ISPECL
     [`modular_jq complex_ring`; `laurent_const complex_ring (klein_j t0)`]
     (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "pj" SUBST1_TAC THEN
    USE_THEN "pc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "xj" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&e0 * &e1 * curve_ord fb P
      (ring_sub fb (modular_jq complex_ring)
                   (laurent_const complex_ring (klein_j t0))) = &n`
  (LABEL_TAC "c1") THENL
   [USE_THEN "yin" (fun yin -> USE_THEN "eord" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th yin)])) THEN
    USE_THEN "py" SUBST1_TAC THEN USE_THEN "gj" SUBST1_TAC THEN
    USE_THEN "jn" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `wf:complex->complex`;
    `vf:((1->num)->complex)#((1->num)->complex)->bool`; `gm:mat2`]
   W1_VF_TRANSLATE) THEN
  USE_THEN "dfb" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Wf = modular_slash (&1) (mat2_adj gm) (wf:complex->complex)` THEN
  POP_ASSUM(LABEL_TAC "dW") THEN
  DISCH_THEN(X_CHOOSE_THEN `tp:complex->complex`
   (X_CHOOSE_THEN `tq:complex->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "tpr") (CONJUNCTS_THEN2 (LABEL_TAC "tqr")
       (CONJUNCTS_THEN2 (LABEL_TAC "tq0") (CONJUNCTS_THEN2 (LABEL_TAC "tfr")
         (LABEL_TAC "tpt"))))))) THEN
  SUBGOAL_THEN
   `(sg:mat2->B->B) gm
      ((Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) vf) IN
    ring_carrier kn /\
    ~(sg gm (Ph vf) = ring_0 kn)`
  (CONJUNCTS_THEN2 (LABEL_TAC "Yin") (LABEL_TAC "Ynz")) THENL
   [SUBGOAL_THEN
     `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) vf IN
      ring_carrier kn /\ ~(Ph vf = ring_0 kn)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC
         `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
        `kn:B ring`;
        `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`]
       FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
      REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
      DISCH_THEN(MP_TAC o SPEC
       `vf:((1->num)->complex)#((1->num)->complex)->bool` o CONJUNCT2) THEN
      ANTS_TAC THENL [USE_THEN "vin" ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "fb" THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC W1_VF_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`G:mat2->bool`; `wf:complex->complex`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "gperm" (fun th ->
        REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "ginj" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) tq IN ring_carrier kn /\ ~(f tq = ring_0 kn)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fq") (LABEL_TAC "fq0")) THENL
   [CONJ_TAC THENL
     [USE_THEN "fhom" (fun th -> MATCH_MP_TAC(MATCH_MP
        (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
      USE_THEN "tqr" ACCEPT_TAC;
      USE_THEN "tqr" (fun tqr -> USE_THEN "finj" (fun th ->
        REWRITE_TAC[MATCH_MP th tqr])) THEN
      USE_THEN "tq0" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(tp = ring_0 (level_n_ring M))` (LABEL_TAC "tp0") THENL
   [DISCH_THEN(fun th -> USE_THEN "tfr" (MP_TAC o REWRITE_RULE[th])) THEN
    USE_THEN "fhom" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    USE_THEN "fk" (fun fk -> USE_THEN "fq" (fun fq ->
      USE_THEN "Yin" (fun yin ->
        REWRITE_TAC[MATCH_MP FIELD_MUL_EQ_0 (CONJ fk (CONJ fq yin))]))) THEN
    USE_THEN "fq0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "Ynz" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord kn w0 ((f:(complex->complex)->B) tp) =
    curve_ord kn w0 (f tq) +
    curve_ord kn w0
     ((sg:mat2->B->B) gm
        ((Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) vf))`
  (LABEL_TAC "om") THENL
   [USE_THEN "tfr" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(ISPECL
     [`complex_ring`; `kn:B ring`;
      `(f:(complex->complex)->B) o level_n_const`; `w0:B->bool`]
     CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `has_meromorphic_order tp t0
      (&e0 * curve_ord kn w0 ((f:(complex->complex)->B) tp)) /\
    has_meromorphic_order tq t0 (&e0 * curve_ord kn w0 (f tq))`
  (CONJUNCTS_THEN2 (LABEL_TAC "mtp") (LABEL_TAC "mtq")) THENL
   [CONJ_TAC THEN USE_THEN "mo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `G:mat2->bool`; `wf:complex->complex`;
                `mat2_adj gm`] W1_SLASH_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "dW" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "Whol" (el 0 cs) THEN
    X_CHOOSE_THEN `z1:complex` STRIP_ASSUME_TAC (el 3 cs)) THEN
  SUBGOAL_THEN
   `has_meromorphic_order Wf t0 (&(analytic_order Wf t0))`
  (LABEL_TAC "mW") THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_ANALYTIC THEN CONJ_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET];
      MP_TAC(ISPECL [`Wf:complex->complex`; `upper_halfplane`; `z1:complex`;
                     `t0:complex`] HOLOMORPHIC_NOT_EVENTUALLY_ZERO) THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `has_meromorphic_order modular_discriminant t0 (&0)`
  (LABEL_TAC "mD")
  THENL
   [SUBGOAL_THEN `modular_discriminant analytic_on {t0}` ASSUME_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET;
                   HOLOMORPHIC_ON_MODULAR_DISCRIMINANT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`modular_discriminant`; `t0:complex`]
      HAS_MEROMORPHIC_ORDER_ANALYTIC) THEN
    ASM_SIMP_TAC[ANALYTIC_ORDER_EQ_0; MODULAR_DISCRIMINANT_NONZERO] THEN
    REWRITE_TAC[EVENTUALLY_FALSE; TRIVIAL_LIMIT_AT];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP EISNORM_4_6_HAS_MEROMORPHIC_ORDER
         (ASSUME `t0 IN upper_halfplane`)) THEN
  MP_TAC(MATCH_MP JINV_SUB_HAS_MEROMORPHIC_ORDER
         (ASSUME `t0 IN upper_halfplane`)) THEN
  ABBREV_TAC `a4 = analytic_order (eisenstein_e 4) t0` THEN
  ABBREV_TAC `a6 = analytic_order (eisenstein_e 6) t0` THEN
  DISCH_THEN(LABEL_TAC "jm2") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mE4") (LABEL_TAC "mE6")) THEN
  SUBGOAL_THEN `&n:int = &((2 * a4 + a6) + 1)` (LABEL_TAC "eq2") THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`\z. klein_j z - klein_j t0`; `t0:complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&e0 * curve_ord kn w0 ((f:(complex->complex)->B) tp) +
    (&0 + (&2 * &a4 + &a6)) =
    &e0 * curve_ord kn w0 (f tq) + (&2 * &(analytic_order Wf t0) + &0)`
  (LABEL_TAC "eq1") THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\z. (tq:complex->complex) z * (Wf z pow 2 * modular_discriminant z)`;
      `t0:complex`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
      EXISTS_TAC
       `\z. (tp:complex->complex) z *
            (--Cx(&1) * (eisenstein_e 4 z pow 2 * eisenstein_e 6 z))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_MUL THEN CONJ_TAC THENL
         [REWRITE_TAC[ETA_AX] THEN USE_THEN "mtp" ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_CONST THEN
          REWRITE_TAC[COMPLEX_NEG_EQ_0; CX_INJ] THEN
          CONV_TAC REAL_RAT_REDUCE_CONV;
          ALL_TAC] THEN
        MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_POW THEN
          REWRITE_TAC[ETA_AX] THEN USE_THEN "mE4" ACCEPT_TAC;
          REWRITE_TAC[ETA_AX] THEN USE_THEN "mE6" ACCEPT_TAC];
        MATCH_MP_TAC EVENTUALLY_MONO THEN
        EXISTS_TAC `\w:complex. w IN upper_halfplane` THEN
        USE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "tpt" ACCEPT_TAC];
      MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN USE_THEN "mtq" ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_POW THEN
        REWRITE_TAC[ETA_AX] THEN USE_THEN "mW" ACCEPT_TAC;
        REWRITE_TAC[ETA_AX] THEN USE_THEN "mD" ACCEPT_TAC]];
    ALL_TAC] THEN
  USE_THEN "vin" (fun vin -> USE_THEN "eord" (fun th ->
    LABEL_TAC "ev3" (MATCH_MP th vin))) THEN
  MAP_EVERY EXISTS_TAC [`e0 * e1`; `analytic_order Wf t0`; `n:num`] THEN
  USE_THEN "n1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ncases" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_MUL_ASSOC] THEN
  USE_THEN "c1" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LT_MULT] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "eq1" MP_TAC THEN USE_THEN "om" SUBST1_TAC THEN
  USE_THEN "ev3" SUBST1_TAC THEN USE_THEN "eq2" MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Orders of products, powers and q^M-substitutions of nonzero Laurent       *)
(* series over the complex numbers, with closure and nonvanishing.           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ORD_MUL_COMPLEX = prove
 (`!x y. x IN ring_carrier(laurent_field complex_ring) /\
         y IN ring_carrier(laurent_field complex_ring) /\
         ~(x = ring_0(laurent_field complex_ring)) /\
         ~(y = ring_0(laurent_field complex_ring))
         ==> ring_mul (laurent_field complex_ring) x y IN
             ring_carrier(laurent_field complex_ring) /\
             ~(ring_mul (laurent_field complex_ring) x y =
               ring_0(laurent_field complex_ring)) /\
             laurent_ord complex_ring
               (ring_mul (laurent_field complex_ring) x y) =
             laurent_ord complex_ring x + laurent_ord complex_ring y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; LAURENT_ORD_MUL;
               FIELD_COMPLEX_RING]);;

let LAURENT_ORD_POW_COMPLEX = prove
 (`!x n. x IN ring_carrier(laurent_field complex_ring) /\
         ~(x = ring_0(laurent_field complex_ring))
         ==> ring_pow (laurent_field complex_ring) x n IN
             ring_carrier(laurent_field complex_ring) /\
             ~(ring_pow (laurent_field complex_ring) x n =
               ring_0(laurent_field complex_ring)) /\
             laurent_ord complex_ring
               (ring_pow (laurent_field complex_ring) x n) =
             &n * laurent_ord complex_ring x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; LAURENT_ORD_POW;
               FIELD_COMPLEX_RING]);;

let LAURENT_ORD_QEXPAND_COMPLEX = prove
 (`!M x. ~(M = 0) /\ x IN ring_carrier(laurent_field complex_ring) /\
         ~(x = ring_0(laurent_field complex_ring))
         ==> laurent_qexpand complex_ring M x IN
             ring_carrier(laurent_field complex_ring) /\
             ~(laurent_qexpand complex_ring M x =
               ring_0(laurent_field complex_ring)) /\
             laurent_ord complex_ring (laurent_qexpand complex_ring M x) =
             &M * laurent_ord complex_ring x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  MP_TAC(ISPECL [`complex_ring`; `M:num`]
    RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`; `laurent_field complex_ring`;
    `laurent_qexpand complex_ring M`]
   FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field complex_ring` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[LAURENT_ORD_QEXPAND; FIELD_COMPLEX_RING]]);;

let W1_SERIES_ORD_LEMMA = prove
 (`!M A Bq S tJ sD.
     ~(M = 0) /\
     A IN ring_carrier(laurent_field complex_ring) /\
     Bq IN ring_carrier(laurent_field complex_ring) /\
     S IN ring_carrier(laurent_field complex_ring) /\
     tJ IN ring_carrier(laurent_field complex_ring) /\
     sD IN ring_carrier(laurent_field complex_ring) /\
     ~(A = ring_0(laurent_field complex_ring)) /\
     ~(Bq = ring_0(laurent_field complex_ring)) /\
     ~(S = ring_0(laurent_field complex_ring)) /\
     ~(tJ = ring_0(laurent_field complex_ring)) /\
     ~(sD = ring_0(laurent_field complex_ring)) /\
     ring_mul (laurent_field complex_ring) A
       (laurent_qexpand complex_ring M
         (ring_mul (laurent_field complex_ring) tJ sD)) =
     ring_mul (laurent_field complex_ring) Bq
       (ring_mul (laurent_field complex_ring)
         (ring_pow (laurent_field complex_ring) S 2)
         (laurent_qexpand complex_ring M sD))
     ==> laurent_ord complex_ring A + &M * laurent_ord complex_ring tJ =
         laurent_ord complex_ring Bq + &2 * laurent_ord complex_ring S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_ord complex_ring`) THEN
  ASM_SIMP_TAC[LAURENT_ORD_MUL_COMPLEX; LAURENT_ORD_POW_COMPLEX;
               LAURENT_ORD_QEXPAND_COMPLEX] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The translates of v are not 0.                                            *)
(* ------------------------------------------------------------------------- *)

let W1_VF_IMAGE_NONZERO = prove
 (`!M G (kn:B ring) (f:(complex->complex)->B) sg Ph wf vf gm.
     ~(M = 0) /\ G subgroup_of modular_group /\
         congruence_subgroup_1 M SUBSET G /\
     field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg /\
     ring_homomorphism (qexp_function_field_c complex_ring G,kn) Ph /\
     modular_form 1 G wf /\ ~(!z. z IN upper_halfplane ==> wf z = Cx(&0)) /\
     vf IN ring_carrier(qexp_function_field_c complex_ring G) /\
     ring_mul (laurent_field complex_ring) vf
       (laurent_theta complex_ring (modular_jq complex_ring)) =
     ring_pow (laurent_field complex_ring)
       (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one))) 2
           /\
     gm IN group_carrier modular_group
     ==> ~(vf = ring_0(qexp_function_field_c complex_ring G)) /\
         sg gm (Ph vf) IN ring_carrier kn /\
         ~(sg gm (Ph vf) = ring_0 kn)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "sub"; "g1"; "fof"; "act"; "hom"; "mf"; "nz"; "vin"; "rel";
         "gm"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `G:mat2->bool`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "tG" (el 1 cs) THEN LABEL_TAC "fe" (el 4 cs)) THEN
  SUBGOAL_THEN
   `~(vf = ring_0(qexp_function_field_c complex_ring G))`
  (LABEL_TAC "vnz") THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC W1_VF_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`G:mat2->bool`; `wf:complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "vnz" (fun th -> REWRITE_TAC[th]) THEN
  ABBREV_TAC `fb = qexp_function_field_c complex_ring G` THEN
  SUBGOAL_THEN
   `field (fb:(((1->num)->complex)#((1->num)->complex)->bool)ring) /\
    field (kn:B ring)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ffb") (LABEL_TAC "fk")) THENL
   [ASM_SMT_TAC[field_extension; field_of_fractions]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `gm:mat2`]
    LEVEL_N_ACTION_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gperm")
   (CONJUNCTS_THEN2 (LABEL_TAC "gaut") (K ALL_TAC))) THEN
  SUBGOAL_THEN `ring_monomorphism (kn,kn) ((sg:mat2->B->B) gm)` MP_TAC THENL
   [USE_THEN "gaut" MP_TAC THEN REWRITE_TAC[ring_automorphism] THEN
    REWRITE_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ghom") (LABEL_TAC "ginj")) THEN
  SUBGOAL_THEN
   `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) vf IN
    ring_carrier kn /\ ~(Ph vf = ring_0 kn)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC
       `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
      `kn:B ring`;
      `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`]
     FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
    REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
    DISCH_THEN(MP_TAC o SPEC
     `vf:((1->num)->complex)#((1->num)->complex)->bool` o CONJUNCT2) THEN
    ANTS_TAC THENL [USE_THEN "vin" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "vnz" ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "gperm" (fun th ->
      REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "ginj" (fun th -> ASM_SIMP_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* A place P at a pole of j: with ord_P(j) = -h and e h = M,                 *)
(* e ord_P(v) = 2 n + M, n the order at width M of the q-expansion of a      *)
(* slash W of w, and the image of T^h fixes the translates.                  *)
(* ------------------------------------------------------------------------- *)

let W1_ORDER_AT_POLE = prove
 (`!M G (kn:B ring) (f:(complex->complex)->B) sg Ph wf vf P.
     ~(M = 0) /\ G subgroup_of modular_group /\
         congruence_subgroup_1 M SUBSET G /\
     field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg /\
     ring_homomorphism (qexp_function_field_c complex_ring G,kn) Ph /\
     (!u. u IN ring_carrier(qexp_function_field_c complex_ring G)
          ==> level_n_qemb M kn f (Ph u) =
              laurent_qexpand complex_ring M u) /\
     (!a. Ph (laurent_const complex_ring a) = f (level_n_const a)) /\
     Ph (modular_jq complex_ring) = f level_n_jgen /\
     modular_form 1 G wf /\ ~(!z. z IN upper_halfplane ==> wf z = Cx(&0)) /\
     vf IN ring_carrier(qexp_function_field_c complex_ring G) /\
     ring_mul (laurent_field complex_ring) vf
       (laurent_theta complex_ring (modular_jq complex_ring)) =
     ring_pow (laurent_field complex_ring)
       (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) wf (i one))) 2
           /\
     curve_place (complex_ring,qexp_function_field_c complex_ring G)
                 (laurent_const complex_ring) P /\
     curve_ord (qexp_function_field_c complex_ring G) P
               (modular_jq complex_ring) < &0
     ==> ?gm e h sW.
           gm IN group_carrier modular_group /\ e * h = M /\
           curve_ord (qexp_function_field_c complex_ring G) P
                     (modular_jq complex_ring) = -- &h /\
           laurent_qsums (&M) sW (modular_slash (&1) (mat2_adj gm) wf) /\
           ~(sW = ring_0(laurent_field complex_ring)) /\
           &e * curve_ord (qexp_function_field_c complex_ring G) P vf =
           &2 * laurent_ord complex_ring sW + &M /\
           (!y. y IN ring_carrier(qexp_function_field_c complex_ring G)
                ==> sg (ring_mat2 (&1) (&h) (&0) (&1)) (sg gm (Ph y)) =
                    sg gm (Ph y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "sub"; "g1"; "fof"; "act"; "hom"; "qe"; "pc"; "pj"; "mf";
         "nz"; "vin"; "rel"; "pp"; "op"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `G:mat2->bool`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "gN" (el 0 cs) THEN LABEL_TAC "tG" (el 1 cs)) THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `P:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
   LEVEL_N_POLE_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` (X_CHOOSE_THEN `e:num`
   (X_CHOOSE_THEN `h:num`
     (CONJUNCTS_THEN2 (LABEL_TAC "gm") (CONJUNCTS_THEN2 (LABEL_TAC "ehM")
       (CONJUNCTS_THEN2 (LABEL_TAC "oj") (CONJUNCTS_THEN2 (LABEL_TAC "oy")
         (LABEL_TAC "fix")))))))) THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `wf:complex->complex`;
    `vf:((1->num)->complex)#((1->num)->complex)->bool`; `gm:mat2`]
   W1_VF_IMAGE_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vnz")
   (CONJUNCTS_THEN2 (LABEL_TAC "Yin") (LABEL_TAC "Ynz"))) THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `wf:complex->complex`;
    `vf:((1->num)->complex)#((1->num)->complex)->bool`; `gm:mat2`]
   W1_VF_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `G:mat2->bool`; `wf:complex->complex`;
                `mat2_adj gm`] W1_SLASH_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
  ABBREV_TAC `Wf = modular_slash (&1) (mat2_adj gm) (wf:complex->complex)` THEN
  POP_ASSUM(LABEL_TAC "dW") THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "Whol" (el 0 cs) THEN LABEL_TAC "Wper" (el 1 cs) THEN
    LABEL_TAC "Wbd" (el 2 cs) THEN
    X_CHOOSE_THEN `z1:complex` STRIP_ASSUME_TAC (el 3 cs)) THEN
  DISCH_THEN(X_CHOOSE_THEN `tp:complex->complex`
   (X_CHOOSE_THEN `tq:complex->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "tpr") (CONJUNCTS_THEN2 (LABEL_TAC "tqr")
       (CONJUNCTS_THEN2 (LABEL_TAC "tq0") (CONJUNCTS_THEN2 (LABEL_TAC "tfr")
         (LABEL_TAC "tpt"))))))) THEN
  USE_THEN "fof" (MP_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fk" (el 1 cs) THEN MP_TAC(el 2 cs)) THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fhom") (LABEL_TAC "finj")) THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) tq IN ring_carrier kn /\ ~(f tq = ring_0 kn)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fq") (LABEL_TAC "fq0")) THENL
   [CONJ_TAC THENL
     [USE_THEN "fhom" (fun th -> MATCH_MP_TAC(MATCH_MP
        (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
      USE_THEN "tqr" ACCEPT_TAC;
      USE_THEN "tqr" (fun tqr -> USE_THEN "finj" (fun th ->
        REWRITE_TAC[MATCH_MP th tqr])) THEN
      USE_THEN "tq0" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(tp = ring_0 (level_n_ring M))` (LABEL_TAC "tp0") THENL
   [DISCH_THEN(fun th -> USE_THEN "tfr" (MP_TAC o REWRITE_RULE[th])) THEN
    USE_THEN "fhom" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    USE_THEN "fk" (fun fk -> USE_THEN "fq" (fun fq ->
      USE_THEN "Yin" (fun yin ->
        REWRITE_TAC[MATCH_MP FIELD_MUL_EQ_0 (CONJ fk (CONJ fq yin))]))) THEN
    USE_THEN "fq0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "Ynz" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &M` (LABEL_TAC "mr") THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`&M:real`; `Wf:complex->complex`] LAURENT_QSUMS_QCOEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `sW = laurent_embed complex_ring
          (\m:1->num. qcoefficient (&M) (Wf:complex->complex) (m one))` THEN
  DISCH_THEN(LABEL_TAC "qW") THEN
  SUBGOAL_THEN `~(sW = ring_0 (laurent_field complex_ring))`
  (LABEL_TAC "sWnz") THENL
   [DISCH_THEN(fun th -> USE_THEN "qW" (MP_TAC o REWRITE_RULE[th])) THEN
    DISCH_THEN(MP_TAC o SPEC `z1:complex` o MATCH_MP LAURENT_QSUMS_ZERO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC FIELD_LAURENT_COMPLEX THEN
  MP_TAC(CONJUNCT2 QEXP_NEG_EISNORM_4_SQ_6_THETA) THEN
  MP_TAC(SPECL [`12`; `modular_discriminant`] LEVEL_ONE_FORM_QSUMS) THEN
  REWRITE_TAC[MODULAR_FORM_DELTA] THEN
  MP_TAC(SPECL
   [`14`; `\u:complex. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u)`]
   LEVEL_ONE_FORM_QSUMS) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL
     [`14`; `group_carrier modular_group`; `--Cx(&1)`;
      `\u:complex. eisenstein_e 4 u pow 2 * eisenstein_e 6 u`]
      MODULAR_FORM_CMUL) THEN
    REWRITE_TAC[EISNORM_4_SQ_6_MODULAR_FORM] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq complex_ring IN ring_carrier(laurent_field complex_ring) /\
    laurent_theta complex_ring (modular_jq complex_ring) IN
    ring_carrier(laurent_field complex_ring) /\
    ~(laurent_theta complex_ring (modular_jq complex_ring) =
      ring_0(laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[LAURENT_THETA; MODULAR_JQ; FIELD_COMPLEX_RING;
             LAURENT_THETA_MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_ord complex_ring
      (laurent_theta complex_ring (modular_jq complex_ring)) = -- &1`
  (LABEL_TAC "otJ") THENL
   [MP_TAC(ISPECL [`complex_ring`; `modular_jq complex_ring`]
      LAURENT_ORD) THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_ORD_MODULAR_JQ) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    STRIP_TAC THEN MATCH_MP_TAC LRF_ORD_UNIQUE THEN
    ASM_SIMP_TAC[LAURENT_THETA; FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_RZERO; COMPLEX_ENTIRE;
                COMPLEX_RING_OF_INT; CX_INJ; int_neg_th; int_of_num_th] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC
   `sF = laurent_embed complex_ring
          (\k:1->num. qcoefficient (&1)
             (\u. --Cx(&1) * (eisenstein_e 4 u pow 2 * eisenstein_e 6 u))
                 (k one))` THEN
  ABBREV_TAC
   `sD = laurent_embed complex_ring
          (\k:1->num. qcoefficient (&1) modular_discriminant (k one))` THEN
  ABBREV_TAC
   `tJ = laurent_theta complex_ring (modular_jq complex_ring)` THEN
  DISCH_THEN(LABEL_TAC "qF") THEN DISCH_THEN(LABEL_TAC "qD") THEN
  DISCH_THEN(LABEL_TAC "th") THEN
  SUBGOAL_THEN `~(sD = ring_0 (laurent_field complex_ring))`
  (LABEL_TAC "sDnz") THENL
   [MP_TAC(SPEC `1` MF_DELTA_QSUMS) THEN REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `s1:((1->num)->complex)#((1->num)->complex)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    MATCH_MP_TAC(MESON[]
     `(s1:A) = sD ==> ~(s1 = z) ==> ~(sD = z)`) THEN
    MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&1:real`; `modular_discriminant`] THEN
    ASM_REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sD IN ring_carrier(laurent_field complex_ring) /\
    sW IN ring_carrier(laurent_field complex_ring) /\
    laurent_qsums (&M) (level_n_qexp M tp) tp /\
    laurent_qsums (&M) (level_n_qexp M tq) tq`
  (CONJUNCTS_THEN2 (LABEL_TAC "sDin") (CONJUNCTS_THEN2 (LABEL_TAC "sWin")
    (CONJUNCTS_THEN2 (LABEL_TAC "qtp") (LABEL_TAC "qtq")))) THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "qD" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[laurent_qsums]);
      USE_THEN "qW" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[laurent_qsums]);
      MATCH_MP_TAC LEVEL_N_QEXP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LEVEL_N_QEXP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `M:num` LEVEL_N_QEXP_MONOMORPHISM) THEN
  ANTS_TAC THENL [USE_THEN "m0" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
  DISCH_THEN(LABEL_TAC "qinj" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring) (level_n_qexp M tp)
      (laurent_qexpand complex_ring M
        (ring_mul (laurent_field complex_ring) tJ sD)) =
    ring_mul (laurent_field complex_ring) (level_n_qexp M tq)
      (ring_mul (laurent_field complex_ring)
        (ring_pow (laurent_field complex_ring) sW 2)
        (laurent_qexpand complex_ring M sD))`
  (LABEL_TAC "ser") THENL
   [MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`&M:real`;
      `\z. (tq:complex->complex) z * (Wf z pow 2 * modular_discriminant z)`]
      THEN
    USE_THEN "mr" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
      EXISTS_TAC
       `\z. (tp:complex->complex) z *
            (--Cx(&1) * (eisenstein_e 4 z pow 2 * eisenstein_e 6 z))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[] THEN USE_THEN "tpt" ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LAURENT_QSUMS_MUL THEN
      USE_THEN "mr" (fun th -> REWRITE_TAC[th; ETA_AX]) THEN
      USE_THEN "qtp" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC LAURENT_QSUMS_QEXPAND THEN
      USE_THEN "m0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "th" (SUBST1_TAC o SYM) THEN USE_THEN "qF" ACCEPT_TAC;
      MATCH_MP_TAC LAURENT_QSUMS_MUL THEN
      USE_THEN "mr" (fun th -> REWRITE_TAC[th; ETA_AX]) THEN
      USE_THEN "qtq" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC LAURENT_QSUMS_MUL THEN
      USE_THEN "mr" (fun th -> REWRITE_TAC[th; ETA_AX]) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC LAURENT_QSUMS_POW THEN
        USE_THEN "mr" (fun th -> REWRITE_TAC[th; ETA_AX]) THEN
        USE_THEN "qW" ACCEPT_TAC;
        MATCH_MP_TAC LAURENT_QSUMS_QEXPAND THEN
        USE_THEN "m0" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "qD" ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `level_n_qexp M tp`; `level_n_qexp M tq`;
    `sW:((1->num)->complex)#((1->num)->complex)->bool`;
    `tJ:((1->num)->complex)#((1->num)->complex)->bool`;
    `sD:((1->num)->complex)#((1->num)->complex)->bool`]
   W1_SERIES_ORD_LEMMA) THEN
  ANTS_TAC THENL
   [USE_THEN "ser" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "tpr" (fun tpr -> USE_THEN "qinj" (fun th ->
      REWRITE_TAC[MATCH_MP th tpr])) THEN
    USE_THEN "tqr" (fun tqr -> USE_THEN "qinj" (fun th ->
      REWRITE_TAC[MATCH_MP th tqr])) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "qtp" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[laurent_qsums]);
      USE_THEN "qtq" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[laurent_qsums])];
    ALL_TAC] THEN
  USE_THEN "otJ" SUBST1_TAC THEN DISCH_THEN(LABEL_TAC "ords") THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mono") (LABEL_TAC "qf")) THEN
  MP_TAC(ISPECL
   [`kn:B ring`; `level_n_qemb M (kn:B ring) f`;
    `(f:(complex->complex)->B) tp`; `(f:(complex->complex)->B) tq`;
    `(sg:mat2->B->B) gm
       ((Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) vf)`]
   LAURENT_ORD_EMB_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "tpr" (fun tpr -> USE_THEN "qf" (fun th ->
    REWRITE_TAC[MATCH_MP th tpr])) THEN
  USE_THEN "tqr" (fun tqr -> USE_THEN "qf" (fun th ->
    REWRITE_TAC[MATCH_MP th tqr])) THEN
  USE_THEN "vin" (fun vin -> USE_THEN "vnz" (fun vnz ->
    USE_THEN "oy" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ vin vnz)]))) THEN
  DISCH_THEN(LABEL_TAC "fac") THEN
  MAP_EVERY EXISTS_TAC
   [`gm:mat2`; `e:num`; `h:num`;
    `sW:((1->num)->complex)#((1->num)->complex)->bool`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gm" ACCEPT_TAC;
    USE_THEN "ehM" ACCEPT_TAC;
    USE_THEN "oj" ACCEPT_TAC;
    USE_THEN "dW" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "qW" ACCEPT_TAC;
    USE_THEN "sWnz" ACCEPT_TAC;
    USE_THEN "fac" SUBST1_TAC THEN USE_THEN "ords" MP_TAC THEN
    INT_ARITH_TAC;
    USE_THEN "fix" ACCEPT_TAC]);;

the_interface := mg_ig_w1orders_saved_interface;;
type_invention_error := mg_ig_w1orders_saved_tie;;
