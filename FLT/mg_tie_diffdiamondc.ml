(* ========================================================================= *)
(* Combinations of lifts of differentials of X_1(M) to the complex numbers,  *)
(* and the diamond correspondences over the complex numbers on them.         *)
(*                                                                           *)
(*   X1_REGULAR_DIFFERENTIALS_COMPLEX_LIFT_COMBINATION: for an algebraically *)
(*     closed field k with a homomorphism sg into C, every regular           *)
(*     differential of X_1(M) over C is a combination with complex           *)
(*     coefficients of the lifts of finitely many regular differentials      *)
(*     over k.                                                               *)
(*   X1_DIAMOND_DIFFERENTIAL_CORRESPONDENCE_COMPLEX_SUM: the diamond         *)
(*     correspondence at d over C is, on a differential om = x dj, the       *)
(*     differential (s^-1 x) dj with the diamond automorphism s; so it is    *)
(*     additive and commutes with the multiplication by constants, and it    *)
(*     maps a combination of differentials with constant coefficients to     *)
(*     the combination of the images.                                        *)
(*                                                                           *)
(* With the diamond correspondence on a lift (FLT/mg_tie_diffdiamond.ml)     *)
(* these give the diamond correspondence over C on every regular             *)
(* differential. No new definitions.                                         *)
(* ========================================================================= *)

let mg_tie_diffdiamondc_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tie_diffdiamond.ml";;
type_invention_error := false;;
needs "FLT/mg_tie_diffcusp.ml";;

let mg_tie_diffdiamondc_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

new_type_abbrev("mgte_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mgte_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;
new_type_abbrev("mgte_om",`:(mgte_lc->mgte_lc)->bool`);;

(* The lift of a differential of X_1(M) from k to C along sg, as a term with *)
(* the free variables k, h, sg and M; lf stands for it in the statements.    *)

let mg_tie_diffdiamondc_lift =
 `kahler_lift (k:B ring,x1_function_field_bar k h M) (laurent_const k)
   (FST(kahler_module
         (complex_ring,x1_function_field_bar complex_ring Cx M)
         (laurent_const complex_ring)),
    \a y. SND(kahler_module
               (complex_ring,x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring))
            (laurent_coeffmap (k,complex_ring) (sg:B->complex) a) y)
   (\z. kahler_d (complex_ring,x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring)
          (laurent_coeffmap (k,complex_ring) sg z))`;;

let mg_tie_diffdiamondc_tm tm =
  subst [mg_tie_diffdiamondc_lift,
         `lf:((mgte_lb->mgte_lb)->bool)->mgte_om`] tm;;

let mg_tie_diffdiamondc_closed tm =
  list_mk_forall([`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`],
                 mg_tie_diffdiamondc_tm tm);;

(* ------------------------------------------------------------------------- *)
(* Every regular differential of X_1(M) over C is a combination with complex *)
(* coefficients of finitely many lifts of regular differentials over k (the  *)
(* lifts span, a member of a span lies in the span of a finite subset, and   *)
(* the span of a finite family consists of its combinations).                *)
(* ------------------------------------------------------------------------- *)

let X1_REGULAR_DIFFERENTIALS_COMPLEX_LIFT_COMBINATION = prove
 (mg_tie_diffdiamondc_closed
  `!et:mgte_om.
        algebraically_closed_field (k:B ring) /\
        ring_homomorphism (rational_field,k) (h:real->B) /\
        ring_homomorphism (k,complex_ring) (sg:B->complex) /\ ~(M = 0) /\
        et IN curve_regular_differentials
               (complex_ring,x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring)
        ==> ?n (c:num->complex) (om:num->(mgte_lb->mgte_lb)->bool).
                (!i. i < n
                     ==> om i IN curve_regular_differentials
                                  (k,x1_function_field_bar k h M)
                                  (laurent_const k)) /\
                et = group_sum
                      (FST(kahler_module
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring)))
                      {i | i < n}
                      (\i. SND(kahler_module
                                (complex_ring,
                                 x1_function_field_bar complex_ring Cx M)
                                (laurent_const complex_ring))
                             (laurent_const complex_ring (c i))
                             ((lf:((mgte_lb->mgte_lb)->bool)->mgte_om)
                              (om i)))`,
  let lemma = prove
   (`!(gm:P->Q) (om:num->P) s n.
        (!m. m < n ==> om m IN s) /\
        (!x. x IN s ==> ?m. m < n /\ om m = x)
        ==> IMAGE gm s = IMAGE (\i. gm (om i)) {i | i < n}`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`]
    X1_REGULAR_DIFFERENTIALS_COMPLEX_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "reg")
   (MP_TAC o SPEC `et:mgte_om`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_COMPLEX_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[CARRIER_SUBMODULE_GENERATED] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] MODULE_SPAN_FINITARY)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:mgte_om->bool`
   (fun th ->
      MP_TAC(CONJUNCT2(CONJUNCT2 th)) THEN
      MP_TAC(GEN_REWRITE_RULE I [FINITE_SUBSET_IMAGE]
              (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s':((mgte_lb->mgte_lb)->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL
   [`s':((mgte_lb->mgte_lb)->bool)->bool`;
    `CARD(s':((mgte_lb->mgte_lb)->bool)->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  ABBREV_TAC `n = CARD(s':((mgte_lb->mgte_lb)->bool)->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `om:num->(mgte_lb->mgte_lb)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "oms")
     (LABEL_TAC "sur" o REWRITE_RULE[EXISTS_UNIQUE_THM]))) THEN
  SUBGOAL_THEN (mg_tie_diffdiamondc_tm
   `IMAGE (lf:((mgte_lb->mgte_lb)->bool)->mgte_om)
          (s':((mgte_lb->mgte_lb)->bool)->bool) =
    IMAGE (\i. lf ((om:num->(mgte_lb->mgte_lb)->bool) i)) {i | i < n}`)
  SUBST1_TAC THENL
   [MATCH_MP_TAC lemma THEN
    USE_THEN "oms" (fun th1 -> USE_THEN "sur" (fun th2 ->
      MESON_TAC[th1; th2]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (om:num->(mgte_lb->mgte_lb)->bool) i IN
            curve_regular_differentials
             (k:B ring,x1_function_field_bar k h M) (laurent_const k)`
  (LABEL_TAC "omr") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "oms" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c ==> d <=> c ==> a /\ b ==> d`]
   MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "reg" (MP_TAC o SPEC
     `(om:num->(mgte_lb->mgte_lb)->bool) i`) THEN
    ANTS_TAC THENL
     [USE_THEN "omr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[curve_regular_differentials; IN_ELIM_THM]];
    ALL_TAC] THEN
  BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` (ASSUME_TAC o CONJUNCT2)) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `c:num->complex`; `om:num->(mgte_lb->mgte_lb)->bool`] THEN
  CONJ_TAC THENL [USE_THEN "omr" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The diamond correspondence over C on a combination of differentials with  *)
(* constant coefficients.                                                    *)
(* ------------------------------------------------------------------------- *)

let X1_DIAMOND_DIFFERENTIAL_CORRESPONDENCE_COMPLEX_SUM = prove
 (`!M d n (c:num->complex) (w:num->mgte_om).
        ~(M = 0) /\
        (!i. i < n
             ==> w i IN group_carrier
                   (FST(kahler_module
                         (complex_ring,x1_function_field_bar complex_ring Cx M)
                         (laurent_const complex_ring))))
        ==> (!i. i < n
                 ==> curve_differential_correspondence
                      (complex_ring,x1_function_field_bar complex_ring Cx M,
                       x1_function_field_bar complex_ring Cx M)
                      (laurent_const complex_ring) (laurent_const complex_ring)
                      (diamond_aut_bar complex_ring Cx M d) I (w i) IN
                     group_carrier
                      (FST(kahler_module
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring)))) /\
            curve_differential_correspondence
             (complex_ring,x1_function_field_bar complex_ring Cx M,
              x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring) (laurent_const complex_ring)
             (diamond_aut_bar complex_ring Cx M d) I
             (group_sum
               (FST(kahler_module
                     (complex_ring,x1_function_field_bar complex_ring Cx M)
                     (laurent_const complex_ring)))
               {i | i < n}
               (\i. SND(kahler_module
                         (complex_ring,
                          x1_function_field_bar complex_ring Cx M)
                         (laurent_const complex_ring))
                      (laurent_const complex_ring (c i)) (w i))) =
            group_sum
             (FST(kahler_module
                   (complex_ring,x1_function_field_bar complex_ring Cx M)
                   (laurent_const complex_ring)))
             {i | i < n}
             (\i. SND(kahler_module
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring))
                    (laurent_const complex_ring (c i))
                    (curve_differential_correspondence
                      (complex_ring,x1_function_field_bar complex_ring Cx M,
                       x1_function_field_bar complex_ring Cx M)
                      (laurent_const complex_ring) (laurent_const complex_ring)
                      (diamond_aut_bar complex_ring Cx M d) I (w i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC FIELD_COMPLEX_RING THEN
  ASSUME_TAC RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    X1_FUNCTION_FIELD_BAR_JQ_SETTING) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FINITE_OVER_JQ) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_IN_GALOIS_GROUP) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fc = x1_function_field_bar complex_ring Cx M` THEN
  ABBREV_TAC `sc = diamond_aut_bar complex_ring Cx M d` THEN
  ABBREV_TAC
   `km = kahler_module (complex_ring,fc:mgte_lc ring)
           (laurent_const complex_ring)` THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "galc") THEN DISCH_TAC THEN
  STRIP_TAC THEN
  USE_THEN "galc" (STRIP_ASSUME_TAC o REWRITE_RULE[IN_GALOIS_GROUP]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  SUBGOAL_THEN `ring_homomorphism (fc:mgte_lc ring,fc) sc` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism (fc:mgte_lc ring) sc` THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `fc:mgte_lc ring`;
                 `laurent_const complex_ring`] KAHLER_MODULE_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `fc:mgte_lc ring`; `laurent_const complex_ring`;
    `modular_jq complex_ring`] CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cf1") (LABEL_TAC "cf2")) THEN
  ABBREV_TAC
   `dj = kahler_d (complex_ring,fc:mgte_lc ring)
           (laurent_const complex_ring) (modular_jq complex_ring)` THEN
  SUBGOAL_THEN
   `(dj:mgte_om) IN
    group_carrier(FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "dj" THEN EXPAND_TAC "km" THEN
    MATCH_MP_TAC KAHLER_D_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!om:mgte_om.
        om IN group_carrier(FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))
        ==> curve_differential_correspondence (complex_ring,fc,fc)
             (laurent_const complex_ring) (laurent_const complex_ring)
             sc I om =
            SND km
             (inverse sc
               (curve_kahler_coeff (complex_ring,fc)
                 (laurent_const complex_ring) (modular_jq complex_ring) om))
             dj`
  (LABEL_TAC "aut") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `fc:mgte_lc ring`; `laurent_const complex_ring`;
      `modular_jq complex_ring`; `sc:mgte_lc->mgte_lc`; `om:mgte_om`]
     CURVE_DIFFERENTIAL_CORRESPONDENCE_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:mgte_lc. x IN ring_carrier fc ==> inverse sc x IN ring_carrier fc`
  (LABEL_TAC "icar") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `inverse (sc:mgte_lc->mgte_lc) x` o
      MATCH_MP PERMUTES_IN_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:mgte_lc.
        x IN ring_carrier fc /\ y IN ring_carrier fc
        ==> inverse sc (ring_add fc x y) =
            ring_add fc (inverse sc x) (inverse sc y)) /\
    (!x y:mgte_lc.
        x IN ring_carrier fc /\ y IN ring_carrier fc
        ==> inverse sc (ring_mul fc x y) =
            ring_mul fc (inverse sc x) (inverse sc y))`
  (CONJUNCTS_THEN2 (LABEL_TAC "iadd") (LABEL_TAC "imul")) THENL
   [CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`x:mgte_lc`; `y:mgte_lc`] THEN
    STRIP_TAC THENL
     [MP_TAC(ISPECL [`fc:mgte_lc ring`; `fc:mgte_lc ring`;
                     `sc:mgte_lc->mgte_lc`] RING_HOMOMORPHISM_ADD);
      MP_TAC(ISPECL [`fc:mgte_lc ring`; `fc:mgte_lc ring`;
                     `sc:mgte_lc->mgte_lc`] RING_HOMOMORPHISM_MUL)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`inverse (sc:mgte_lc->mgte_lc) x`;
      `inverse (sc:mgte_lc->mgte_lc) y`]) THEN
    (ANTS_TAC THENL
      [CONJ_TAC THEN USE_THEN "icar" MATCH_MP_TAC THEN
       FIRST_ASSUM ACCEPT_TAC;
       ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `inverse (sc:mgte_lc->mgte_lc)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. inverse (sc:mgte_lc->mgte_lc) (laurent_const complex_ring a) =
        laurent_const complex_ring a`
  (LABEL_TAC "icon") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `(sc:mgte_lc->mgte_lc) (laurent_const complex_ring a) =
      laurent_const complex_ring a`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      DISCH_THEN(MP_TAC o AP_TERM `inverse (sc:mgte_lc->mgte_lc)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fc:mgte_lc ring`;
    `FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))`;
    `SND(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))`] MODULE_SMUL) THEN
  MP_TAC(ISPECL
   [`fc:mgte_lc ring`;
    `FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))`;
    `SND(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))`] MODULE_ADD_SMUL) THEN
  MP_TAC(ISPECL
   [`fc:mgte_lc ring`;
    `FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))`;
    `SND(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))`] MODULE_MUL_SMUL) THEN
  MP_TAC(ISPECL
   [`fc:mgte_lc ring`;
    `FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))`;
    `SND(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))`]
   MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "mmul") THEN DISCH_THEN(LABEL_TAC "madd") THEN
  DISCH_THEN(LABEL_TAC "msmul") THEN
  SUBGOAL_THEN
   `!x y:mgte_om.
        x IN group_carrier
              (FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))) /\
        y IN group_carrier(FST km)
        ==> curve_kahler_coeff (complex_ring,fc)
              (laurent_const complex_ring) (modular_jq complex_ring)
              (group_mul (FST km) x y) =
            ring_add fc
             (curve_kahler_coeff (complex_ring,fc)
               (laurent_const complex_ring) (modular_jq complex_ring) x)
             (curve_kahler_coeff (complex_ring,fc)
               (laurent_const complex_ring) (modular_jq complex_ring) y)`
  (LABEL_TAC "cadd") THENL
   [MAP_EVERY X_GEN_TAC [`x:mgte_om`; `y:mgte_om`] THEN STRIP_TAC THEN
    USE_THEN "cf1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(x:mgte_om) IN
        group_carrier(FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`))
      THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(y:mgte_om) IN
        group_carrier
         (FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`))) THEN
    ABBREV_TAC
     `a = curve_kahler_coeff (complex_ring,fc:mgte_lc ring)
            (laurent_const complex_ring) (modular_jq complex_ring)
            (x:mgte_om)` THEN
    ABBREV_TAC
     `b = curve_kahler_coeff (complex_ring,fc:mgte_lc ring)
            (laurent_const complex_ring) (modular_jq complex_ring)
            (y:mgte_om)` THEN
    SUBGOAL_THEN
     `group_mul (FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))
        (x:mgte_om) y =
      SND km (ring_add fc a b) dj`
    SUBST1_TAC THENL
     [UNDISCH_THEN
       `SND (km:mgte_om group#(mgte_lc->mgte_om->mgte_om)) a dj =
        (x:mgte_om)` (SUBST1_TAC o SYM) THEN
      UNDISCH_THEN
       `SND (km:mgte_om group#(mgte_lc->mgte_om->mgte_om)) b dj =
        (y:mgte_om)` (SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "madd" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cf2" MATCH_MP_TAC THEN MATCH_MP_TAC RING_ADD THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:mgte_lc) (x:mgte_om).
        a IN ring_carrier fc /\
        x IN group_carrier(FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))
        ==> curve_kahler_coeff (complex_ring,fc)
              (laurent_const complex_ring) (modular_jq complex_ring)
              (SND km a x) =
            ring_mul fc a
             (curve_kahler_coeff (complex_ring,fc)
               (laurent_const complex_ring) (modular_jq complex_ring) x)`
  (LABEL_TAC "cmul") THENL
   [MAP_EVERY X_GEN_TAC [`a:mgte_lc`; `x:mgte_om`] THEN STRIP_TAC THEN
    USE_THEN "cf1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(x:mgte_om) IN
        group_carrier
         (FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`))) THEN
    ABBREV_TAC
     `b = curve_kahler_coeff (complex_ring,fc:mgte_lc ring)
            (laurent_const complex_ring) (modular_jq complex_ring)
            (x:mgte_om)` THEN
    SUBGOAL_THEN
     `SND (km:mgte_om group#(mgte_lc->mgte_om->mgte_om)) (a:mgte_lc)
        (x:mgte_om) =
      SND km (ring_mul fc a b) dj`
    SUBST1_TAC THENL
     [UNDISCH_THEN
       `SND (km:mgte_om group#(mgte_lc->mgte_om->mgte_om)) b dj =
        (x:mgte_om)` (SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "mmul" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cf2" MATCH_MP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:mgte_om.
        x IN group_carrier(FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))
        ==> curve_differential_correspondence (complex_ring,fc,fc)
             (laurent_const complex_ring) (laurent_const complex_ring)
             sc I x IN group_carrier(FST km)`
  (LABEL_TAC "dcar") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "aut" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    USE_THEN "msmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "icar" MATCH_MP_TAC THEN
    USE_THEN "cf1" (fun th -> FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      MATCH_MP th));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:mgte_om.
        x IN group_carrier
              (FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))) /\
        y IN group_carrier(FST km)
        ==> curve_differential_correspondence (complex_ring,fc,fc)
             (laurent_const complex_ring) (laurent_const complex_ring)
             sc I (group_mul (FST km) x y) =
            group_mul (FST km)
             (curve_differential_correspondence (complex_ring,fc,fc)
               (laurent_const complex_ring) (laurent_const complex_ring)
               sc I x)
             (curve_differential_correspondence (complex_ring,fc,fc)
               (laurent_const complex_ring) (laurent_const complex_ring)
               sc I y)`
  (LABEL_TAC "dadd") THENL
   [MAP_EVERY X_GEN_TAC [`x:mgte_om`; `y:mgte_om`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))
        (x:mgte_om) y IN group_carrier (FST km)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    USE_THEN "aut" (fun th -> REWRITE_TAC(map (fun t ->
      MATCH_MP th (ASSUME t))
     [`(x:mgte_om) IN
       group_carrier(FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`;
      `(y:mgte_om) IN
       group_carrier(FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`;
      `group_mul (FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))
         (x:mgte_om) y IN group_carrier (FST km)`])) THEN
    USE_THEN "cf1" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
         `(x:mgte_om) IN
          group_carrier(FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`))
        THEN
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
         `(y:mgte_om) IN
          group_carrier
           (FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`))) THEN
    USE_THEN "cadd" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(x:mgte_om) IN
         group_carrier(FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`)
      (ASSUME `(y:mgte_om) IN
         group_carrier
          (FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`))]) THEN
    ABBREV_TAC
     `a = curve_kahler_coeff (complex_ring,fc:mgte_lc ring)
            (laurent_const complex_ring) (modular_jq complex_ring)
            (x:mgte_om)` THEN
    ABBREV_TAC
     `b = curve_kahler_coeff (complex_ring,fc:mgte_lc ring)
            (laurent_const complex_ring) (modular_jq complex_ring)
            (y:mgte_om)` THEN
    USE_THEN "iadd" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(a:mgte_lc) IN ring_carrier fc`)
      (ASSUME `(b:mgte_lc) IN ring_carrier fc`))]) THEN
    USE_THEN "madd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN USE_THEN "icar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:complex) (x:mgte_om).
        x IN group_carrier(FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))
        ==> curve_differential_correspondence (complex_ring,fc,fc)
             (laurent_const complex_ring) (laurent_const complex_ring)
             sc I (SND km (laurent_const complex_ring a) x) =
            SND km (laurent_const complex_ring a)
             (curve_differential_correspondence (complex_ring,fc,fc)
               (laurent_const complex_ring) (laurent_const complex_ring)
               sc I x)`
  (LABEL_TAC "dsm") THENL
   [MAP_EVERY X_GEN_TAC [`a:complex`; `x:mgte_om`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `laurent_const complex_ring a IN ring_carrier (fc:mgte_lc ring)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `complex_ring` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `SND (km:mgte_om group#(mgte_lc->mgte_om->mgte_om))
        (laurent_const complex_ring a) (x:mgte_om) IN
      group_carrier (FST km)`
    ASSUME_TAC THENL
     [USE_THEN "msmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "aut" (fun th -> REWRITE_TAC(map (fun t ->
      MATCH_MP th (ASSUME t))
     [`(x:mgte_om) IN
       group_carrier(FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`;
      `SND (km:mgte_om group#(mgte_lc->mgte_om->mgte_om))
         (laurent_const complex_ring a) (x:mgte_om) IN
       group_carrier (FST km)`])) THEN
    USE_THEN "cf1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(x:mgte_om) IN
        group_carrier
         (FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`))) THEN
    USE_THEN "cmul" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `laurent_const complex_ring a IN
               ring_carrier (fc:mgte_lc ring)`)
      (ASSUME `(x:mgte_om) IN
         group_carrier
          (FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om)))`))]) THEN
    ABBREV_TAC
     `b = curve_kahler_coeff (complex_ring,fc:mgte_lc ring)
            (laurent_const complex_ring) (modular_jq complex_ring)
            (x:mgte_om)` THEN
    USE_THEN "imul" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `laurent_const complex_ring a IN
               ring_carrier (fc:mgte_lc ring)`)
      (ASSUME `(b:mgte_lc) IN ring_carrier fc`))]) THEN
    USE_THEN "icon" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "mmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "icar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "dcar" MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))`;
    `FST(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))`;
    `curve_differential_correspondence (complex_ring,fc:mgte_lc ring,fc)
       (laurent_const complex_ring) (laurent_const complex_ring)
       (sc:mgte_lc->mgte_lc) I`;
    `{i:num | i < n}`;
    `\i:num. SND(km:mgte_om group#(mgte_lc->mgte_om->mgte_om))
               (laurent_const complex_ring (c i)) ((w:num->mgte_om) i)`]
   GROUP_HOMOMORPHISM_GROUP_SUM_FINITE_ABELIAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; GROUP_HOMOMORPHISM;
                    SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "msmul" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `complex_ring` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  USE_THEN "dsm" MATCH_MP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations are removed and the interface is restored.         *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "mgte_lb";;
remove_type_abbrev "mgte_lc";;
remove_type_abbrev "mgte_om";;
the_interface := mg_tie_diffdiamondc_saved_interface;;
type_invention_error := mg_tie_diffdiamondc_saved_tie;;
