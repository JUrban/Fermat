(* ========================================================================= *)
(* A differential of X_1(M) whose q-expansion is a cusp form of weight two   *)
(* is regular.                                                               *)
(*                                                                           *)
(* Let fl be a subfield of the Laurent series over a field l that contains   *)
(* the constants and J (the series of the j-invariant), sg a complex         *)
(* embedding of l, f a cusp form of weight 2 on a set G of matrices that     *)
(* contains Gamma(n) and the translation, and y in fl with y * theta(J)      *)
(* carried by sg to the q-expansion of f. At a place w of fl where J has a   *)
(* pole, 1 - ord_w(J) <= ord_w(y): the series y^(2n) J^(n+1) (J - 1728)^n    *)
(* is integral over l[1/J] (the proof of the theorem for the field of        *)
(* X_0(n), ONE_SUB_ORD_LE_ORD_OF_COEFFMAP_MUL_THETAL_EQ_QEXPANSION of        *)
(* FLT/modcurve_thetaordbound.ml, which uses the field only through these    *)
(* properties). At the other places y^6 J^4 (J - 1728)^3 is integral over    *)
(* l[J]. Hence y dJ is a regular differential of the function field of       *)
(* X_1(M).                                                                   *)
(*                                                                           *)
(*   ONE_SUB_ORD_LE_ORD_OF_COEFFMAP_MUL_THETAL_EQ_QEXP_OF_GAMMA_LE           *)
(*   MEM_REGULAR_DIFFERENTIALS_X1_BAR_OF_COEFFMAP_DIFF_QEXP                  *)
(* ========================================================================= *)

let mg_diff_regular_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_diff_cjint.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_integraldescent.ml";;
type_invention_error := false;;
needs "FLT/curvefinitefield.ml";;
type_invention_error := false;;
needs "FLT/curveconstlspace.ml";;
type_invention_error := false;;
needs "FLT/curveconstfibre.ml";;
type_invention_error := false;;
needs "FLT/curveconstgenus.ml";;
type_invention_error := false;;
needs "FLT/curveconstdescent.ml";;
type_invention_error := false;;
needs "FLT/curvefrobfixed.ml";;
type_invention_error := false;;
needs "FLT/curvefrobendo.ml";;
type_invention_error := false;;
needs "FLT/curvepic0finite.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := true;;

let mg_diff_regular_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgd_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mgd_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The order of y at a pole of J.                                            *)
(* ------------------------------------------------------------------------- *)

let ONE_SUB_ORD_LE_ORD_OF_COEFFMAP_MUL_THETAL_EQ_QEXP_OF_GAMMA_LE = prove
 (`!(l:B ring) (fl:mgd_lb ring) (sg:B->complex) n G (f:complex->complex)
    y w.
     field l /\ ring_homomorphism(l,complex_ring) sg /\
     subfield_generated (laurent_field l) (ring_carrier fl) = fl /\
     field_extension (l,fl) (laurent_const l) /\
     modular_jq l IN ring_carrier fl /\
     ~(n = 0) /\ cusp_form 2 G f /\ principal_congruence_subgroup n SUBSET G /\
         sl2_t IN G /\
     y IN ring_carrier fl /\ ~(y = ring_0 fl) /\
     (!i:int. laurent_coeff complex_ring i
               (laurent_coeffmap (l,complex_ring) sg
                 (ring_mul (laurent_field l) y
                   (laurent_theta l (modular_jq l)))) =
              if &0 <= i then qcoefficient (&1) f (num_of_int i) else Cx(&0))
                  /\
     curve_place (l,fl) (laurent_const l) w /\
     curve_ord fl w (modular_jq l) < &0
     ==> &1 - curve_ord fl w (modular_jq l) <= curve_ord fl w y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subfield_generated (laurent_field l) (ring_carrier fl) =
    (fl:mgd_lb ring)`
  (LABEL_TAC "sub") THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0((fl:mgd_lb ring)) =
    ring_0(laurent_field l) /\
    ring_add(fl) = ring_add(laurent_field l) /\
    ring_mul(fl) = ring_mul(laurent_field l) /\
    ring_sub(fl) = ring_sub(laurent_field l) /\
    ring_pow(fl) = ring_pow(laurent_field l)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [USE_THEN "sub" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC([RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED] @
                tl(CONJUNCTS SUBFIELD_GENERATED));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field (l:B ring)) /\
    field((fl:mgd_lb ring)) /\
    ring_carrier(fl) SUBSET
    ring_carrier(laurent_field l) /\
    (!a. a IN ring_carrier l
         ==> laurent_const l a IN
             ring_carrier(fl))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "field_extension" with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "sub" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier((fl:mgd_lb ring)) /\
           y IN ring_carrier(fl)
           ==> ring_sub (laurent_field l) x y IN
               ring_carrier(fl) /\
               ring_mul (laurent_field l) x y IN
               ring_carrier(fl)) /\
    (!x k. x IN ring_carrier(fl)
           ==> ring_pow (laurent_field l) x k IN
               ring_carrier(fl))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o
      check (fun th -> is_conj(concl th) &&
                       is_eq(fst(dest_conj(concl th))))) THEN
    SIMP_TAC[RING_SUB; RING_MUL; RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC `c = laurent_const l (ring_of_num l 1728:B)` THEN
  SUBGOAL_THEN
   `(c:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier((fl:mgd_lb ring)) /\
    curve_ord (fl) w c = &0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM];
      MATCH_MP_TAC CURVE_ORD_CONST THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(modular_jq l = ring_0(laurent_field (l:B ring))) /\
    ~(ring_sub (laurent_field l) (modular_jq l) c = ring_0(laurent_field l))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC
       `curve_ord ((fl:mgd_lb ring)) w
                  (modular_jq l) < &0` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(fl:mgd_lb ring)`;
                     `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        CURVE_ORD_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
      SUBGOAL_THEN `modular_jq (l:B ring) = c` SUBST_ALL_TAC THENL
       [MP_TAC(ISPECL [`laurent_field (l:B ring)`; `modular_jq (l:B ring)`;
                       `c:((1->num)->B)#((1->num)->B)->bool`]
          RING_SUB_EQ_0) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
        ASM_SMT_TAC[INT_LT_REFL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord ((fl:mgd_lb ring)) w
      (ring_sub (laurent_field l) (modular_jq l) c) <=
    curve_ord (fl) w (modular_jq l)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `c = ring_0 (laurent_field (l:B ring))` THENL
     [SUBGOAL_THEN `modular_jq (l:B ring) IN ring_carrier(laurent_field l)`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_RZERO; INT_LE_REFL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(fl:mgd_lb ring)`;
                   `laurent_const (l:B ring)`;
                   `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                   `ring_sub (laurent_field l) (modular_jq l)
                      (c:((1->num)->B)#((1->num)->B)->bool)`;
                   `c:((1->num)->B)#((1->num)->B)->bool`] CURVE_ORD_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_add (laurent_field l) (ring_sub (laurent_field l) (modular_jq l) c)
        c = modular_jq (l:B ring)`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC(RING_RULE `!(r:A ring) x y.
         ring_add r (ring_sub r x y) y = x`) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `curve_ord ((fl:mgd_lb ring)) w
                (modular_jq l) < &0` THEN
    REWRITE_TAC[INT_MIN] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv ((fl:mgd_lb ring)) (modular_jq l) =
    ring_inv (laurent_field l) (modular_jq l)`
  ASSUME_TAC THENL
   [USE_THEN "sub" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
    USE_THEN "sub" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (laurent_field l) (modular_jq l) IN
    ring_carrier((fl:mgd_lb ring)) /\
    &0 <= curve_ord (fl) w
            (ring_inv (laurent_field l) (modular_jq l))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_INV] THEN
    MP_TAC(ISPECL [`l:B ring`; `(fl:mgd_lb ring)`;
                   `laurent_const (l:B ring)`;
                   `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                   `modular_jq (l:B ring)`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `curve_ord ((fl:mgd_lb ring)) w
                (modular_jq l) < &0` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field l,laurent_field complex_ring)
      (laurent_coeffmap (l,complex_ring) (sg:B->complex))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (l,complex_ring) (sg:B->complex) (modular_jq l) =
    modular_jq complex_ring`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field l) /\
    modular_jq l IN ring_carrier(laurent_field (l:B ring)) /\
    c IN ring_carrier(laurent_field l)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `u = ring_mul (laurent_field l)
          (ring_mul (laurent_field l) (ring_pow (laurent_field l) y (2 * n))
            (ring_pow (laurent_field l) (modular_jq l) (n + 1)))
          (ring_pow (laurent_field (l:B ring))
            (ring_sub (laurent_field l) (modular_jq l) c) n)` THEN
  SUBGOAL_THEN
   `(u:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier((fl:mgd_lb ring))`
  ASSUME_TAC THENL [EXPAND_TAC "u" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(laurent_field l)
        ==> laurent_coeffmap (l,complex_ring) (sg:B->complex) x IN
            ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism(laurent_field l,laurent_field complex_ring)
        (laurent_coeffmap (l,complex_ring) (sg:B->complex))` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field (l:B ring)`; `laurent_field complex_ring`;
                 `laurent_coeffmap (l,complex_ring) (sg:B->complex)`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`laurent_field (l:B ring)`; `laurent_field complex_ring`;
                 `laurent_coeffmap (l,complex_ring) (sg:B->complex)`]
    RING_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`laurent_field (l:B ring)`; `laurent_field complex_ring`;
                 `laurent_coeffmap (l,complex_ring) (sg:B->complex)`]
    RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(LABEL_TAC "hom" o REWRITE_RULE[IMP_CONJ])) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (l,complex_ring) (sg:B->complex)
      (ring_mul (laurent_field l) y (laurent_theta l (modular_jq l))) =
    ring_mul (laurent_field complex_ring)
      (laurent_coeffmap (l,complex_ring) sg y)
      (laurent_theta complex_ring (modular_jq complex_ring))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[LAURENT_THETA] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `complex_ring`; `sg:B->complex`;
                   `modular_jq (l:B ring)`] LAURENT_THETA_COEFFMAP_COMM) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (l,complex_ring) (sg:B->complex) c =
    laurent_const complex_ring (Cx(&1728))`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    MP_TAC(ISPECL [`l:B ring`; `complex_ring`; `sg:B->complex`;
                   `ring_of_num l 1728:B`] LAURENT_COEFFMAP_CONST) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FIELD_COMPLEX_RING; RING_OF_NUM] THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `complex_ring`; `sg:B->complex`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; COMPLEX_RING_OF_NUM]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_element
     (subring_generated (laurent_field l)
       (ring_inv (laurent_field l) (modular_jq l) INSERT
        IMAGE (laurent_const l) (ring_carrier l)),
      laurent_field (l:B ring)) I
     (u:((1->num)->B)#((1->num)->B)->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(u:((1->num)->B)#((1->num)->B)->bool) IN
                  ring_carrier(laurent_field l)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `complex_ring`; `sg:B->complex`;
                   `ring_inv (laurent_field l) (modular_jq (l:B ring))`;
                   `u:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_COEFFMAP_INTEGRAL_ADJOIN) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_INV] THEN
    MP_TAC(ISPECL [`laurent_field (l:B ring)`; `laurent_field complex_ring`;
                   `laurent_coeffmap (l,complex_ring) (sg:B->complex)`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`n:num`; `G:mat2->bool`; `f:complex->complex`;
                   `laurent_coeffmap (l,complex_ring) (sg:B->complex) y`]
      ISINTEGRAL_ADJOIN_JQ_INV_OF_MUL_THETAL_EQ_QEXP_OF_GAMMA_LE) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= curve_ord ((fl:mgd_lb ring)) w
            (u:((1->num)->B)#((1->num)->B)->bool)`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`l:B ring`; `(fl:mgd_lb ring)`;
      `laurent_const (l:B ring)`;
      `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `ring_inv (laurent_field l) (modular_jq (l:B ring))`]
     CURVE_ORD_NONNEG_INTEGRAL_ADJOIN) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `laurent_field (l:B ring)`; `laurent_const (l:B ring)`;
      `ring_carrier((fl:mgd_lb ring))`;
      `ring_inv (laurent_field l) (modular_jq (l:B ring))`;
      `u:((1->num)->B)#((1->num)->B)->bool`]
     INTEGRAL_ELEMENT_ADJOIN_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "sub" (SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
        ASM SET_TAC[]];
      USE_THEN "sub" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(fl:mgd_lb ring)`;
                 `laurent_const (l:B ring)`;
                 `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`l:B ring`; `(fl:mgd_lb ring)`;
                 `laurent_const (l:B ring)`;
                 `w:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    CURVE_ORD_POW) THEN
  MP_TAC(ISPEC `(fl:mgd_lb ring)` FIELD_MUL_EQ_0) THEN
  MP_TAC(ISPEC `(fl:mgd_lb ring)` FIELD_POW_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC
   `&0 <= curve_ord ((fl:mgd_lb ring)) w
            (u:((1->num)->B)#((1->num)->B)->bool)` THEN
  EXPAND_TAC "u" THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`&n:int`;
    `curve_ord ((fl:mgd_lb ring)) w
       (ring_sub (laurent_field l) (modular_jq l) c)`;
    `curve_ord ((fl:mgd_lb ring)) w (modular_jq l)`]
   INT_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[INT_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&(2 * n):int`;
    `curve_ord ((fl:mgd_lb ring)) w y`;
    `--(curve_ord ((fl:mgd_lb ring)) w
         (modular_jq l))`]
   INT_LE_LMUL) THEN
  REWRITE_TAC[INT_POS] THEN
  UNDISCH_TAC
   `curve_ord ((fl:mgd_lb ring)) w
      (modular_jq l) < &0` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the q-expansion series of a function.                 *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_EMBED_QCOEFF = prove
 (`!(f:complex->complex) i.
     laurent_coeff complex_ring i
       (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))) =
     if &0 <= i then qcoefficient (&1) f (num_of_int i) else Cx(&0)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[FIELD_COMPLEX_RING; LAURENT_COEFF_EMBED; COEFF; POWSER_RING;
           IN_ELIM_THM; SUBSET_UNIV; ring_powerseries; COMPLEX_RING_CLAUSES;
           IN_UNIV; INFINITE; FINITE_MONOMIAL_VARS_1]);;

(* ------------------------------------------------------------------------- *)
(* Integrality over C[a] of the image under a complex embedding gives a      *)
(* nonnegative order at every place where a is integral.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_NONNEG_OF_COEFFMAP_INTEGRAL_ADJOIN = prove
 (`!(l:B ring) (fl:mgd_lb ring) (sg:B->complex) w a u.
     field l /\ ring_homomorphism(l,complex_ring) sg /\
     subfield_generated (laurent_field l) (ring_carrier fl) = fl /\
     field_extension (l,fl) (laurent_const l) /\
     curve_place (l,fl) (laurent_const l) w /\
     a IN ring_carrier fl /\ &0 <= curve_ord fl w a /\
     u IN ring_carrier fl /\
     integral_element
      (subring_generated (laurent_field complex_ring)
         (laurent_coeffmap (l,complex_ring) sg a INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
       laurent_field complex_ring) I
      (laurent_coeffmap (l,complex_ring) sg u)
     ==> &0 <= curve_ord fl w u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subfield_generated (laurent_field l) (ring_carrier fl) =
    (fl:mgd_lb ring)`
  (LABEL_TAC "sub") THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field (l:B ring)) /\
    ring_carrier (fl:mgd_lb ring) SUBSET ring_carrier(laurent_field l) /\
    (!c. c IN ring_carrier l ==> laurent_const l c IN ring_carrier fl)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD] THEN CONJ_TAC THENL
     [USE_THEN "sub" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`l:B ring`; `fl:mgd_lb ring`; `laurent_const (l:B ring)`;
    `w:mgd_lb->bool`; `a:mgd_lb`] CURVE_ORD_NONNEG_INTEGRAL_ADJOIN) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `laurent_field (l:B ring)`; `laurent_const (l:B ring)`;
    `ring_carrier(fl:mgd_lb ring)`; `a:mgd_lb`; `u:mgd_lb`]
   INTEGRAL_ELEMENT_ADJOIN_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sub" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ASM SET_TAC[];
    MATCH_MP_TAC(ISPECL
     [`l:B ring`; `complex_ring`; `sg:B->complex`; `a:mgd_lb`; `u:mgd_lb`]
     LAURENT_COEFFMAP_INTEGRAL_ADJOIN) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The differential y dJ has nonnegative order at every place: at the poles  *)
(* of J by the bound above, at the other places because y^6 J^4 (J - 1728)^3 *)
(* is integral over l[J].                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_DIFF_SMUL_D_JQ_NONNEG = prove
 (`!(l:B ring) (fl:mgd_lb ring) (sg:B->complex) n G (f:complex->complex)
    y w.
     field l /\ ring_char l = 0 /\ ring_homomorphism(l,complex_ring) sg /\
     subfield_generated (laurent_field l) (ring_carrier fl) = fl /\
     field_extension (l,fl) (laurent_const l) /\
     modular_jq l IN ring_carrier fl /\
     finite_extension
      (subfield_generated fl
         (modular_jq l INSERT IMAGE (laurent_const l) (ring_carrier l)),
       fl) I /\
     ~(n = 0) /\ cusp_form 2 G f /\ principal_congruence_subgroup n SUBSET G /\
         sl2_t IN G /\
     y IN ring_carrier fl /\
     (!i:int. laurent_coeff complex_ring i
               (laurent_coeffmap (l,complex_ring) sg
                 (ring_mul (laurent_field l) y
                   (laurent_theta l (modular_jq l)))) =
              if &0 <= i then qcoefficient (&1) f (num_of_int i) else Cx(&0))
                  /\
     curve_place (l,fl) (laurent_const l) w
     ==> &0 <= curve_ord fl w
                (curve_kahler_coeff (l,fl) (laurent_const l)
                   (curve_uniformizer fl w)
                   (SND(kahler_module (l,fl) (laurent_const l)) y
                      (kahler_d (l,fl) (laurent_const l) (modular_jq l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subfield_generated (laurent_field l) (ring_carrier fl) =
    (fl:mgd_lb ring)`
  (LABEL_TAC "sub") THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field (l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  SUBGOAL_THEN
   `kahler_d (l:B ring,fl:mgd_lb ring) (laurent_const l) (modular_jq l) IN
    group_carrier(FST(kahler_module (l,fl) (laurent_const l)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `y = ring_0 (fl:mgd_lb ring)` THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `fl:mgd_lb ring`; `laurent_const (l:B ring)`;
      `modular_jq (l:B ring)`; `w:mgd_lb->bool`] CURVE_ORD_DIFF_ZERO) THEN
    ASM_SIMP_TAC[KAHLER_MODULE_SMUL_0] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC `curve_ord (fl:mgd_lb ring) w (modular_jq l) < &0` THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `fl:mgd_lb ring`; `sg:B->complex`; `n:num`; `G:mat2->bool`;
      `f:complex->complex`; `y:mgd_lb`; `w:mgd_lb->bool`]
     ONE_SUB_ORD_LE_ORD_OF_COEFFMAP_MUL_THETAL_EQ_QEXP_OF_GAMMA_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(curve_ord (fl:mgd_lb ring) w (modular_jq l) = &0)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `curve_ord (fl:mgd_lb ring) w (modular_jq l) < &0` THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_ord fl w
       (curve_kahler_coeff (l,fl) (laurent_const l) (curve_uniformizer fl w)
         (kahler_d (l:B ring,fl:mgd_lb ring) (laurent_const l)
                   (modular_jq l))) =
      curve_ord fl w (modular_jq l) - &1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_ORD_DIFF_D_EQ_CHAR0 THEN
      EXISTS_TAC `modular_jq (l:B ring)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(kahler_d (l:B ring,fl:mgd_lb ring) (laurent_const l) (modular_jq l) =
        group_id(FST(kahler_module (l,fl) (laurent_const l))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_KAHLER_D_NONZERO_CHAR0 THEN
      MAP_EVERY EXISTS_TAC [`modular_jq (l:B ring)`; `w:mgd_lb->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `fl:mgd_lb ring`; `laurent_const (l:B ring)`;
      `modular_jq (l:B ring)`; `w:mgd_lb->bool`; `y:mgd_lb`;
      `kahler_d (l:B ring,fl:mgd_lb ring) (laurent_const l) (modular_jq l)`]
     CURVE_ORD_DIFF_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `&1 - curve_ord (fl:mgd_lb ring) w (modular_jq l) <= curve_ord fl w y`
    THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field (l:B ring)) /\
    ring_carrier (fl:mgd_lb ring) SUBSET ring_carrier(laurent_field l) /\
    (!c. c IN ring_carrier l ==> laurent_const l c IN ring_carrier fl)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD] THEN CONJ_TAC THENL
     [USE_THEN "sub" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:mgd_lb) IN ring_carrier(laurent_field l) /\
    modular_jq l IN ring_carrier(laurent_field (l:B ring)) /\
    laurent_const l (ring_of_num l 1728) IN ring_carrier(laurent_field l) /\
    laurent_const l (ring_of_num l 1728) IN ring_carrier (fl:mgd_lb ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_J_DIFFERENTIAL_REGULAR THEN
  EXISTS_TAC `modular_jq (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_ORD_NONNEG_OF_COEFFMAP_INTEGRAL_ADJOIN THEN
  MAP_EVERY EXISTS_TAC
   [`l:B ring`; `sg:B->complex`; `modular_jq (l:B ring)`] THEN
  ASM_REWRITE_TAC[GSYM INT_NOT_LT] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (fl:mgd_lb ring) = ring_mul (laurent_field l) /\
    ring_sub fl = ring_sub (laurent_field l) /\
    ring_pow fl = ring_pow (laurent_field l)`
  (fun th -> REWRITE_TAC[th]) THENL
   [USE_THEN "sub" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC([RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED] @
                tl(CONJUNCTS SUBFIELD_GENERATED));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `complex_ring`; `sg:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (l,complex_ring) (sg:B->complex) y IN
    ring_carrier(laurent_field complex_ring) /\
    laurent_coeffmap (l,complex_ring) sg (modular_jq l) =
    modular_jq complex_ring /\
    laurent_coeffmap (l,complex_ring) sg
      (laurent_const l (ring_of_num l 1728)) =
    laurent_const complex_ring (Cx(&1728)) /\
    laurent_coeffmap (l,complex_ring) sg
      (ring_mul (laurent_field l) y (laurent_theta l (modular_jq l))) =
    ring_mul (laurent_field complex_ring)
      (laurent_coeffmap (l,complex_ring) sg y)
      (laurent_theta complex_ring (modular_jq complex_ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `laurent_field (l:B ring)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING];
      ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_COMPLEX_RING;
                   RING_OF_NUM] THEN
      AP_TERM_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `complex_ring`; `sg:B->complex`]
        RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; COMPLEX_RING_OF_NUM]);
      MP_TAC(ISPECL
       [`y:mgd_lb`; `laurent_theta l (modular_jq (l:B ring))`]
       (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
         `ring_homomorphism (laurent_field l,laurent_field complex_ring)
            (laurent_coeffmap (l,complex_ring) (sg:B->complex))`))) THEN
      ASM_SIMP_TAC[LAURENT_THETA] THEN DISCH_THEN SUBST1_TAC THEN
      AP_TERM_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `complex_ring`; `sg:B->complex`;
                     `modular_jq (l:B ring)`] LAURENT_THETA_COEFFMAP_COMM) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING; MODULAR_JQ_COEFFMAP] THEN
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  MP_TAC(ASSUME
   `ring_homomorphism (laurent_field l,laurent_field complex_ring)
      (laurent_coeffmap (l,complex_ring) (sg:B->complex))`) THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_SUB th;
                 RING_MUL; RING_POW; RING_SUB]) THEN
  MATCH_MP_TAC ISINTEGRAL_ADJOIN_JQ_OF_MUL_THETAL_EQ_QEXP_OF_FINITE_INDEX THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `G:mat2->bool`; `f:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM((fun th ->
      GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV) [SYM th]) o
    check (fun th ->
      is_eq(concl th) && free_in `laurent_theta complex_ring` (concl th)))
  THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A differential of the function field of X_1(M), over an algebraically     *)
(* closed field that is algebraic over the rationals, whose q-expansion is   *)
(* carried by a complex embedding to the q-expansion of a cusp form of       *)
(* weight 2 on Gamma_1(M), is regular.                                       *)
(* ------------------------------------------------------------------------- *)

let MEM_REGULAR_DIFFERENTIALS_X1_BAR_OF_COEFFMAP_DIFF_QEXP = prove
 (`!(k:B ring) (h:real->B) M (io:B->complex) (f:complex->complex) om.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     ring_homomorphism (k,complex_ring) io /\
     cusp_form 2 (congruence_subgroup_1 M) f /\
     om IN group_carrier
            (FST(kahler_module (k,x1_function_field_bar k h M)
                               (laurent_const k))) /\
     laurent_coeffmap (k,complex_ring) io
       (modular_diff_qexp k (x1_function_field_bar k h M) om) =
     laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))
     ==> om IN curve_regular_differentials
                (k,x1_function_field_bar k h M) (laurent_const k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_diff_qexp] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_DIFF_QEXP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `subfield_generated (laurent_field k)
      (ring_carrier (x1_function_field_bar k h M)) =
    x1_function_field_bar (k:B ring) h M /\
    modular_jq k IN ring_carrier (x1_function_field_bar k h M) /\
    finite_extension
     (subfield_generated (x1_function_field_bar k h M)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      x1_function_field_bar k h M) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR] THEN
    MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 M`]
           QEXP_FIELD_LAURENT_SUBFIELD) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    IS_CURVE_OVER_X1_FUNCTION_FIELD_BAR) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    ESS_FINITE_TYPE_X1_FUNCTION_FIELD_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[curve_regular_differentials] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `laurent_const (k:B ring)`] CURVE_REGULAR_DIFFS_EQ_CHAR0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`;
    `om:(mgd_lb->mgd_lb)->bool`] CURVE_REGULAR_DIFFS_MEM_CHAR0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`]
   CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `om:(mgd_lb->mgd_lb)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `y = curve_kahler_coeff (k:B ring,x1_function_field_bar k h M)
          (laurent_const k) (modular_jq k) om` THEN
  STRIP_TAC THEN X_GEN_TAC `w:mgd_lb->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
  MATCH_MP_TAC CURVE_ORD_DIFF_SMUL_D_JQ_NONNEG THEN
  MAP_EVERY EXISTS_TAC
   [`io:B->complex`; `M:num`; `congruence_subgroup_1 M`; `f:complex->complex`]
   THEN
  ASM_REWRITE_TAC[GAMMAN_SUBSET_GAMMA1; SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                  LAURENT_COEFF_EMBED_QCOEFF]);;

remove_type_abbrev "mgd_lb";;
remove_type_abbrev "mgd_lc";;
the_interface := mg_diff_regular_saved_interface;;
type_invention_error := mg_diff_regular_saved_tie;;
