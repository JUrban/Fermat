(* ========================================================================= *)
(* The degree laws of the two charts of X_0(N q) over the affine places      *)
(* fixed by the square of Frobenius.                                         *)
(*                                                                           *)
(* In the setting of FLT/mg_x0model_explicit.ml, let y be an affine          *)
(* place of the residue curve X_0(N) over k that is fixed by the square of   *)
(* Frobenius and not supersingular. Then the first chart has the degree law  *)
(* on the new fibre over y and the second chart on the new fibre over        *)
(* Frobenius y (X0NQ_FULL_CHARTS_AFFINE_LAWS): the antecedents of            *)
(* X0NQ_FULL_CHARTS_AFFINE hold with the modular unit u, its partner         *)
(* u' = q^12 / u and coordinates z, z' of both charts                        *)
(* (X0NQ_FULL_CHARTS_AFFINE_WITNESSES).                                      *)
(*                                                                           *)
(* How the proofs go. A function t of the localization of the ring of level  *)
(* N lies in both charts together with t(T^q): the Atkin-Lehner automorphism *)
(* exchanges t and t(T^q), and t(T^q) is a fraction of series with           *)
(* coefficients in v whose denominator has reduction not zero                *)
(* (X0NQ_TUPLE_LOCALIZED_QEXPAND_FST, X0NQ_TUPLE_LOCALIZED_BOTH). At a place *)
(* y that holds j the integral lift t of a uniformizer g at y is regular     *)
(* over y, its first residue is g and its second residue is g(T^q)           *)
(* (X0NQ_FULL_CHARTS_AFFINE_COORDINATE). The order of g(T^q) at Frobenius y  *)
(* is q times the order of g at y, y being fixed by the square of Frobenius, *)
(* so it is positive. The same at Frobenius y gives z' = t'(T^q). The facts  *)
(* on the modular unit are those of FLT/mg_x0model_unit.ml; its residue      *)
(* has order 0 at y and at Frobenius y by the theorem on the order of the    *)
(* residue at the places that are not supersingular.                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_affine_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_unit.ml";;
type_invention_error := false;;
needs "FLT/heckefibregeompic0.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_lambdacoeffred.ml";;
type_invention_error := false;;
needs "FLT/mg_modular_unit_residue.ml";;
type_invention_error := false;;
needs "FLT/mg_x0_integral_lift_jcharts.ml";;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := true;;

let mg_x0model_affine_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A fraction in a regular prolongation: if x b = a with a, b in w and the   *)
(* residue of b not zero, then x lies in w and its residue times the residue *)
(* of b is the residue of a.                                                 *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_FRACTION = prove
 (`!k l (h:A->B) v (fb:C ring) s w r a b x.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        a IN w /\ b IN w /\ ~(r b = ring_0 fb) /\
        x IN ring_carrier l /\ ring_mul l x b = a
        ==> x IN w /\ ring_mul fb (r x) (r b) = r a`,
  let fdiv = prove
   (`!(l:B ring) a b x.
        field l /\ a IN ring_carrier l /\ b IN ring_carrier l /\
        x IN ring_carrier l /\ ~(b = ring_0 l) /\ ring_mul l x b = a
        ==> x = ring_mul l a (ring_inv l b)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th) in
    ASSUME_TAC(el 0 ths) THEN
    LABEL_TAC "WL" (REWRITE_RULE[SUBSET] (el 2 ths)) THEN
    LABEL_TAC "RM" (el 11 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `b:B`]
    CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    ASSUME_TAC(el 2 ths)) THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "WL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN w` ASSUME_TAC THENL
   [SUBGOAL_THEN `x:B = ring_mul l a (ring_inv l b)` SUBST1_TAC THENL
     [MATCH_MP_TAC fdiv THEN ASM_REWRITE_TAC[];
      USE_THEN "RM" (fun th ->
        MP_TAC(MP (SPECL [`a:B`; `ring_inv l (b:B)`] th)
                  (CONJ (ASSUME `(a:B) IN w`)
                        (ASSUME `ring_inv l (b:B) IN w`)))) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "RM" (fun th ->
    MP_TAC(CONJUNCT2(MP (SPECL [`x:B`; `b:B`] th)
      (CONJ (ASSUME `(x:B) IN w`) (ASSUME `(b:B) IN w`))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* A function with positive order at a place is not zero.                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_POS_IMP_NONZERO = prove
 (`!(l:B ring) w x. &0 < curve_ord l w x ==> ~(x = ring_0 l)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL]);;

(* ========================================================================= *)
(* THE FUNCTIONS OF LEVEL N IN THE TWO CHARTS.                               *)
(* ========================================================================= *)

(* The Atkin-Lehner automorphism of level N q maps a function x of level N   *)
(* to x(T^q) (the other half of GEOM_AUT_ATKIN_LEHNER_COMP_LEGS; the half    *)
(* that maps x(T^q) to x is X0NQ_ATKIN_LEHNER_BAR_HECKE_BETA_BAR).           *)
let X0NQ_ATKIN_LEHNER_BAR_LEVEL = prove
 (`!(k0:B ring) (hq:real->B) N q x.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N) /\
        x IN ring_carrier(modular_function_field_bar k0 hq N)
        ==> atkin_lehner_bar k0 hq N q x = laurent_qexpand k0 q x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ATKIN_LEHNER_BAR; ATKIN_LEHNER_INVOLUTION_FULL] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SELECT_RULE) THEN
  W(fun (asl,w) ->
    let st = find_term is_select w in
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; st]
      GEOM_AUT_ATKIN_LEHNER_COMP_LEGS)) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(MP_TAC o SPEC x7b_vx o CONJUNCT1) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar; hecke_alpha_bar;
                  hecke_beta_bar]);;

(* A function t of the localization of the ring of level N (a fraction r / s *)
(* of the ring generated by the constants of v, j and j(q^N), the reduction  *)
(* of s not zero): t(T^q) lies in the field of level N q and in w1, and its  *)
(* first residue is the reduction of t with T^q for T. For r(T^q) and s(T^q) *)
(* have coefficients in v, so they lie in w1 with their reductions as        *)
(* residues, and the reduction of s(T^q) is not zero.                        *)
let X0NQ_TUPLE_LOCALIZED_QEXPAND_FST = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 t.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        ~(q = 0) /\ field k /\ field kr /\ v subring_of k0 /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        t IN modular_localized (k0,k) v red N
        ==> laurent_qexpand k0 q t IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            laurent_qexpand k0 q t IN w1 /\
            iota(r1(laurent_qexpand k0 q t)) =
            laurent_qexpand k q (modular_red_loc_hom (k0,k) v red N t)`,
  let qr = `laurent_qexpand (k0:B ring) q r`
  and qs = `laurent_qexpand (k0:B ring) q s`
  and qt = `laurent_qexpand (k0:B ring) q t`
  and cs = `laurent_coeffmap (k0:B ring,k:A ring) red s`
  and rl =
   `laurent_red_loc (k0:B ring,k:A ring) red (modular_ring k0 v N) t` in
  let r1qt = mk_comb(x7b_vr1,qt) and r1qs = mk_comb(x7b_vr1,qs) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "IH" (el 2 ths) THEN LABEL_TAC "RP" (el 4 ths)) THEN
  SUBGOAL_THEN
   `field(laurent_field (k0:B ring)) /\ field(laurent_field (k:A ring)) /\
    (v:B->bool) SUBSET ring_carrier k0 /\
    modular_ring k0 v N subring_of laurent_field k0 /\
    modular_ring k0 v N SUBSET laurent_integral_coeffs k0 v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD; SUBRING_OF_IMP_SUBSET;
                 MODULAR_RING_SUBSET_INTEGRAL_COEFFS] THEN
    REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_ring k0 v N SUBSET
    ring_carrier(modular_function_field_bar (k0:B ring) hq N)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `1`; `v:B->bool`]
      X0NQ_MODULAR_RING_SUBSET_LEVEL) THEN
    ASM_SIMP_TAC[MULT_CLAUSES; SUBRING_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`;
                 `red:B->A`; x7b_vt] X0NQ_MODULAR_LOCALIZED_IN_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [MODULAR_LOCALIZED]) THEN
  DISCH_THEN(fun th -> LABEL_TAC "TL" th THEN MP_TAC th) THEN
  REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN x7b_vr (X_CHOOSE_THEN x7b_vs STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `r IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
    s IN ring_carrier(modular_function_field_bar k0 hq N) /\
    r IN laurent_integral_coeffs k0 v /\ s IN laurent_integral_coeffs k0 v`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `s IN ring_carrier(laurent_field (k0:B ring))` ASSUME_TAC THENL
   [UNDISCH_TAC `s IN laurent_integral_coeffs (k0:B ring) v` THEN
    REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_vt]
    HECKE_BETA_BAR_IN) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_vs]
    HECKE_BETA_BAR_IN) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_vr]
    HECKE_BETA_BAR_IN) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar; hecke_beta_bar] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `q:num`; x7b_vs]
    LAURENT_QEXPAND_INTEGRAL_COEFFS) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `q:num`; x7b_vr]
    LAURENT_QEXPAND_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC((SPEC qs o GEN x7b_vx o SPEC_ALL)
    X0NQ_TUPLE_RESIDUE_FST_INTEGRAL) THEN
  MP_TAC((SPEC qr o GEN x7b_vx o SPEC_ALL)
    X0NQ_TUPLE_RESIDUE_FST_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `q:num`;
                 x7b_vs] LAURENT_COEFFMAP_INTEGRAL_QEXPAND) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `q:num`;
                 x7b_vr] LAURENT_COEFFMAP_INTEGRAL_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; x7b_vs]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   (mk_neg(mk_eq(mk_comb(`laurent_qexpand (k:A ring) q`,cs),
                 `ring_0(laurent_field (k:A ring))`)))
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
      `laurent_qexpand (k:A ring) q`; cs] RING_MONOMORPHISM_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND;
                   FIELD_IMP_NONTRIVIAL_RING];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "RP" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING rp) in
    LABEL_TAC "R1C" (el 5 ths)) THEN
  MP_TAC(ISPECL [`kr:C ring`; `N:num`] X0_FULL_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   (mk_neg(mk_eq(r1qs,`ring_0(x0_function_field_full (kr:C ring) N)`)))
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "IH" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(
      `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))`,[qt; qs]),
      qr))
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      MODULAR_FUNCTION_FIELD_BAR_FIELD_OPS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[el 2 (CONJUNCTS th)]) THEN
    MP_TAC(ISPECL [`k0:B ring`; `q:num`]
      RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [x7b_vt; x7b_vs] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  USE_THEN "RP" (fun rp ->
    x7c_use (ISPECL (x7_regpro_args rp @ [qr; qs; qt])
      REGULAR_PROLONGATION_FRACTION) STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "R1C" (fun th ->
    MP_TAC(SPEC qt th) THEN MP_TAC(SPEC qs th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   (mk_icomb(mk_icomb(`(IN):Z->(Z->bool)->bool`,mk_comb(x7b_viota,r1qt)),
             `ring_carrier(laurent_field (k:A ring))`))
  ASSUME_TAC THENL
   [USE_THEN "IH" (MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC r1qt) THEN
    ASM_REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MODULAR_RED_LOC_HOM] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                 `modular_ring (k0:B ring) v N`; x7b_vt; x7b_vr; x7b_vs]
    LAURENT_RED_LOC_SPEC) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                 `modular_ring (k0:B ring) v N`; x7b_vt]
    LAURENT_RED_LOC_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  USE_THEN "IH" (MP_TAC o SPECL [r1qt; r1qs] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [rl; cs] o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; mk_comb(`laurent_qexpand (k:A ring) q`,cs)]
   INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_QEXPAND]);;

(* A function t of the localization of the ring of level N in both charts: t *)
(* and t(T^q) lie in w1 and in w2; the first residue of t and the second     *)
(* residue of t(T^q) are the reduction g of t; the second residue of t and   *)
(* the first residue of t(T^q) are g(T^q). For the Atkin-Lehner automorphism *)
(* exchanges t and t(T^q), and the second chart is the first carried over by *)
(* it.                                                                       *)
let X0NQ_TUPLE_LOCALIZED_BOTH = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 t.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N) /\ field k /\ field kr /\
        v subring_of k0 /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        t IN modular_localized (k0,k) v red N
        ==> t IN ring_carrier(modular_function_field_bar k0 hq N) /\
            t IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            t IN w1 /\ t IN w2 /\
            laurent_qexpand k0 q t IN w1 /\ laurent_qexpand k0 q t IN w2 /\
            iota(r1 t) = modular_red_loc_hom (k0,k) v red N t /\
            iota(r2 t) =
            laurent_qexpand k q (modular_red_loc_hom (k0,k) v red N t) /\
            iota(r1(laurent_qexpand k0 q t)) =
            laurent_qexpand k q (modular_red_loc_hom (k0,k) v red N t) /\
            iota(r2(laurent_qexpand k0 q t)) =
            modular_red_loc_hom (k0,k) v red N t`,
  let qt = `laurent_qexpand (k0:B ring) q t` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_LOCALIZED_FST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_LOCALIZED_QEXPAND_FST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`;
                 `red:B->A`; x7b_vt] X0NQ_MODULAR_LOCALIZED_IN_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_vt]
    X0NQ_ATKIN_LEHNER_BAR_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_vt]
    X0NQ_ATKIN_LEHNER_BAR_HECKE_BETA_BAR) THEN
  ASM_REWRITE_TAC[hecke_beta_bar] THEN DISCH_TAC THEN
  MP_TAC(x7c_spec_last qt X0NQ_TUPLE_SND_ATKIN_LEHNER) THEN
  MP_TAC(x7c_spec_last x7b_vt X0NQ_TUPLE_SND_ATKIN_LEHNER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* A COORDINATE OF BOTH CHARTS AT A PLACE WHERE j IS REGULAR.                *)
(* ========================================================================= *)

(* In the setting, at a place y of the residue curve that holds j: a         *)
(* function t of level N in both charts, with t(T^q) in both charts, such    *)
(* that the first residue g of t has order 1 at y, the second residue of t   *)
(* and the first of t(T^q) are g(T^q), the second residue of t(T^q) is g; t  *)
(* is regular at every place of level N q whose first reduction holds j, and *)
(* t(T^q) at every place whose second reduction holds j. (t is the integral  *)
(* lift of a uniformizer at y that is integral over k[j].)                   *)
let X0NQ_FULL_CHARTS_AFFINE_COORDINATE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws y.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        modular_jq k IN y
        ==> ?t g. g IN ring_carrier(x0_function_field k N) /\
                  curve_ord (x0_function_field k N) y g = &1 /\
                  t IN w1 /\ t IN w2 /\
                  laurent_qexpand k0 q t IN w1 /\
                  laurent_qexpand k0 q t IN w2 /\
                  iota(r1 t) = g /\
                  iota(r2 t) = laurent_qexpand k q g /\
                  iota(r1(laurent_qexpand k0 q t)) = laurent_qexpand k q g /\
                  iota(r2(laurent_qexpand k0 q t)) = g /\
                  (!W. curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                       modular_jq k IN place_spec_reduce_fst k0 hq N q sp W
                       ==> t IN W) /\
                  (!W. curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                       modular_jq k IN place_spec_reduce_snd k0 hq N q sp W
                       ==> laurent_qexpand k0 q t IN W)`,
  let rs1 =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_alpha_bar k0 N q x IN W}`
  and rs2 =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_beta_bar k0 N q x IN W}` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 x7c_setting_tac STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; x7b_vy]
    X0_FUNCTION_FIELD_INTEGRAL_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN x7b_vg0 STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `v:B->bool`; `red:B->A`] X0F_INTEGRAL_LIFT_J_CHARTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC x7b_vg0 o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN x7b_vt STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_LOCALIZED_BOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [x7b_vt; x7b_vg0] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC x7b_W THEN STRIP_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k0:B ring`; `hq:real->B`; `N * q`; `v:B->bool`;
      `modular_jbar (k0:B ring) hq`; x7b_vt; x7b_W]
     X0NQ_LEVEL_INTEGRAL_IN_PLACE) THEN
    ASM_REWRITE_TAC[GSYM MODULAR_AFFINEBASE_FIN] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_W]
      X0NQ_FULL_CHARTS_RESTRICT_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`; x7b_vsp; x7b_vsppic; rs1]
     X0NQ_PLACE_SPEC_J_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM place_spec_reduce_fst] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; hecke_alpha_bar] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_W]
      X0NQ_FULL_CHARTS_RESTRICT_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`; x7b_vsp; x7b_vsppic; rs2]
     X0NQ_PLACE_SPEC_J_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM place_spec_reduce_snd] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`;
      `modular_jbar (k0:B ring) hq`; x7b_vt; rs2]
     X0NQ_LEVEL_INTEGRAL_IN_PLACE) THEN
    ASM_REWRITE_TAC[GSYM MODULAR_AFFINEBASE_FIN] THEN
    REWRITE_TAC[IN_ELIM_THM; hecke_beta_bar] THEN SIMP_TAC[]]);;

(* ========================================================================= *)
(* THE DEGREE LAWS OVER AN AFFINE PLACE FIXED BY THE SQUARE OF FROBENIUS.    *)
(* ========================================================================= *)

(* The clause of the setting on the set Ws of supersingular places.          *)
let x7c_ws set =
  el 21 (CONJUNCTS(GEN_REWRITE_RULE I [x0nq_full_charts_setting] set));;

(* An assumption that is the equation naming the variable v.                 *)
let x7c_find_abbrev (v:term) (ttac:thm_tactic) : tactic =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = v then ttac th else NO_TAC);;

(* THE WITNESSES OF X0NQ_FULL_CHARTS_AFFINE: in the setting, at an affine    *)
(* place y of the residue curve that is fixed by the square of Frobenius and *)
(* not in Ws, there are a partner u' of the modular unit and coordinates z,  *)
(* z' with everything that theorem asks: u' = q^12 / u; z = t for the        *)
(* coordinate t of both charts at y; z' = t'(T^q) for the coordinate t' at   *)
(* Frobenius y. The orders of the residues of z and z' at the other place    *)
(* are positive because the order of g(T^q) at a place is q times the order  *)
(* of g at its Frobenius image (CURVE_ORD_LAURENT_QEXPAND_EQ_MUL).           *)
let X0NQ_FULL_CHARTS_AFFINE_WITNESSES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws y.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N y) = y /\
        is_affine_geom_place k N y /\ ~(y IN Ws)
        ==> ?u' z z'.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        field_extension (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W
             ==> curve_place_degree
                  (k0,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) W = 1) /\
        (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
             ==> FINITE {W | curve_place
                               (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) W /\
                             ~(curve_ord
                                (modular_function_field_bar k0 hq (N * q))
                                W f = &0)}) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N y) = y /\
        is_affine_geom_place k N y /\ ~(y IN Ws) /\
        curve_place (k,x0_function_field k N) (laurent_const k)
                    (frob_on_places_geom_level k q N y) /\
        is_affine_geom_place k N (frob_on_places_geom_level k q N y) /\
        ~(frob_on_places_geom_level k q N y IN Ws) /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W
             ==> (place_spec_reduce_snd k0 hq N q sp W =
                  frob_on_places_geom_level k q N y <=>
                  place_spec_reduce_fst k0 hq N q sp W = y)) /\
        (laurent_coeffmap (rational_field,k0) hq
            (modular_unit_series q)) IN w1 /\
        (laurent_coeffmap (rational_field,k0) hq
            (modular_unit_series q)) IN w2 /\
        ~((iota o r1)
           (laurent_coeffmap (rational_field,k0) hq
            (modular_unit_series q)) =
          ring_0(x0_function_field k N)) /\
        curve_ord (x0_function_field k N) y
         ((iota o r1)
           (laurent_coeffmap (rational_field,k0) hq
            (modular_unit_series q))) = &0 /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W /\
             place_spec_reduce_fst k0 hq N q sp W = y
             ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W
                  (laurent_coeffmap (rational_field,k0) hq
            (modular_unit_series q)) = &0) /\
        u' IN w1 /\ u' IN w2 /\
        ~((iota o r2) u' = ring_0(x0_function_field k N)) /\
        curve_ord (x0_function_field k N) (frob_on_places_geom_level k q N y)
                  ((iota o r2) u') = &0 /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W /\
             place_spec_reduce_fst k0 hq N q sp W = y
             ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W u' =
                 &0) /\
        (?c. c IN v /\ ~(ring_inv k0 c IN v) /\
             ring_mul (modular_function_field_bar k0 hq (N * q))
               (laurent_coeffmap (rational_field,k0) hq
            (modular_unit_series q)) u' =
             laurent_const k0 c) /\
        (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
             ==> ?n j.
                  ~(n = 0) /\
                  ring_mul (modular_function_field_bar k0 hq (N * q))
                   (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                   (group_zpow
                     (unit_group(modular_function_field_bar k0 hq (N * q)))
                     (laurent_coeffmap (rational_field,k0) hq
            (modular_unit_series q)) j) IN w2 /\
                  ~((iota o r2)
                     (ring_mul (modular_function_field_bar k0 hq (N * q))
                      (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                      (group_zpow
                        (unit_group(modular_function_field_bar k0 hq (N * q)))
                        (laurent_coeffmap (rational_field,k0) hq
            (modular_unit_series q)) j)) =
                    ring_0(x0_function_field k N))) /\
        (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
             ==> ?n j.
                  ~(n = 0) /\
                  ring_mul (modular_function_field_bar k0 hq (N * q))
                   (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                   (group_zpow
                     (unit_group(modular_function_field_bar k0 hq (N * q)))
                     u' j) IN w1 /\
                  ~((iota o r1)
                     (ring_mul (modular_function_field_bar k0 hq (N * q))
                      (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                      (group_zpow
                        (unit_group(modular_function_field_bar k0 hq (N * q)))
                        u' j)) =
                    ring_0(x0_function_field k N))) /\
        z IN w1 /\ z IN w2 /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W /\
             place_spec_reduce_fst k0 hq N q sp W = y
             ==> z IN W) /\
        curve_ord (x0_function_field k N) y ((iota o r1) z) = &1 /\
        ~((iota o r2) z = ring_0(x0_function_field k N)) /\
        &0 < curve_ord (x0_function_field k N)
                       (frob_on_places_geom_level k q N y)
                       ((iota o r2) z) /\
        z' IN w1 /\ z' IN w2 /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W /\
             place_spec_reduce_fst k0 hq N q sp W = y
             ==> z' IN W) /\
        curve_ord (x0_function_field k N) (frob_on_places_geom_level k q N y)
                  ((iota o r2) z') = &1 /\
        ~((iota o r1) z' = ring_0(x0_function_field k N)) /\
        &0 < curve_ord (x0_function_field k N) y ((iota o r1) z')`,
  let fy = mk_comb(`frob_on_places_geom_level (k:A ring) q N`,x7b_vy) in
  let mk_in a s = mk_icomb(mk_icomb(`(IN):Z->(Z->bool)->bool`,a),s) in
  let nyws = mk_neg(mk_in x7b_vy (mk_var("Ws",mk_fun_ty x7b_pa_ty bool_ty)))
  and nyss = mk_neg(mk_in x7b_vy `ss_places q N (k:A ring)`)
  and nfyss = mk_neg(mk_in fy `ss_places q N (k:A ring)`) in
  let vt' = mk_var("t'",x7b_sb_ty)
  and vg = mk_var("g",x7b_sa_ty) and vg' = mk_var("g'",x7b_sa_ty) in
  let qt' = mk_comb(`laurent_qexpand (k0:B ring) q`,vt') in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SET") STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `u = laurent_coeffmap (rational_field,k0:B ring) hq
          (modular_unit_series q)` THEN
  ABBREV_TAC
   `u' = ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
           (laurent_const k0 (hq(&q pow 12)))
           (ring_inv (modular_function_field_bar k0 hq (N * q)) u)` THEN
  x7c_find_abbrev x7c_vu (fun eu -> x7c_find_abbrev x7c_vu' (fun ev ->
    USE_THEN "SET" (fun set ->
      let hyp = CONJ set (CONJ (SYM eu) (SYM ev)) in
      let b = CONJUNCTS(MATCH_MP X0NQ_MODULAR_UNIT_BASICS hyp)
      and c = CONJUNCTS(REWRITE_RULE[o_THM]
                (MATCH_MP X0NQ_MODULAR_UNIT_COMPENSATION hyp))
      and kk = CONJUNCTS(REWRITE_RULE[o_THM]
                (MATCH_MP X0NQ_FULL_CHARTS_IOTA_KERNEL set))
      and bb = CONJUNCTS(MATCH_MP X0NQ_FULL_CHARTS_BASICS set) in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i b) [0;5;6;7;9;11;12]) THEN
      MAP_EVERY ASSUME_TAC c THEN MAP_EVERY ASSUME_TAC bb THEN
      LABEL_TAC "K1" (el 0 kk) THEN
      ASSUME_TAC(REWRITE_RULE[x7c_ws set] (ASSUME nyws)) THEN
      SUBGOAL_THEN
       `?c. c IN v /\ ~(ring_inv (k0:B ring) c IN v) /\
            ring_mul (modular_function_field_bar k0 hq (N * q)) u u' =
            laurent_const k0 c`
      ASSUME_TAC THENL
       [EXISTS_TAC `(hq:real->B)(&q pow 12)` THEN
        REWRITE_TAC[el 13 b; el 15 b; el 20 b];
        ALL_TAC]))) THEN
  USE_THEN "SET" x7c_setting_tac THEN
  x7c_use (ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`; x7b_vsp; x7b_vsppic; x7b_vy]
   X0NQ_FULL_CHARTS_FROB_FIXED)
   (fun th -> let ths = CONJUNCTS th in
      ASSUME_TAC(el 0 ths) THEN
      ASSUME_TAC(EQ_MP (SYM(el 2 ths))
        (ASSUME `is_affine_geom_place (k:A ring) N y`)) THEN
      ASSUME_TAC(EQ_MP (SYM(AP_TERM `(~)` (el 3 ths))) (ASSUME nyss)) THEN
      LABEL_TAC "FI1" (el 4 ths)) THEN
  USE_THEN "SET" (fun set ->
    ASSUME_TAC(REWRITE_RULE[GSYM(x7c_ws set)] (ASSUME nfyss))) THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [IS_AFFINE_GEOM_PLACE] th))
    with Failure _ -> ALL_TAC) THEN
  x7c_use (ISPEC `k:A ring` ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT)
    ASSUME_TAC THEN
  x7c_use (x7c_spec_last2 x7c_vu x7b_vy
    X0F_MODULAR_UNIT_RESIDUE_FST_ORD_ZERO) ASSUME_TAC THEN
  x7c_use (x7c_spec_last2 x7c_vu fy
    X0F_MODULAR_UNIT_RESIDUE_FST_ORD_ZERO) ASSUME_TAC THEN
  SUBGOAL_THEN
   (mk_neg(mk_eq(mk_comb(x7b_viota,mk_comb(x7b_vr1,x7c_vu)),
                 `ring_0(x0_function_field (k:A ring) N)`)))
  ASSUME_TAC THENL
   [REMOVE_THEN "K1" (MP_TAC o SPEC x7c_vu) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!W. curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         place_spec_reduce_fst k0 hq N q sp W =
         (y:(((1->num)->A)#((1->num)->A)->bool)->bool)
         ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W u =
             &0) /\
    (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         place_spec_reduce_fst k0 hq N q sp W =
         (y:(((1->num)->A)#((1->num)->A)->bool)->bool)
         ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W u' =
             &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC x7b_W THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL X0NQ_MODULAR_UNIT_ORD_OVER_AFFINE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  x7c_use (SPEC_ALL X0NQ_FULL_CHARTS_AFFINE_COORDINATE)
    (X_CHOOSE_THEN x7b_vt (X_CHOOSE_THEN vg STRIP_ASSUME_TAC)) THEN
  x7c_use (x7c_spec_last fy X0NQ_FULL_CHARTS_AFFINE_COORDINATE)
    (X_CHOOSE_THEN vt' (X_CHOOSE_THEN vg' STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `&0 < curve_ord (x0_function_field (k:A ring) N)
                   (frob_on_places_geom_level k q N y)
                   (laurent_qexpand k q g) /\
    &0 < curve_ord (x0_function_field k N) y (laurent_qexpand k q g')`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; x7b_vy; vg']
      CURVE_ORD_LAURENT_QEXPAND_EQ_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; fy; vg]
      CURVE_ORD_LAURENT_QEXPAND_EQ_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(MATCH_MP CURVE_ORD_POS_IMP_NONZERO th)
    with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `(!W. curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         place_spec_reduce_fst k0 hq N q sp W =
         (y:(((1->num)->A)#((1->num)->A)->bool)->bool)
         ==> t IN W) /\
    (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         place_spec_reduce_fst k0 hq N q sp W =
         (y:(((1->num)->A)#((1->num)->A)->bool)->bool)
         ==> laurent_qexpand k0 q t' IN W)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC x7b_W THEN STRIP_TAC THEN
    REMOVE_THEN "FI1" (MP_TAC o SPEC x7b_W) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [x7c_vu'; x7b_vt; qt'] THEN
  REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[]);;

(* THE DEGREE LAWS OVER AN AFFINE PLACE y FIXED BY THE SQUARE OF FROBENIUS   *)
(* AND NOT IN Ws: the first chart has the degree law on the new fibre over   *)
(* y, the second chart on the new fibre over Frobenius y.                    *)
let X0NQ_FULL_CHARTS_AFFINE_LAWS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws y.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N y) = y /\
        is_affine_geom_place k N y /\ ~(y IN Ws)
        ==> (!f. f IN w1 /\ ~((iota o r1) f = ring_0(x0_function_field k N))
                 ==> isum
                      {W | W IN x0nq_fixed_dom_fst k k0 hq N q v red sp
                                 Ws /\
                           place_spec_reduce_fst k0 hq N q sp W =
                           y /\
                           ~(curve_ord
                              (modular_function_field_bar k0 hq (N * q))
                              W f = &0)}
                      (\W. curve_ord
                            (modular_function_field_bar k0 hq (N * q))
                            W f) =
                     curve_ord (x0_function_field k N)
                      (y)
                      ((iota o r1) f)) /\
            (!f. f IN w2 /\ ~((iota o r2) f = ring_0(x0_function_field k N))
                 ==> isum
                      {W | W IN x0nq_fixed_dom_snd k k0 hq N q v red sp
                                 Ws /\
                           place_spec_reduce_snd k0 hq N q sp W =
                           frob_on_places_geom_level k q N y /\
                           ~(curve_ord
                              (modular_function_field_bar k0 hq (N * q))
                              W f = &0)}
                      (\W. curve_ord
                            (modular_function_field_bar k0 hq (N * q))
                            W f) =
                     curve_ord (x0_function_field k N)
                      (frob_on_places_geom_level k q N y)
                      ((iota o r2) f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP X0NQ_FULL_CHARTS_AFFINE_WITNESSES) THEN
  DISCH_THEN(X_CHOOSE_THEN x7c_vu'
   (X_CHOOSE_THEN (mk_var("z",x7b_sb_ty))
     (X_CHOOSE_THEN (mk_var("z'",x7b_sb_ty))
       (ACCEPT_TAC o MATCH_MP X0NQ_FULL_CHARTS_AFFINE)))));;


type_invention_error := mg_x0model_affine_saved_tie;;
the_interface := mg_x0model_affine_saved_interface;;
