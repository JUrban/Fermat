(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE, AT THE LEVEL 2 p: A FLAT         *)
(* SUBGROUP OF THE p-TORSION OF J_0(2 p) LIES IN THE EXTENDING PART.         *)
(*                                                                           *)
(* Setting: k an algebraic closure of Q (qbar_setting) with h : Q -> k, p an *)
(* odd prime, (v,m) a place of k over p; J = jzero k h (2 * p), on which an  *)
(* automorphism sg of k acts through the coefficients of the Laurent series. *)
(*                                                                           *)
(*  MG_IP_RAYNAUD_OF_PARTS                                                   *)
(*     Let the three parts of the p-torsion at the place (the finite, the    *)
(*     toric and the extending part of the chosen instance of FLT/           *)
(*     mg_ip_defs.ml) satisfy: (1) the inertia group displaces every class   *)
(*     killed by p by a class of the finite part; (2) the finite part lies   *)
(*     in the toric part; (3) an element of the inertia group that raises    *)
(*     the p-th roots of unity to the power c acts on the toric part as the  *)
(*     c-th power. Then every subgroup W of J killed by p that is a flat     *)
(*     Galois module over the integers localized at p lies in the extending  *)
(*     part.                                                                 *)
(*     Proof: FLAT_GALOIS_MODULE_CYCLOTOMIC_UNIT_KUMMER (FLT/                *)
(*     flatkummer.ml) for the module W and its subgroup W. W is finite (the  *)
(*     classes killed by p are finitely many) and stable under the inertia   *)
(*     group (a flat Galois module is mapped onto itself by the Galois group *)
(*     over the localized integers, which holds the inertia group); for s, t *)
(*     in the inertia group and y in W the class t y / y lies in the finite  *)
(*     part by (1), so in the toric part by (2), where s acts by (3). The    *)
(*     conclusion of that theorem is the antecedent of MG_GP_HYP (FLT/       *)
(*     mg_ip_gp.ml).                                                         *)
(*                                                                           *)
(* The needs lines: FLT/mg_ip_gp.ml (the instance, the groups of the         *)
(* place), FLT/mg_ip_dual_base.ml (the curve facts of the function           *)
(* field) and FLT/flatkummer.ml (flat Galois modules). Three lines           *)
(* stand for the order only (FLT/mg_x0inst_base.ml, FLT/                     *)
(* curvetaterank.ml, FLT/flatrep.ml), and the numeral priorities are         *)
(* set before three of the lines, so that every file is read under the       *)
(* priorities of a fresh load of the line that brings it. The file pins the  *)
(* numeral priorities after its needs lines and restores the interface and   *)
(* the type invention flag at its end.                                       *)
(* ========================================================================= *)

let mg_ip_rayk_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_gp.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_base.ml";;
prioritize_real();;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual_base.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/flatrep.ml";;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/flatkummer.ml";;
type_invention_error := mg_ip_rayk_base_saved_tie;;

let mg_ip_rayk_base_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

let MG_IP_RAYNAUD_OF_PARTS = prove
 (`!(k:A ring) (h:real->A) (p:num) v m.
     qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
     prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
     (!sg x. sg IN group_carrier(inertia_group (rational_field,k) h
                                   (subring_generated k v) m) /\
             x IN group_carrier(jzero k h (2 * p)) /\
             group_pow (jzero k h (2 * p)) x p = group_id(jzero k h (2 * p))
             ==> group_mul (jzero k h (2 * p))
                   (IMAGE (frag_extend (frag_of o
                             IMAGE (laurent_coeffmap (k,k) sg))) x)
                   (group_inv (jzero k h (2 * p)) x) IN
                 mg_ip_fin k h 2 p (v,m) p) /\
     mg_ip_fin k h 2 p (v,m) p SUBSET mg_ip_toric k h 2 p (v,m) p /\
     (!sg (c:num) x.
          sg IN group_carrier(inertia_group (rational_field,k) h
                                (subring_generated k v) m) /\
          (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
               ==> sg z = ring_pow k z c) /\
          x IN mg_ip_toric k h 2 p (v,m) p
          ==> IMAGE (frag_extend (frag_of o
                       IMAGE (laurent_coeffmap (k,k) sg))) x =
              group_pow (jzero k h (2 * p)) x c)
     ==> !W. W subgroup_of jzero k h (2 * p) /\
             (!x. x IN W
                  ==> group_pow (jzero k h (2 * p)) x p =
                      group_id (jzero k h (2 * p))) /\
             flat_galois_module
               (subring_generated k (rat_localized_at k p),k) (\x. x)
               (subgroup_generated (jzero k h (2 * p)) W)
               (\sg. IMAGE (frag_extend (frag_of o
                              IMAGE (laurent_coeffmap (k,k) sg))))
             ==> W SUBSET mg_ip_finpart k h 2 p (v,m) p`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hq pp p2 vlo c1 c10 c3" THEN
  GEN_TAC THEN INTRO_TAC "ws wt flat" THEN
  REWRITE_TAC[SUBSET] THEN GEN_TAC THEN DISCH_THEN(LABEL_TAC "xW") THEN
  (* the setting at the place, the groups, the curve *)
  MG_GP_USE_TAC ["qb"; "hq"; "pp"; "vlo"] (function
      [qb; hq; pp; vlo] ->
        let c3 = CONJ qb (CONJ pp vlo) in
        let st = CONJUNCTS(MATCH_MP LOCAL_PLACE_SETTING c3)
        and gs = CONJUNCTS(MATCH_MP LOCAL_PLACE_GROUPS c3)
        and fs = CONJUNCTS(MATCH_MP QBAR_RATIONAL_PLACE_GROUPS
                   (CONJ qb (CONJ hq (CONJ pp vlo)))) in
        let fk = MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD (el 0 st) in
        let alg = MATCH_MP MG_IP_ALGEBRAIC_RATIONAL
                   (CONJ fk (CONJ hq (el 6 st))) in
        let m0 = MATCH_MP (ARITH_RULE `~(p = 0) ==> ~(2 * p = 0)`)
                  (MATCH_MP PRIME_IMP_NZ pp) in
        let cf = CONJUNCTS(MATCH_MP MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS
                   (CONJ (el 0 st) (CONJ alg m0))) in
        MAP_EVERY (fun (lab,th) -> LABEL_TAC lab th)
         ["ac",el 0 st; "ch0",el 1 st; "gal",el 2 st; "vs",el 3 st;
          "mx",el 4 st; "mint",el 5 st; "fk",fk;
          "pn0",MATCH_MP PRIME_IMP_NZ pp;
          "dgal",el 0 gs; "idec",el 1 gs; "iq",el 1 fs; "ic",el 2 fs;
          "fe",el 3 cf; "ez",el 4 cf; "co",el 5 cf;
          "rl",MATCH_MP RAT_LOCALIZED_AT_DVR
                 (CONJ fk (CONJ (el 1 st) pp))]
    | _ -> NO_TAC) THEN
  (* the antecedents (1), (3) for the inertia group over the integers of k *)
  REMOVE_THEN "c1" (fun th -> USE_THEN "iq" (fun iq -> USE_THEN "ic"
    (fun ic -> LABEL_TAC "c1" (REWRITE_RULE[iq; GSYM ic] th)))) THEN
  REMOVE_THEN "c3" (fun th -> USE_THEN "iq" (fun iq -> USE_THEN "ic"
    (fun ic -> LABEL_TAC "c3" (REWRITE_RULE[iq; GSYM ic] th)))) THEN
  (* the inertia group lies in the Galois group over the localized integers *)
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (inertia_group (subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers (k:A ring))))
        ==> g IN group_carrier
                  (galois_group (subring_generated k (rat_localized_at k p),k)
                     (\x:A. x))`
  (LABEL_TAC "ikr") THENL
   [X_GEN_TAC `g:A->A` THEN
    USE_THEN "ic" (fun ic -> REWRITE_TAC[ic]) THEN
    DISCH_THEN(fun gI -> USE_THEN "idec" (fun idec -> USE_THEN "dgal"
      (fun dgal -> MP_TAC(CONJUNCT1(MATCH_MP dgal
        (CONJUNCT1(MATCH_MP idec gI))))))) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
    USE_THEN "rl" (fun rl -> REWRITE_TAC[MATCH_MP
      CARRIER_SUBRING_GENERATED_SUBRING (CONJUNCT1 rl)] THEN
      MP_TAC(CONJUNCT1(CONJUNCT2 rl))) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* the theorem on flat modules at M = the group on W, N = W *)
  MG_GP_USE_TAC ["flat"; "xW"; "ws"] (function
      [flat; xW; ws] ->
        let ftm = concl flat in
        let act_tm = rand ftm and m_tm = rand(rator ftm) in
        let ceq = MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP ws in
        let kth = BETA_RULE(ISPECL
          [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; m_tm; act_tm;
           rand m_tm; lhand(concl xW)]
          FLAT_GALOIS_MODULE_CYCLOTOMIC_UNIT_KUMMER) in
        let ants = conjuncts(lhand(concl kth)) in
        let sub = [GROUP_POW_SUBGROUP_GENERATED; GROUP_DIV_SUBGROUP_GENERATED;
                   CONJUNCT2 SUBGROUP_GENERATED; ceq] in
        let wc = REWRITE_RULE[SUBSET]
                  (MATCH_MP SUBGROUP_OF_IMP_SUBSET ws) in
        (* abelian *)
        SUBGOAL_THEN (el 8 ants) ASSUME_TAC THENL
         [MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN REWRITE_TAC[jzero] THEN
          MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
          USE_THEN "fe" (fun fe -> ACCEPT_TAC(el 1 (CONJUNCTS
            (GEN_REWRITE_RULE I [field_extension] fe))));
          ALL_TAC] THEN
        (* finite: W lies in the classes killed by p *)
        SUBGOAL_THEN (el 9 ants) ASSUME_TAC THENL
         [REWRITE_TAC[ceq] THEN
          USE_THEN "ez" (X_CHOOSE_THEN
           `z:((1->num)->A)#((1->num)->A)->bool` STRIP_ASSUME_TAC) THEN
          MP_TAC(ISPECL
           [`k:A ring`; `modular_function_field_bar k (h:real->A) (2 * p)`;
            `laurent_const (k:A ring)`;
            `z:((1->num)->A)#((1->num)->A)->bool`; `p:num`]
           CURVE_PIC0_TORSION_FINITE) THEN
          ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM jzero] THEN
          GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[wc];
          ALL_TAC] THEN
        (* killed by p *)
        SUBGOAL_THEN (el 10 ants) ASSUME_TAC THENL
         [REWRITE_TAC sub THEN USE_THEN "wt" ACCEPT_TAC; ALL_TAC] THEN
        (* W a subgroup of the group on W *)
        SUBGOAL_THEN (el 12 ants) ASSUME_TAC THENL
         [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
          REWRITE_TAC[ws; SUBSET_REFL];
          ALL_TAC] THEN
        (* W is stable under the inertia group *)
        SUBGOAL_THEN (el 13 ants) ASSUME_TAC THENL
         [REPEAT GEN_TAC THEN STRIP_TAC THEN
          MP_TAC(ISPECL
           [`subring_generated k (rat_localized_at k p):A ring`;
            `k:A ring`; `\x:A. x`; m_tm; act_tm; `s:A->A`]
           FLAT_GALOIS_MODULE_ACTION_AUTOMORPHISM) THEN
          ASM_SIMP_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
          REWRITE_TAC[ceq] THEN
          DISCH_THEN(fun th ->
            GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT2 th)]) THEN
          MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        (* the displacements: in the finite part, so in the toric part *)
        SUBGOAL_THEN (el 14 ants) ASSUME_TAC THENL
         [REWRITE_TAC(group_div::sub) THEN
          REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
          USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "c10" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
          USE_THEN "c1" MATCH_MP_TAC THEN ASM_SIMP_TAC[wc];
          ALL_TAC] THEN
        MP_TAC kth THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:num->A`
          (X_CHOOSE_THEN `b:num->A` STRIP_ASSUME_TAC))) THEN
        MATCH_MP_TAC MG_GP_HYP THEN
        MAP_EVERY EXISTS_TAC [`n:num`; `u:num->A`; `b:num->A`] THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[wc]
    | _ -> NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_rayk_base_saved_interface;;
type_invention_error := mg_ip_rayk_base_saved_tie;;
