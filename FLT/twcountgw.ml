(* ========================================================================= *)
(* The Taylor-Wiles count from the inequality of Greenberg and Wiles.        *)
(*                                                                           *)
(* The setting is that of FLT/twcount.ml, FLT/twtangent.ml,                  *)
(* FLT/twtangentzero.ml and FLT/twbloc.ml: rb : G -> GL_2(k) a               *)
(* discrete module of the profinite group G over a finite field k of odd     *)
(* characteristic with scalar endomorphisms, places S with local groups      *)
(* Gv v -> G, a real place vinf at which rb has determinant -1, a set Q of   *)
(* Taylor-Wiles places (tame, of norm 1 in k, rb unramified with a           *)
(* non-scalar Frobenius), the adjoint module ad0 of trace zero with the      *)
(* conditions L v = 0 on S and everything on Q, a module Ms (in the          *)
(* application the dual of ad0 with the cyclotomic twist) with the           *)
(* conditions Lsd v = everything on S and 0 on Q.                            *)
(*                                                                           *)
(* The six theorems of those files are proved here from the predicate        *)
(* greenberg_wiles_bound_q of FLT/gsbound.ml (the formula of Greenberg       *)
(* and Wiles with "<=" for "=", and the finiteness of the cohomology) in the *)
(* place of poitou_tate_gw_q of FLT/greenbergwiles.ml (the sequence of       *)
(* Poitou and Tate), which implies it (POITOU_TATE_GW_Q_IMP_BOUND):          *)
(*                                                                           *)
(*  TAYLOR_WILES_COUNT_Q_GW                                                  *)
(*      dim Sel_L(ad0) + 1 + sum over S - {vinf} of h^0(Gv v,ad0)            *)
(*      <= #Q + dim Sel_Lsd(Ms)                                              *)
(*  TAYLOR_WILES_TANGENT_BOUND_Q_GW                                          *)
(*      if Sel_Lsd(Ms) = 0 and Lc v are submodules of H^1(Gv v,ad0) of       *)
(*      dimension at most h^0(Gv v,ad0), one more at vp, then the classes    *)
(*      of H^1(G,ad0) that lie in Lc v at every place of S have dimension    *)
(*      at most #Q                                                           *)
(*  TAYLOR_WILES_TANGENT_BOUND_Q_ZERO_GW                                     *)
(*      the same with Lc v = 0 on a set Zt of places: the dimension plus     *)
(*      the sum over Zt of h^0(Gv v,ad0) is at most #Q                       *)
(*  TAYLOR_WILES_TANGENT_SPACE_Q_GW, TAYLOR_WILES_TANGENT_SPACE_Q_ZERO_GW    *)
(*      the deformations of rb to the dual numbers with fixed determinant    *)
(*      and local conditions Qv v with such bounds are in bijection with a   *)
(*      Selmer set of that dimension                                         *)
(*  TAYLOR_WILES_BLOC_GENERATORS_GW                                          *)
(*      a complete local noetherian ring r over a complete local ring lb     *)
(*      whose points in the dual numbers inject into those deformations is   *)
(*      topologically generated over lb by n elements of its maximal ideal   *)
(*      when #Q <= n + the sum over Zt of h^0(Gv v,ad0)                      *)
(*                                                                           *)
(* The proofs are those of the four files. They read the finiteness clause   *)
(* of the predicate, and the formula once, in the count, where the           *)
(* inequality is enough: the local terms are 0 - h^0 on S, 0 - 1 at the real *)
(* place and at most 1 at each place of Q, and h^0(G,ad0) = 0.               *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 6 theorems of this file are kept.    *)

let twcountgw_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/gsbound.ml";;
needs "FLT/twtangent.ml";;
needs "FLT/powsertangent.ml";;
type_invention_error := twcountgw_saved_tie;;

let twcountgw_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The count. The inequality of the predicate at S u Q; h^0(G,ad0) = 0 by    *)
(* the scalar endomorphisms; the local terms: 0 - h^0 at the places of S,    *)
(* with h^0 = 1 at the real place (determinant -1), and h^1 - h^0 <= 1 at    *)
(* the places of Q (TAME_H1_BOUND_TRACE_ZERO_2); the sum is split as         *)
(* S u Q = (S - {vinf}) u {vinf} u Q.                                        *)
(* ------------------------------------------------------------------------- *)

let TAYLOR_WILES_COUNT_Q_GW = prove
 (`!(k:K ring) (G:H group) (top:H topology) (Gv:W->E group) topv (iv:W->E->H)
    Sv Q vp vinf (rb:H->(num->K)->num->K) (Ms:Y group#(K->Y->Y)) (acts:H->Y->Y)
    L Lsd Iq frob qn (c:E).
     field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides 2) /\
     profinite_group G top /\
     discrete_group_module k G top (free_module k {i:num | i < 2}) rb /\
     (!f. group_module_homomorphism k G
            (free_module k {i:num | i < 2},free_module k {i | i < 2})
            (rb,rb) f
          ==> ?lam. lam IN ring_carrier k /\
                    !y. y IN group_carrier(FST(free_module k {i | i < 2}))
                        ==> f y = SND(free_module k {i | i < 2}) lam y) /\
     discrete_group_module k G top Ms acts /\
     FINITE Sv /\ FINITE Q /\ DISJOINT Sv Q /\
     vp IN Sv /\ vinf IN Sv /\ ~(vp = vinf) /\
     (!v. v IN Sv UNION Q
          ==> profinite_group (Gv v) (topv v) /\
              group_homomorphism(Gv v,G) (iv v) /\
              continuous_map (topv v,top) (iv v)) /\
     (!v. v IN Sv
          ==> L v = {group_id(FST(group_continuous_cohomology (Gv v) (topv v)
                       (trace_zero_module k (free_module k {i | i < 2}))
                       (\gq. hom_module_action G (free_module k {i | i < 2})
                              rb rb (iv v gq)) 1))} /\
              Lsd v = group_carrier(FST(group_continuous_cohomology (Gv v)
                       (topv v) Ms (\gq. acts(iv v gq)) 1))) /\
     (!v. v IN Q
          ==> L v = group_carrier(FST(group_continuous_cohomology (Gv v)
                      (topv v)
                      (trace_zero_module k (free_module k {i | i < 2}))
                      (\gq. hom_module_action G (free_module k {i | i < 2})
                             rb rb (iv v gq)) 1)) /\
              Lsd v = {group_id(FST(group_continuous_cohomology (Gv v) (topv v)
                        Ms (\gq. acts(iv v gq)) 1))}) /\
     c IN group_carrier(Gv vinf) /\
     (!gq. gq IN group_carrier(Gv vinf) ==> gq = group_id(Gv vinf) \/ gq = c)
       /\
     topv vinf = discrete_topology(group_carrier(Gv vinf)) /\
     module_det k (free_module k {i | i < 2}) (rb(iv vinf c)) =
     ring_neg k (ring_1 k) /\
     (!v. v IN Q
          ==> tame_local_structure (Gv v,topv v) (Iq v) (frob v) (qn v) /\
              ring_of_num k (qn v) = ring_1 k /\
              (!gq x. gq IN Iq v /\
                     x IN group_carrier(FST(free_module k {i | i < 2}))
                     ==> rb(iv v gq) x = x) /\
              ~(?a. a IN ring_carrier k /\
                    !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                        ==> rb(iv v (frob v)) x =
                            SND(free_module k {i | i < 2}) a x)) /\
     greenberg_wiles_bound_q k (G,top) (Gv,topv,iv) (Sv UNION Q,vp,vinf)
       (trace_zero_module k (free_module k {i | i < 2}),
        hom_module_action G (free_module k {i | i < 2}) rb rb)
       (Ms,acts) L Lsd
     ==> &(module_dimension k
            (subgroup_generated
               (FST(group_continuous_cohomology G top
                      (trace_zero_module k (free_module k {i | i < 2}))
                      (hom_module_action G (free_module k {i | i < 2}) rb rb)
                      1))
               {x | x IN group_carrier(FST(group_continuous_cohomology G top
                      (trace_zero_module k (free_module k {i | i < 2}))
                      (hom_module_action G (free_module k {i | i < 2}) rb rb)
                      1)) /\
                    !v. v IN Sv UNION Q
                        ==> group_continuous_compatible_cohomology_map
                              (Gv v) (topv v)
                              (trace_zero_module k (free_module k {i | i < 2}))
                              (\gq. hom_module_action G
                                     (free_module k {i | i < 2}) rb rb
                                     (iv v gq)) 1
                              (iv v) (\x. x) x IN L v},
             SND(group_continuous_cohomology G top
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action G (free_module k {i | i < 2}) rb rb)
                   1))) + &1 +
         isum (Sv DELETE vinf)
           (\v. &(module_dimension k
                   (group_continuous_cohomology (Gv v) (topv v)
                      (trace_zero_module k (free_module k {i | i < 2}))
                      (\gq. hom_module_action G (free_module k {i | i < 2})
                             rb rb (iv v gq)) 0))) <=
         &(CARD Q) +
         &(module_dimension k
            (subgroup_generated
               (FST(group_continuous_cohomology G top Ms acts 1))
               {y | y IN group_carrier(FST(group_continuous_cohomology
                                             G top Ms acts 1)) /\
                    !v. v IN Sv UNION Q
                        ==> group_continuous_compatible_cohomology_map
                              (Gv v) (topv v) Ms (\gq. acts(iv v gq)) 1
                              (iv v) (\x. x) y IN Lsd v},
             SND(group_continuous_cohomology G top Ms acts 1)))`,
  let tw_hc v n =
    "group_continuous_cohomology ((Gv:W->E group) " ^ v ^ ") (topv " ^ v ^
    ") (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) " ^
    "(\\gq. hom_module_action (G:H group) (free_module k {i | i < 2}) " ^
    "(rb:H->(num->K)->num->K) rb ((iv:W->E->H) " ^ v ^ " gq)) " ^ n in
  let tw_hl v n =
    "group_continuous_cohomology ((Gv:W->E group) " ^ v ^ ") (topv " ^ v ^
    ") (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) " ^
    "(hom_module_action (Gv " ^ v ^ ") (free_module k {i | i < 2}) " ^
    "(\\gq. (rb:H->(num->K)->num->K)((iv:W->E->H) " ^ v ^ " gq)) " ^
    "(\\gq. rb(iv " ^ v ^ " gq))) " ^ n in
  let tw_lv v =
    "module_dimension k (subgroup_generated (FST(" ^ tw_hc v "1" ^
    ")) ((L:W->(((num->E)->(num->K)->num->K)->bool)->bool) " ^ v ^
    "), SND(" ^ tw_hc v "1" ^ "))" in
  let tw_dim v n = "module_dimension k (" ^ tw_hc v n ^ ")" in
  let tw_f = parse_term
    ("\\v. &(" ^ tw_lv "v" ^ ") - &(" ^ tw_dim "v" "0" ^ "):int") in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  SUBGOAL_THEN
   `discrete_group_module k G top
      (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
      (hom_module_action (G:H group) (free_module k {i | i < 2}) rb rb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier((Gv:W->E group) vinf) = {group_id(Gv vinf),c}`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `(Gv:W->E group) vinf` GROUP_ID) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier((Gv:W->E group) vinf)) /\
    ~(ring_char (k:K ring) divides CARD(group_carrier(Gv vinf)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[NUM_REDUCE_CONV `SUC(SUC 0)`] THEN
    REWRITE_TAC[ARITH_RULE `SUC 0 = 1`; GSYM RING_OF_NUM_EQ_0;
                RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN Sv UNION Q
        ==> topological_group ((Gv:W->E group) v) (topv v) /\
            discrete_group_module k (Gv v) (topv v)
              (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
              (\gq. hom_module_action (G:H group) (free_module k {i | i < 2})
                     rb rb ((iv:W->E->H) v gq)) /\
            discrete_group_module k (Gv v) (topv v) (Ms:Y group#(K->Y->Y))
              (\gq. (acts:H->Y->Y)(iv v gq)) /\
            discrete_group_module k (Gv v) (topv v)
              (free_module k {i | i < 2}) (\gq. rb(iv v gq))`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `profinite_group:E group->E topology->bool`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
    THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
    EXISTS_TAC `G:H group` THEN EXISTS_TAC `top:H topology` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [greenberg_wiles_bound_q]) THEN
  SUBGOAL_THEN (parse_term
   ("!v. v IN Sv ==> " ^ tw_lv "v" ^ " = 0")) ASSUME_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MODULE_DIMENSION_SUBGROUP_GENERATED_TRIVIAL THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (parse_term (tw_dim "vinf" "0" ^ " = 1")) ASSUME_TAC THENL
   [SUBGOAL_THEN `(vinf:W) IN Sv UNION Q` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:H group`; `(Gv:W->E group) vinf`;
                   `(topv:W->E topology) vinf`; `(iv:W->E->H) vinf`;
                   `trace_zero_module (k:K ring)
                    (free_module k {i:num | i < 2})`;
                   `free_module (k:K ring) {i:num | i < 2}`;
                   `rb:H->(num->K)->num->K`; `0`]
      GROUP_CONTINUOUS_COHOMOLOGY_HOM_MODULE_PULLBACK) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`(Gv:W->E group) vinf`; `(topv:W->E topology) vinf`;
                   `k:K ring`; `\gq. (rb:H->(num->K)->num->K)((iv:W->E->H) vinf
                                                             gq)`;
                   `c:E`] MODULE_DIMENSION_TRACE_ZERO_INVARIANTS_ODD) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vinf:W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `topological_group:E group->E topology->bool`))
        (concl th))) THEN
    ASM_REWRITE_TAC[discrete_group_module] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (parse_term
   ("!v. v IN Q ==> &(" ^ tw_lv "v" ^ ") - &(" ^ tw_dim "v" "0" ^
    "):int <= &1")) ASSUME_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; PAIR] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`1`] o CONJUNCT1 o
      GEN_REWRITE_RULE I [greenberg_wiles_bound_q]) THEN
    REWRITE_TAC[ARITH_RULE `1 <= 2`] THEN
    DISCH_THEN(MP_TAC o SPEC `v:W` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `(Gv:W->E group) v`;
                   `(topv:W->E topology) v`; `(iv:W->E->H) v`;
                   `trace_zero_module (k:K ring)
                    (free_module k {i:num | i < 2})`;
                   `free_module (k:K ring) {i:num | i < 2}`;
                   `rb:H->(num->K)->num->K`]
      GROUP_CONTINUOUS_COHOMOLOGY_HOM_MODULE_PULLBACK) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME (parse_term
     ("!n. " ^ tw_hc "v" "n" ^ " = " ^ tw_hl "v" "n"))]) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `tame_local_structure:E group#E topology->
             (E->bool)->E->num->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `(Gv:W->E group) v`; `(topv:W->E topology) v`;
                   `(Iq:W->E->bool) v`; `(frob:W->E) v`; `(qn:W->num) v`;
                   `\gq. (rb:H->(num->K)->num->K)((iv:W->E->H) v gq)`]
      TAME_H1_BOUND_TRACE_ZERO_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `topological_group:E group->E topology->bool`))
          (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `profinite_group:E group->E topology->bool`))
          (concl th))) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[INT_LE_SUB_RADD; INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `2`; `k:K ring`;
                 `rb:H->(num->K)->num->K`]
    MODULE_DIMENSION_TRACE_ZERO_INVARIANTS_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  W(fun (asl,w) ->
    let eq = find (is_binary "int_le") (map (concl o snd) asl) in
    let f = find_term (aconv tw_f) eq in
    let hs = find_term (fun t -> is_comb t && is_comb(rator t) &&
               rator(rator t) = `isum:(W->bool)->(W->int)->int` &&
               rand(rator t) = `Sv DELETE (vinf:W)`) w in
    let h = rand hs in
    let isum_tm = `isum:(W->bool)->(W->int)->int` in
    let mk_isum s g = mk_comb(mk_comb(isum_tm,s),g) in
    let sdel = `Sv DELETE (vinf:W)` in
    let neg = `(--):int->int` in
    let h0s = rand(lhand(rand eq)) in
    let h0s = if type_of h0s = `:int` then h0s
              else failwith "h0s" in
    MATCH_MP_TAC(GEN_ALL(INT_ARITH
     `sel - sels <= &0 - h0s + sU /\ sU = sS + sQ /\
      sD = sS - (&0 - &1) /\ sD = --hs /\ sQ <= cq /\ &0 <= h0s
      ==> sel + &1 + hs <= cq + sels:int`)) THEN
    MAP_EVERY EXISTS_TAC
     [mk_isum `Sv UNION Q:W->bool` f; mk_isum `Sv:W->bool` f; mk_isum sdel f;
      mk_isum `Q:W->bool` f; h0s] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = eq)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ISUM_UNION THEN ASM_REWRITE_TAC[];

      MP_TAC(ISPECL [f; `Sv:W->bool`; `vinf:W`] ISUM_DELETE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN BETA_TAC THEN
      FIRST_ASSUM(fun th ->
        let _,bod = strip_forall(concl th) in
        if is_imp bod && is_eq(rand bod) && rand(rand bod) = `0`
        then REWRITE_TAC[MATCH_MP th (ASSUME `(vinf:W) IN Sv`)]
        else NO_TAC) THEN
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && rand(concl th) = `1` then REWRITE_TAC[th]
        else NO_TAC);
      TRANS_TAC EQ_TRANS
       (mk_isum sdel (mk_abs(`v:W`, mk_comb(neg, mk_comb(h, `v:W`))))) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `v:W` THEN
        REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN BETA_TAC THEN
        ASM_SIMP_TAC[INT_SUB_LZERO];
        REWRITE_TAC[ISUM_NEG]];
      TRANS_TAC INT_LE_TRANS (mk_isum `Q:W->bool` `\v:W. &1:int`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_LE THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `v:W` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[ISUM_CONST; INT_MUL_RID; INT_LE_REFL]];
      REWRITE_TAC[INT_POS]]));;

(* ------------------------------------------------------------------------- *)
(* The variant with Lc v = 0 on a set Zt of places.                          *)
(* ------------------------------------------------------------------------- *)

let TAYLOR_WILES_TANGENT_BOUND_Q_ZERO_GW = prove
 (`!(k:K ring) (G:H group) (top:H topology) (Gv:W->E group) topv (iv:W->E->H)
    Sv Q vp vinf (rb:H->(num->K)->num->K) (Ms:Y group#(K->Y->Y)) (acts:H->Y->Y)
    L Lsd Iq frob qn (c:E) Lc (Zt:W->bool).
     field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides 2) /\
     profinite_group G top /\
     discrete_group_module k G top (free_module k {i:num | i < 2}) rb /\
     (!f. group_module_homomorphism k G
            (free_module k {i:num | i < 2},free_module k {i | i < 2})
            (rb,rb) f
          ==> ?lam. lam IN ring_carrier k /\
                    !y. y IN group_carrier(FST(free_module k {i | i < 2}))
                        ==> f y = SND(free_module k {i | i < 2}) lam y) /\
     discrete_group_module k G top Ms acts /\
     FINITE Sv /\ FINITE Q /\ DISJOINT Sv Q /\
     vp IN Sv /\ vinf IN Sv /\ ~(vp = vinf) /\
     (!v. v IN Sv UNION Q
          ==> profinite_group (Gv v) (topv v) /\
              group_homomorphism(Gv v,G) (iv v) /\
              continuous_map (topv v,top) (iv v)) /\
     (!v. v IN Sv
          ==> L v = {group_id(FST(group_continuous_cohomology (Gv v) (topv v)
                       (trace_zero_module k (free_module k {i | i < 2}))
                       (\gq. hom_module_action G (free_module k {i | i < 2})
                              rb rb (iv v gq)) 1))} /\
              Lsd v = group_carrier(FST(group_continuous_cohomology (Gv v)
                       (topv v) Ms (\gq. acts(iv v gq)) 1))) /\
     (!v. v IN Q
          ==> L v = group_carrier(FST(group_continuous_cohomology (Gv v)
                      (topv v)
                      (trace_zero_module k (free_module k {i | i < 2}))
                      (\gq. hom_module_action G (free_module k {i | i < 2})
                             rb rb (iv v gq)) 1)) /\
              Lsd v = {group_id(FST(group_continuous_cohomology (Gv v) (topv v)
                        Ms (\gq. acts(iv v gq)) 1))}) /\
     c IN group_carrier(Gv vinf) /\
     (!gq. gq IN group_carrier(Gv vinf) ==> gq = group_id(Gv vinf) \/ gq = c)
       /\
     topv vinf = discrete_topology(group_carrier(Gv vinf)) /\
     module_det k (free_module k {i | i < 2}) (rb(iv vinf c)) =
     ring_neg k (ring_1 k) /\
     (!v. v IN Q
          ==> tame_local_structure (Gv v,topv v) (Iq v) (frob v) (qn v) /\
              ring_of_num k (qn v) = ring_1 k /\
              (!gq x. gq IN Iq v /\
                     x IN group_carrier(FST(free_module k {i | i < 2}))
                     ==> rb(iv v gq) x = x) /\
              ~(?a. a IN ring_carrier k /\
                    !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                        ==> rb(iv v (frob v)) x =
                            SND(free_module k {i | i < 2}) a x)) /\
     greenberg_wiles_bound_q k (G,top) (Gv,topv,iv) (Sv UNION Q,vp,vinf)
       (trace_zero_module k (free_module k {i | i < 2}),
        hom_module_action G (free_module k {i | i < 2}) rb rb)
       (Ms,acts) L Lsd /\
     (!v. v IN Sv
          ==> submodule k
                (group_continuous_cohomology (Gv v) (topv v)
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (\gq. hom_module_action G (free_module k {i | i < 2})
                        rb rb (iv v gq)) 1)
                (Lc v)) /\
     Zt SUBSET Sv DELETE vinf /\ ~(vp IN Zt) /\
     (!v. v IN Zt
          ==> Lc v = {group_id(FST(group_continuous_cohomology (Gv v) (topv v)
                (trace_zero_module k (free_module k {i | i < 2}))
                (\gq. hom_module_action G (free_module k {i | i < 2})
                       rb rb (iv v gq)) 1))}) /\
     (!v. v IN Sv DELETE vinf /\ ~(v IN Zt)
          ==> module_dimension k
                (subgroup_generated
                   (FST(group_continuous_cohomology (Gv v) (topv v)
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (\gq. hom_module_action G (free_module k {i | i < 2})
                        rb rb (iv v gq)) 1))
                   (Lc v),
                 SND(group_continuous_cohomology (Gv v) (topv v)
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (\gq. hom_module_action G (free_module k {i | i < 2})
                        rb rb (iv v gq)) 1)) <=
              module_dimension k
                (group_continuous_cohomology (Gv v) (topv v)
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (\gq. hom_module_action G (free_module k {i | i < 2})
                        rb rb (iv v gq)) 0) +
              (if v = vp then 1 else 0)) /\
     module_dimension k
       (subgroup_generated (FST(group_continuous_cohomology G top Ms acts 1))
          {y | y IN group_carrier(FST(group_continuous_cohomology G top
                                      Ms acts 1)) /\
               !v. v IN Sv UNION Q
                   ==> group_continuous_compatible_cohomology_map
                     (Gv v) (topv v) Ms
                   (\gq. acts(iv v gq)) 1 (iv v) (\x. x) y IN Lsd v},
        SND(group_continuous_cohomology G top Ms acts 1)) = 0
     ==> module_dimension k
           (subgroup_generated
              (FST(group_continuous_cohomology G top
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (hom_module_action G (free_module k {i | i < 2}) rb rb) 1))
              {x | x IN group_carrier(FST(group_continuous_cohomology G top
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (hom_module_action G (free_module k {i | i < 2}) rb rb) 1)) /\
                   !v. v IN Sv
                       ==> group_continuous_compatible_cohomology_map
                         (Gv v) (topv v)
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (\gq. hom_module_action G (free_module k {i | i < 2})
                          rb rb (iv v gq)) 1 (iv v) (\x. x) x IN Lc v},
            SND(group_continuous_cohomology G top
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (hom_module_action G (free_module k {i | i < 2}) rb rb)
                   1)) +
         nsum Zt (\v. module_dimension k
                 (group_continuous_cohomology (Gv v) (topv v)
                  (trace_zero_module k (free_module k {i | i < 2}))
                  (\gq. hom_module_action G (free_module k {i | i < 2})
                         rb rb (iv v gq)) 0)) <= CARD Q`,
  let tb_h1 =
    "group_continuous_cohomology (G:H group) (top:H topology) " ^
    "(trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) " ^
    "(hom_module_action G (free_module k {i | i < 2}) " ^
    "(rb:H->(num->K)->num->K) rb) 1" in
  let tb_hv v n =
    "group_continuous_cohomology ((Gv:W->E group) " ^ v ^ ") (topv " ^ v ^
    ") (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) " ^
    "(\\gq. hom_module_action (G:H group) (free_module k {i | i < 2}) " ^
    "(rb:H->(num->K)->num->K) rb ((iv:W->E->H) " ^ v ^ " gq)) " ^ n in
  let tb_res v =
    "group_continuous_compatible_cohomology_map ((Gv:W->E group) " ^ v ^
    ") (topv " ^ v ^
    ") (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) " ^
    "(\\gq. hom_module_action (G:H group) (free_module k {i | i < 2}) " ^
    "(rb:H->(num->K)->num->K) rb ((iv:W->E->H) " ^ v ^ " gq)) 1 (iv " ^ v ^
    ") (\\x. x)" in
  let has_const s tm =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let tw_ante a th =
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && fst(dest_imp b) = a) &&
    free_in `L:W->(((num->E)->(num->K)->num->K)->bool)->bool` (concl th) in
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (MP_TAC(SPEC_ALL TAYLOR_WILES_COUNT_Q_GW) THEN ASM_REWRITE_TAC[INT_ADD_RID]
    THEN
  DISCH_TAC) THEN
  (FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
               [profinite_group])) THEN
  (SUBGOAL_THEN
   `discrete_group_module k G top
      (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
      (hom_module_action (G:H group) (free_module k {i | i < 2}) rb rb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `group_carrier((Gv:W->E group) vinf) = {group_id(Gv vinf),c}`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `(Gv:W->E group) vinf` GROUP_ID) THEN ASM SET_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE(group_carrier((Gv:W->E group) vinf)) /\
    ~(ring_char (k:K ring) divides CARD(group_carrier(Gv vinf)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[NUM_REDUCE_CONV `SUC(SUC 0)`] THEN
    REWRITE_TAC[ARITH_RULE `SUC 0 = 1`; GSYM RING_OF_NUM_EQ_0;
                RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC]) THEN
  (SUBGOAL_THEN (parse_term
   ("!v. v IN Sv UNION Q ==> profinite_group ((Gv:W->E group) v) (topv v) /\\ "
     ^
    "group_homomorphism (Gv v,G:H group) ((iv:W->E->H) v) /\\ " ^
    "continuous_map (topv v,top:H topology) (iv v) /\\ " ^
    "discrete_group_module (k:K ring) (Gv v) (topv v) " ^
    "(trace_zero_module k (free_module k {i:num | i < 2})) " ^
    "(\\gq. hom_module_action G (free_module k {i | i < 2}) " ^
    "(rb:H->(num->K)->num->K) rb (iv v gq))"))
  ASSUME_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
      SPEC `v:W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `profinite_group:E group->E topology->bool`))
          (concl th))) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group] o
      check (fun th -> concl th =
        `profinite_group ((Gv:W->E group) v) ((topv:W->E topology) v)`)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
    MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o SPEC `1` o CONJUNCT1 o
    GEN_REWRITE_RULE I [greenberg_wiles_bound_q]) THEN
  REWRITE_TAC[ARITH_RULE `1 <= 2`] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN (parse_term
   ("!v. v IN Sv UNION Q ==> module_homomorphism (k:K ring) (" ^ tb_h1 ^ "," ^
    tb_hv "v" "1" ^ ") (" ^ tb_res "v" ^ ")"))
  ASSUME_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
      SPEC `v:W` o check (fun th -> is_forall(concl th) &&
        has_const "discrete_group_module" (concl th) &&
        has_const "profinite_group" (concl th))) THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`; `top:H topology`;
      `(Gv:W->E group) v`; `(topv:W->E topology) v`;
      `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
      `hom_module_action (G:H group) (free_module (k:K ring) {i:num | i < 2})
         (rb:H->(num->K)->num->K) rb`;
      `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
      `\gq. hom_module_action (G:H group) (free_module (k:K ring)
             {i:num | i < 2}) (rb:H->(num->K)->num->K) rb ((iv:W->E->H) v gq)`;
      `(iv:W->E->H) v`; `\x:(num->K)->num->K. x`; `1`]
      GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN (parse_term
   ("!v x. v IN Sv UNION Q /\\ x IN group_carrier(FST(" ^ tb_h1 ^ ")) ==> " ^
    tb_res "v" ^ " x IN group_carrier(FST(" ^ tb_hv "v" "1" ^ "))"))
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      C MP (ASSUME `(v:W) IN Sv UNION Q`) o SPEC `v:W` o
      check (fun th -> is_forall(concl th) &&
        has_const "module_homomorphism" (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN (parse_term
   ("!v. v IN Sv ==> module (k:K ring) (subgroup_generated (FST(" ^
    tb_hv "v" "1" ^
    ")) ((Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool) v),SND(" ^
    tb_hv "v" "1" ^ ")) /\\ finitely_generated_module k " ^
    "(subgroup_generated (FST(" ^ tb_hv "v" "1" ^ ")) (Lc v),SND(" ^
    tb_hv "v" "1" ^ "))"))
  ASSUME_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (parse_term ("module (k:K ring) (" ^ tb_hv "v" "1" ^ ")"))
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (parse_term ("submodule (k:K ring) (" ^ tb_hv "v" "1" ^
      ") ((Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool) v)"))
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
      DISCH_TAC THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC (parse_term ("group_carrier(FST(" ^ tb_hv "v" "1" ^ "))"))
        THEN
      REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN (parse_term ("module (k:K ring) (" ^ tb_h1 ^
    ") /\\ finitely_generated_module k (" ^ tb_h1 ^ ")"))
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:K ring`; parse_term tb_h1;
   parse_term ("\\v:W. " ^ tb_hv "v" "1");
   parse_term ("\\v:W. " ^ tb_res "v");
   `Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool`; `Sv:W->bool`]
   MODULE_DIMENSION_SELMER_LE) THEN REWRITE_TAC[]) THEN
  (ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_SIMP_TAC[];
    DISCH_TAC]) THEN
  (SUBGOAL_THEN (parse_term
   ("(!v. v IN Sv ==> (L:W->(((num->E)->(num->K)->num->K)->bool)->bool) v = " ^
    "{group_id(FST(" ^ tb_hv "v" "1" ^ "))}) /\\ " ^
    "(!v. v IN Q ==> L v = group_carrier(FST(" ^ tb_hv "v" "1" ^ ")))"))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `v:W` THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv`) o SPEC `v:W` o
        check (tw_ante `(v:W) IN Sv`)) THEN SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Q`) o SPEC `v:W` o
        check (tw_ante `(v:W) IN Q`)) THEN SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN (parse_term
   ("{x | x IN group_carrier(FST(" ^ tb_h1 ^ ")) /\\ !v. v IN Sv ==> " ^
    tb_res "v" ^ " x = group_id(FST(" ^ tb_hv "v" "1" ^ "))} = " ^
    "{x | x IN group_carrier(FST(" ^ tb_h1 ^ ")) /\\ !v. v IN Sv UNION Q ==> "
      ^
    tb_res "v" ^
    " x IN (L:W->(((num->E)->(num->K)->num->K)->bool)->bool) v}"))
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:((num->H)->(num->K)->num->K)->bool` THEN
    ASM_CASES_TAC (parse_term ("x IN group_carrier(FST(" ^ tb_h1 ^ "))")) THEN
    ASM_REWRITE_TAC[IN_UNION] THEN
    EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `v:W` THENL
     [STRIP_TAC THENL
       [ASM_SIMP_TAC[IN_SING];
        SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[]];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:W` o check (fun th ->
        is_forall(concl th) && free_in `x:((num->H)->(num->K)->num->K)->bool`
          (concl th))) THEN
      ASM_SIMP_TAC[IN_SING]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(vinf:W) IN Sv /\ (vinf:W) IN Sv UNION Q /\ (vp:W) IN Sv
                 DELETE vinf`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN (parse_term
                 ("module_dimension (k:K ring) (subgroup_generated (FST(" ^
    tb_hv "vinf" "1" ^
      ")) ((Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool) vinf),SND(" ^
    tb_hv "vinf" "1" ^ ")) = 0"))
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(vinf:W) IN Sv UNION Q`) o
      SPEC `vinf:W` o check (fun th -> is_forall(concl th) &&
        has_const "discrete_group_module" (concl th) &&
        has_const "profinite_group" (concl th))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(vinf:W) IN Sv`) o
      SPEC `vinf:W` o check (fun th -> is_forall(concl th) &&
        has_const "finitely_generated_module" (concl th) &&
        has_const "subgroup_generated" (concl th) &&
        not (has_const "UNION" (concl th)))) THEN
    MP_TAC(ISPECL [`k:K ring`; `(Gv:W->E group) vinf`;
      `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
      `\gq. hom_module_action (G:H group) (free_module (k:K ring)
             {i:num | i < 2}) (rb:H->(num->K)->num->K) rb
               ((iv:W->E->H) vinf gq)`;
      `1`] MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_FINITE_UNIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_SMT_TAC[discrete_group_module];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) &&
        lhs(concl th) = `(topv:W->E topology) vinf`
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `!a n. a <= n /\ n = 0 ==> a = 0`) THEN
    EXISTS_TAC (parse_term ("module_dimension (k:K ring) (" ^
      tb_hv "vinf" "1" ^ ")")) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`k:K ring`;
      parse_term ("subgroup_generated (FST(" ^ tb_hv "vinf" "1" ^
        ")) ((Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool) vinf)");
      parse_term ("SND(" ^ tb_hv "vinf" "1" ^ ")");
      parse_term ("FST(" ^ tb_hv "vinf" "1" ^ ")");
      parse_term ("SND(" ^ tb_hv "vinf" "1" ^ ")");
      `\x:((num->E)->(num->K)->num->K)->bool. x`]
      MODULE_DIMENSION_KERNEL_TRIVIAL_LE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`k:K ring`; parse_term (tb_hv "vinf" "1");
        parse_term (tb_hv "vinf" "1");
        `(Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool) vinf`;
        `\x:((num->E)->(num->K)->num->K)->bool. x`]
        MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ID; PAIR];
      SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN (parse_term ("!v. v IN Zt ==> module_dimension (k:K ring) " ^
    "(subgroup_generated (FST(" ^ tb_hv "v" "1" ^
    ")) ((Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool) v),SND(" ^
    tb_hv "v" "1" ^ ")) = 0"))
  ASSUME_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:W) IN Sv /\ (v:W) IN Sv UNION Q` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`;
      parse_term ("(subgroup_generated (FST(" ^ tb_hv "v" "1" ^
        ")) ((Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool) v),SND(" ^
        tb_hv "v" "1" ^ "))")] MODULE_DIMENSION_TRIVIAL) THEN
    REWRITE_TAC[FST; SND] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN REWRITE_TAC[PAIR] THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
      ASM_SIMP_TAC[SUBSET_REFL]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN (parse_term ("nsum Sv (\\v. module_dimension (k:K ring) " ^
    "(subgroup_generated (FST(" ^ tb_hv "v" "1" ^
    ")) ((Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool) v),SND(" ^
    tb_hv "v" "1" ^ "))) + nsum (Zt:W->bool) (\\v. module_dimension k (" ^
    tb_hv "v" "0" ^ ")) <= nsum (Sv DELETE vinf) (\\v. module_dimension k (" ^
    tb_hv "v" "0" ^ ")) + 1"))
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [parse_term ("\\v. module_dimension (k:K ring) " ^
      "(subgroup_generated (FST(" ^ tb_hv "v" "1" ^
      ")) ((Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool) v),SND(" ^
      tb_hv "v" "1" ^ "))"); `Sv:W->bool`; `vinf:W`] NSUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN (parse_term ("nsum (Zt:W->bool) (\\v. module_dimension " ^
      "(k:K ring) (" ^ tb_hv "v" "0" ^ ")) = nsum (Sv DELETE vinf) " ^
      "(\\v. if v IN Zt then module_dimension k (" ^ tb_hv "v" "0" ^
      ") else 0)"))
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM NSUM_RESTRICT_SET] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM NSUM_ADD; FINITE_DELETE] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC (parse_term ("nsum (Sv DELETE vinf) (\\v. module_dimension " ^
      "(k:K ring) (" ^ tb_hv "v" "0" ^ ") + (if v = vp then 1 else 0))")) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[FINITE_DELETE] THEN
      X_GEN_TAC `v:W` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(v:W) IN Zt` THEN ASM_SIMP_TAC[ADD_CLAUSES; LE_ADD];
      ASM_SIMP_TAC[NSUM_ADD; FINITE_DELETE; NSUM_DELTA; LE_REFL]];
    ALL_TAC]) THEN
  (FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const "isum" (concl th))) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_ISUM; FINITE_DELETE; INT_OF_NUM_ADD;
               INT_OF_NUM_LE] THEN
  ASM_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* The tangent space with local bounds of dimension 0 on a set Zt of places: *)
(* the dimension of the Selmer set plus the sum over Zt of h^0(Gv v,ad0) is  *)
(* at most #Q.                                                               *)
(* ------------------------------------------------------------------------- *)

let TAYLOR_WILES_TANGENT_SPACE_Q_ZERO_GW =
  let TWZ_TRIV = prove
   (`!(k:K ring) (M:B group) (e:K->B->B) L.
          field k /\ module k (M,e) /\ FINITE(group_carrier M) /\
          submodule k (M,e) L /\ module_dimension k (subgroup_generated M L,e)
            <= 0
          ==> L = {group_id M}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `subgroup_generated (M:B group) L`; `e:K->B->B`]
      MODULE_DIMENSION_ZERO_TRIVIAL) THEN
    SUBGOAL_THEN `(L:B->bool) subgroup_of M` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `M:B group`; `e:K->B->B`; `L:B->bool`]
        SUBMODULE_IMP_SUBGROUP) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONJUNCT2
      SUBGROUP_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `module (k:K ring) (subgroup_generated (M:B group) L,e)`
      ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN ASM_REWRITE_TAC[]
      THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(M:B group)` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]) in
  prove
   (`!(k:K ring) (G:H group) (top:H topology) (Gv:W->E group) topv (iv:W->E->H)
      Sv Q vp vinf (rb:H->(num->K)->num->K) (Ms:Y group#(K->Y->Y))
        (acts:H->Y->Y)
      L Lsd Iq frob qn (c:E) l (pl:L->K) (delta:H->L) (Zt:W->bool)
      (Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool).
       field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides 2) /\
       Zt SUBSET Sv DELETE vinf /\ ~(vp IN Zt) /\
       profinite_group G top /\
       discrete_group_module k G top (free_module k {i:num | i < 2}) rb /\
       (!f. group_module_homomorphism k G
              (free_module k {i:num | i < 2},free_module k {i | i < 2})
              (rb,rb) f
            ==> ?lam. lam IN ring_carrier k /\
                      !y. y IN group_carrier(FST(free_module k {i | i < 2}))
                          ==> f y = SND(free_module k {i | i < 2}) lam y) /\
       discrete_group_module k G top Ms acts /\
       FINITE Sv /\ FINITE Q /\ DISJOINT Sv Q /\
       vp IN Sv /\ vinf IN Sv /\ ~(vp = vinf) /\
       (!v. v IN Sv UNION Q
            ==> profinite_group (Gv v) (topv v) /\
                group_homomorphism(Gv v,G) (iv v) /\
                continuous_map (topv v,top) (iv v)) /\
       (!v. v IN Sv
            ==> L v = {group_id(FST(group_continuous_cohomology (Gv v) (topv v)
                         (trace_zero_module k (free_module k {i | i < 2}))
                         (\gq. hom_module_action G (free_module k {i | i < 2})
                                rb rb (iv v gq)) 1))} /\
                Lsd v = group_carrier(FST(group_continuous_cohomology (Gv v)
                         (topv v) Ms (\gq. acts(iv v gq)) 1))) /\
       (!v. v IN Q
            ==> L v = group_carrier(FST(group_continuous_cohomology (Gv v)
                        (topv v)
                        (trace_zero_module k (free_module k {i | i < 2}))
                        (\gq. hom_module_action G (free_module k {i | i < 2})
                               rb rb (iv v gq)) 1)) /\
                Lsd v = {group_id(FST(group_continuous_cohomology (Gv v) (topv
                  v)
                          Ms (\gq. acts(iv v gq)) 1))}) /\
       c IN group_carrier(Gv vinf) /\
       (!gq. gq IN group_carrier(Gv vinf) ==> gq = group_id(Gv vinf) \/ gq = c)
         /\
       topv vinf = discrete_topology(group_carrier(Gv vinf)) /\
       module_det k (free_module k {i | i < 2}) (rb(iv vinf c)) =
       ring_neg k (ring_1 k) /\
       (!v. v IN Q
            ==> tame_local_structure (Gv v,topv v) (Iq v) (frob v) (qn v) /\
                ring_of_num k (qn v) = ring_1 k /\
                (!gq x. gq IN Iq v /\
                       x IN group_carrier(FST(free_module k {i | i < 2}))
                       ==> rb(iv v gq) x = x) /\
                ~(?a. a IN ring_carrier k /\
                      !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                          ==> rb(iv v (frob v)) x =
                              SND(free_module k {i | i < 2}) a x)) /\
       greenberg_wiles_bound_q k (G,top) (Gv,topv,iv) (Sv UNION Q,vp,vinf)
         (trace_zero_module k (free_module k {i | i < 2}),
          hom_module_action G (free_module k {i | i < 2}) rb rb)
         (Ms,acts) L Lsd /\
       residue_map (l,k) pl /\
       (!gq. gq IN group_carrier G ==> delta gq IN ring_carrier l) /\
       (!gq. gq IN group_carrier G
            ==> module_det k (free_module k {i | i < 2}) (rb gq) = pl(delta
              gq))
              /\
       (!v. v IN Sv DELETE vinf
            ==> lift_condition_strict (Gv v) 2 k (\gq. rb (iv v gq))
              (l,pl) (Qv v) /\
                submodule k
                  (product_module (group_carrier(Gv v))
                   (\gq. (hom_module k
                         (free_module k {i | i < 2},free_module k {i | i <
                           2}))))
                  (condition_cocycles (Gv v) 2 k (\gq. rb (iv v gq)) pl (Qv v))
                    /\
                principal_crossed_homomorphisms (Gv v)
                  (hom_module k (free_module k {i | i < 2},free_module k
                                 {i | i < 2}))
                  (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq)))
                SUBSET condition_cocycles (Gv v) 2 k (\gq. rb (iv v gq))
                  pl (Qv v) /\
                condition_cocycles (Gv v) 2 k (\gq. rb (iv v gq)) pl (Qv v)
                SUBSET continuous_crossed_homomorphisms (Gv v) (topv v)
                  (hom_module k (free_module k {i | i < 2},free_module k
                                 {i | i < 2}))
                  (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) /\
                ?Ltb. submodule k (group_continuous_cohomology (Gv v) (topv v)
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1) Ltb /\
                     module_dimension k
                       (subgroup_generated
                        (FST(group_continuous_cohomology (Gv v) (topv v)
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1)) Ltb,
                        SND(group_continuous_cohomology (Gv v) (topv v)
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1)) <=
                     (if v IN Zt then 0 else
                     module_dimension k
                       (group_continuous_cohomology (Gv v) (topv v)
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 0) +
                     (if v = vp then 1 else 0)) /\
                     {right_coset
                     (subgroup_generated
                      (FST(group_cochains (Gv v)
                           (trace_zero_module k (free_module k {i | i < 2}))
                             1))
                        (group_continuous_cocycles (Gv v) (topv v)
                         (trace_zero_module k (free_module k {i | i < 2}))
                           (hom_module_action (Gv v) (free_module k {i | i <
                             2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1))
                     (group_continuous_coboundaries (Gv v) (topv v)
                      (trace_zero_module k (free_module k {i | i < 2}))
                        (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1)
                     (RESTRICTION (group_tuples (Gv v) 1) (\t. c(t 0))) |c|
                    c IN {d | d IN condition_cocycles (Gv v) 2 k (\gq. rb (iv v
                      gq))
                          pl (Qv v) /\
                             !gq. gq IN group_carrier(Gv v)
                                 ==> module_trace k
                                   (free_module k {i | i < 2}) (d gq) =
                                     ring_0 k}} SUBSET Ltb) /\
       module_dimension k
         (subgroup_generated (FST(group_continuous_cohomology G top Ms acts 1))
            {y | y IN group_carrier(FST(group_continuous_cohomology G top
                                        Ms acts 1)) /\
                 !v. v IN Sv UNION Q
                     ==> group_continuous_compatible_cohomology_map
                       (Gv v) (topv v) Ms
                     (\gq. acts(iv v gq)) 1 (iv v) (\x. x) y IN Lsd v},
          SND(group_continuous_cohomology G top Ms acts 1)) = 0
       ==> (?f. BIJ f
                  {y | y IN group_carrier(FST(group_continuous_cohomology G top
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action G (free_module k {i | i < 2}) rb rb) 1))
                     /\
                !v. v IN Sv DELETE vinf
                    ==> group_continuous_compatible_cohomology_map (Gv v) (topv
                      v)
                     (trace_zero_module k (free_module k {i | i < 2}))
                     (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq)))
                     1 (iv v) (\x. x) y IN
                        {right_coset
                     (subgroup_generated
                      (FST(group_cochains (Gv v)
                           (trace_zero_module k (free_module k {i | i < 2}))
                             1))
                        (group_continuous_cocycles (Gv v) (topv v)
                         (trace_zero_module k (free_module k {i | i < 2}))
                           (hom_module_action (Gv v) (free_module k {i | i <
                             2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1))
                     (group_continuous_coboundaries (Gv v) (topv v)
                      (trace_zero_module k (free_module k {i | i < 2}))
                        (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1)
                     (RESTRICTION (group_tuples (Gv v) 1) (\t. c(t 0))) |c|
                    c IN {d | d IN condition_cocycles (Gv v) 2 k (\gq. rb (iv v
                      gq))
                          pl (Qv v) /\
                             !gq. gq IN group_carrier(Gv v)
                                 ==> module_trace k
                                   (free_module k {i | i < 2}) (d gq) =
                                     ring_0 k}}}
                  (deformations_cond G 2 k rb
                (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)
                (\x rho. fixed_determinant G 2 delta x rho /\
                         family_condition (Sv DELETE vinf)
                           (\v. restriction_condition (iv v) (Qv v)) x rho /\
                         kernel_condition G 2
                           {h | h subgroup_of G /\ open_in top h} x rho))) /\
           module_dimension k
             (subgroup_generated (FST(group_continuous_cohomology G top
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action G (free_module k {i | i < 2}) rb rb) 1))
                {y | y IN group_carrier(FST(group_continuous_cohomology G top
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action G (free_module k {i | i < 2}) rb rb) 1))
                     /\
                !v. v IN Sv DELETE vinf
                    ==> group_continuous_compatible_cohomology_map (Gv v) (topv
                      v)
                     (trace_zero_module k (free_module k {i | i < 2}))
                     (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq)))
                     1 (iv v) (\x. x) y IN
                        {right_coset
                     (subgroup_generated
                      (FST(group_cochains (Gv v)
                           (trace_zero_module k (free_module k {i | i < 2}))
                             1))
                        (group_continuous_cocycles (Gv v) (topv v)
                         (trace_zero_module k (free_module k {i | i < 2}))
                           (hom_module_action (Gv v) (free_module k {i | i <
                             2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1))
                     (group_continuous_coboundaries (Gv v) (topv v)
                      (trace_zero_module k (free_module k {i | i < 2}))
                        (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1)
                     (RESTRICTION (group_tuples (Gv v) 1) (\t. c(t 0))) |c|
                    c IN {d | d IN condition_cocycles (Gv v) 2 k (\gq. rb (iv v
                      gq))
                          pl (Qv v) /\
                             !gq. gq IN group_carrier(Gv v)
                                 ==> module_trace k
                                   (free_module k {i | i < 2}) (d gq) =
                                     ring_0 k}}},
              SND(group_continuous_cohomology G top
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action G (free_module k {i | i < 2}) rb rb)
                     1)) +
         nsum Zt (\v.
                     module_dimension k
                       (group_continuous_cohomology (Gv v) (topv v)
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action (Gv v) (free_module k {i | i < 2})
                     (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 0)) <= CARD Q`,
    let tb_h1 =
      "group_continuous_cohomology (G:H group) (top:H topology) " ^
      "(trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) " ^
      "(hom_module_action G (free_module k {i | i < 2}) " ^
      "(rb:H->(num->K)->num->K) rb) 1" in
    let tb_hv v n =
      "group_continuous_cohomology ((Gv:W->E group) " ^ v ^ ") (topv " ^ v ^
      ") (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) " ^
      "(\\gq. hom_module_action (G:H group) (free_module k {i | i < 2}) " ^
      "(rb:H->(num->K)->num->K) rb ((iv:W->E->H) " ^ v ^ " gq)) " ^ n in
    let tb_res v =
      "group_continuous_compatible_cohomology_map ((Gv:W->E group) " ^ v ^
      ") (topv " ^ v ^
      ") (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) " ^
      "(\\gq. hom_module_action (G:H group) (free_module k {i | i < 2}) " ^
      "(rb:H->(num->K)->num->K) rb ((iv:W->E->H) " ^ v ^ " gq)) 1 (iv " ^ v ^
      ") (\\x. x)" in
    let rq_actl v =
      "(hom_module_action ((Gv:W->E group) " ^ v ^
        ") (free_module (k:K ring) {i:num | i < 2}) " ^
      "(\\gq. (rb:H->(num->K)->num->K) ((iv:W->E->H) " ^ v ^
        " gq)) (\\gq. rb (iv "
        ^
        v ^ " gq)))" in
    let rq_acttw v =
      "(\\gq. hom_module_action (G:H group) " ^
      "(free_module (k:K ring) {i:num | i < 2}) " ^
      "(rb:H->(num->K)->num->K) rb ((iv:W->E->H) " ^ v ^ " gq))" in
    let rq_ad0 =
      "(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))"
      in
    let rq_h1l v n =
      "group_continuous_cohomology ((Gv:W->E group) " ^ v ^ ") (topv "
        ^ v ^ ") " ^
      rq_ad0 ^ " " ^ rq_actl v ^ " " ^ n in
    let rq_classes v =
      "{right_coset (subgroup_generated (FST(group_cochains ((Gv:W->E group) "
        ^
        v
        ^
      ") " ^ rq_ad0 ^ " 1)) (group_continuous_cocycles (Gv " ^ v ^
        ") (topv " ^ v ^
      ") " ^ rq_ad0 ^ " " ^ rq_actl v ^
        " 1)) (group_continuous_coboundaries (Gv " ^
      v ^ ") (topv " ^ v ^ ") " ^ rq_ad0 ^ " " ^ rq_actl v ^ " 1) " ^
      "(RESTRICTION (group_tuples (Gv " ^ v ^ ") 1) (\\t. c(t 0))) |c| " ^
      "c IN {d | d IN condition_cocycles (Gv " ^ v ^ ") 2 k (\\gq. rb (iv " ^ v
        ^
      " gq)) (pl:L->K) ((Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->" ^
      "(E->(num->K#K)->num->K#K)->bool) " ^
      v ^ ") /\\ !gq. gq IN group_carrier(Gv " ^ v ^ ") ==> module_trace k " ^
      "(free_module k {i | i < 2}) (d gq) = ring_0 k}}" in
    let rq_lc =
      "\\v:W. if v = vinf then group_carrier(FST(" ^ tb_hv "vinf" "1" ^
      ")) else (Ltb:W->(((num->E)->(num->K)->num->K)->bool)->bool) v" in
    let rq_has s tm = can
      (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
    let rq_ltprop th = is_forall(concl th) &&
      free_in `Ltb:W->(((num->E)->(num->K)->num->K)->bool)->bool` (concl th) &&
      rq_has "submodule" (concl th) in
    let rq_conv th = is_forall(concl th) &&
      (match fst(strip_forall(concl th)) with [_;_] -> true | _ -> false) &&
      rq_has "group_continuous_coboundaries" (concl th) in
    let rq_modfact th = is_forall(concl th) &&
      (match fst(strip_forall(concl th)) with [_;_] -> true | _ -> false) &&
      rq_has "module" (concl th) && not
        (rq_has "group_continuous_coboundaries" (concl th)) in
    let rq_resl v =
      "group_continuous_compatible_cohomology_map ((Gv:W->E group) " ^ v ^
      ") (topv " ^ v ^ ") " ^ rq_ad0 ^ " " ^ rq_actl v ^ " 1 ((iv:W->E->H) " ^
        v
        ^
      ") (\\x. x)" in
    let rq_clprop th = is_forall(concl th) &&
      rq_has "lift_condition_strict" (concl th) in
    let rq_seldet =
      "{y | y IN group_carrier(FST(" ^ tb_h1 ^
        ")) /\\ !v. v IN Sv DELETE vinf ==> " ^
      rq_resl "v" ^ " y IN " ^ rq_classes "v" ^ "}" in
    let rq_sellc =
      "{x | x IN group_carrier(FST(" ^ tb_h1 ^ ")) /\\ !v. v IN Sv ==> " ^
      tb_res "v" ^ " x IN (if v = vinf then group_carrier(FST(" ^ tb_hv
        "vinf" "1" ^
      ")) else (Ltb:W->(((num->E)->(num->K)->num->K)->bool)->bool) v)}" in
    (REPEAT GEN_TAC THEN STRIP_TAC) THEN
    (MP_TAC(ISPECL [`G:H group`; `top:H topology`; `2`; `k:K ring`;
      `rb:H->(num->K)->num->K`; `l:L ring`; `pl:L->K`; `delta:H->L`;
      `Gv:W->E group`; `topv:W->E topology`; `iv:W->E->H`;
      `Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool`;
      `Sv DELETE (vinf:W)`] LOCAL_CONDITIONS_SELMER_DET_TRACE_ZERO)) THEN
    (ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `profinite_group:E group->E topology->bool`))
            (concl th))) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "lift_condition_strict")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:K ring`;
        `FST(product_module (group_carrier((Gv:W->E group) v))
               (\gq. hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i | i < 2})))`;
        `SND(product_module (group_carrier((Gv:W->E group) v))
               (\gq. hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i | i < 2})))`;
        `condition_cocycles ((Gv:W->E group) v) 2 (k:K ring)
           (\gq. (rb:H->(num->K)->num->K) ((iv:W->E->H) v gq)) (pl:L->K)
           ((Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->
            bool)
              v)`] SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      DISCH_THEN(CHOOSE_THEN (ASSUME_TAC o CONJUNCT1))]) THEN
    (CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term
     ("!v n. v IN Sv UNION Q ==> " ^
      "group_continuous_cocycles ((Gv:W->E group) v) (topv v) " ^ rq_ad0 ^ " "
        ^
      rq_actl "v" ^ " n = group_continuous_cocycles (Gv v) (topv v) " ^ rq_ad0
        ^
      " " ^ rq_acttw "v" ^ " n /\\ " ^
      "group_continuous_coboundaries (Gv v) (topv v) " ^ rq_ad0 ^ " " ^
      rq_actl "v" ^ " n = group_continuous_coboundaries (Gv v) (topv v) " ^
      rq_ad0 ^ " " ^ rq_acttw "v" ^ " n /\\ " ^
      "group_continuous_cohomology (Gv v) (topv v) " ^ rq_ad0 ^ " " ^
      rq_actl "v" ^ " n = group_continuous_cohomology (Gv v) (topv v) " ^
      rq_ad0 ^ " " ^ rq_acttw "v" ^ " n"))
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ACTION_EQ THEN
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC HOM_MODULE_ACTION_PULLBACK THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `profinite_group:E group->E topology->bool`))
            (concl th))) THEN
      SIMP_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term
     ("!v. v IN Sv UNION Q ==> " ^
      "group_continuous_compatible_cohomology_map ((Gv:W->E group) v) " ^
      "(topv v) "
        ^
      rq_ad0 ^ " " ^ rq_actl "v" ^ " 1 ((iv:W->E->H) v) (\\x. x) = " ^
      "group_continuous_compatible_cohomology_map (Gv v) (topv v) " ^
      rq_ad0 ^ " " ^ rq_acttw "v" ^ " 1 (iv v) (\\x. x)"))
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; group_continuous_compatible_cohomology_map] THEN
      ASM_SIMP_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term
     ("?Ltb:W->(((num->E)->(num->K)->num->K)->bool)->bool. " ^
      "!v. v IN Sv DELETE vinf ==> submodule (k:K ring) (" ^ rq_h1l "v" "1" ^
      ") (Ltb v) /\\ module_dimension k (subgroup_generated (FST(" ^
      rq_h1l "v" "1" ^ ")) (Ltb v),SND(" ^ rq_h1l "v" "1" ^
      ")) <= (if v IN Zt then 0 else module_dimension k (" ^ rq_h1l "v" "0" ^
      ") + (if v = vp then 1 else 0)) /\\ " ^ rq_classes "v" ^
        " SUBSET Ltb v"))
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `v:W` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "lift_condition_strict")) (concl th))) THEN
      SMT_TAC[];
      ALL_TAC]) THEN
    (FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group]
      o
      check (fun th -> concl th =
             `profinite_group (G:H group) (top:H topology)`))) THEN
    (SUBGOAL_THEN
     `discrete_group_module k G top
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action (G:H group) (free_module k {i | i < 2}) rb rb)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term
     ("!v n. v IN Sv UNION Q ==> module (k:K ring) (" ^ tb_hv "v" "n" ^ ")"))
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `profinite_group:E group->E topology->bool`))
            (concl th))) THEN
      MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[]
        THEN
      MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
      MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
      ASM_REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[profinite_group];
      ALL_TAC]) THEN
    (MP_TAC(INST [parse_term rq_lc,
                 `Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool`]
           (SPEC_ALL TAYLOR_WILES_TANGENT_BOUND_Q_ZERO_GW)) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      (CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [X_GEN_TAC `v:W` THEN DISCH_TAC
        THEN
         SUBGOAL_THEN `(v:W) IN Sv DELETE vinf /\ (v:W) IN Sv UNION Q /\ ~(v =
           vinf)`
           STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
         ASM_REWRITE_TAC[] THEN
         FIRST_ASSUM(fun th -> if rq_has "greenberg_wiles_bound_q" (concl th)
           then
           MP_TAC(MP (SPEC `v:W` (CONJUNCT2(CONJUNCT2(MP (SPEC `1:num`
             (CONJUNCT1(GEN_REWRITE_RULE I [greenberg_wiles_bound_q] th)))
             (ARITH_RULE `(1:num) <= 2`))))) (ASSUME `(v:W) IN Sv UNION Q`))
           else NO_TAC) THEN
         FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
           SPECL [`v:W`; `1:num`] o check rq_modfact) THEN
         FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
           SPEC `v:W` o check rq_ltprop) THEN
         FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
           SPECL [`v:W`; `1:num`] o check rq_conv) THEN
         FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
           SPECL [`v:W`; `0:num`] o check rq_conv) THEN
         SIMP_TAC[ASSUME `(v:W) IN Zt`] THEN REPEAT STRIP_TAC THEN
         W(fun (_,w) ->
           let fx = rand(rand(rator(rand w))) in
           let x = rand fx in
           MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:K ring`; fx;
             mk_icomb(`SND:A#B->B`, x); lhs w]
             TWZ_TRIV))) THEN
         ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]; ALL_TAC]]
           THEN
       X_GEN_TAC `v:W` THEN STRIP_TAC THENL
     [SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o check
                      (fun th -> concl th = `v:W = vinf`)) THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME `(vinf:W) IN Sv UNION Q`) o
          SPECL [`vinf:W`; `1`] o check rq_modfact) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:K ring`;
          parse_term ("FST(" ^ tb_hv "vinf" "1" ^ ")");
          parse_term ("SND(" ^ tb_hv "vinf" "1" ^ ")")] SUBMODULE_CARRIER) THEN
        ASM_REWRITE_TAC[PAIR];
        SUBGOAL_THEN `(v:W) IN Sv DELETE vinf` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
          SPEC `v:W` o check rq_ltprop) THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
          SPECL [`v:W`; `1`] o check rq_conv) THEN
        SIMP_TAC[]];
      SUBGOAL_THEN `(v:W) IN Sv UNION Q /\ ~(v = vinf)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
        SPEC `v:W` o check rq_ltprop) THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPECL [`v:W`; `1`] o check rq_conv) THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPECL [`v:W`; `0`] o check rq_conv) THEN
      SIMP_TAC[ASSUME `~((v:W) IN Zt)`]]);
      ALL_TAC]) THEN
    (DISCH_TAC) THEN
    (SUBGOAL_THEN (parse_term
     ("!v. v IN Sv DELETE vinf ==> module (k:K ring) (" ^ rq_h1l "v" "1" ^
      ") /\\ module_homomorphism k (" ^ tb_h1 ^ "," ^ rq_h1l "v" "1" ^ ") (" ^
      rq_resl "v" ^ ") /\\ submodule k (" ^ rq_h1l "v" "1" ^ ") " ^
      rq_classes "v"))
    ASSUME_TAC THENL
     [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `profinite_group:E group->E topology->bool`))
            (concl th) && not (rq_has "discrete_group_module" (concl th))))
              THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
        SPEC `v:W` o check rq_clprop) THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group]
        o
        check (fun th -> concl th =
          `profinite_group ((Gv:W->E group) v) ((topv:W->E topology) v)`)) THEN
      SUBGOAL_THEN
       `discrete_group_module k ((Gv:W->E group) v) (topv v)
          (free_module (k:K ring) {i:num | i < 2})
          (\gq. (rb:H->(num->K)->num->K) ((iv:W->E->H) v gq))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
        MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
        ASM_REWRITE_TAC[ETA_AX];
        ALL_TAC] THEN
      SUBGOAL_THEN (parse_term
       ("discrete_group_module (k:K ring) ((Gv:W->E group) v) (topv v) " ^
        rq_ad0 ^ " " ^ rq_actl "v"))
      ASSUME_TAC THENL
       [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(Gv:W->E group) v`; `(topv:W->E topology) v`; `2`;
        `k:K ring`; `\gq. (rb:H->(num->K)->num->K) ((iv:W->E->H) v gq)`;
        `condition_cocycles ((Gv:W->E group) v) 2 (k:K ring)
           (\gq. (rb:H->(num->K)->num->K) ((iv:W->E->H) v gq)) (pl:L->K)
           ((Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->
            bool)
              v)`] TRACE_ZERO_LOCAL_CONDITION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`k:K ring`; `G:H group`; `top:H topology`; `(Gv:W->E group) v`;
          `(topv:W->E topology) v`; parse_term rq_ad0;
          `hom_module_action G (free_module (k:K ring) {i:num | i < 2})
             (rb:H->(num->K)->num->K) rb`;
          parse_term rq_ad0; parse_term (rq_actl "v");
          `(iv:W->E->H) v`; `\x:(num->K)->num->K. x`; `1`]
          GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
        REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC HOM_MODULE_ACTION_PULLBACK THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_1_SUBMODULE THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term ("module (k:K ring) (" ^ tb_h1 ^ ") /\\ " ^
      "FINITE(group_carrier(FST(" ^ tb_h1 ^ ")))"))
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(MP_TAC o SPEC `1` o CONJUNCT1 o
          GEN_REWRITE_RULE I [greenberg_wiles_bound_q]) THEN
        REWRITE_TAC[ARITH_RULE `(1:num) <= 2`] THEN SIMP_TAC[]];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term
                   ("submodule (k:K ring) (" ^ tb_h1 ^ ") " ^ rq_seldet))
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; parse_term tb_h1;
        parse_term ("\\v:W. " ^ rq_h1l "v" "1");
        parse_term ("\\v:W. " ^ rq_resl "v");
        parse_term ("\\v:W. " ^ rq_classes "v");
        `Sv DELETE (vinf:W)`] SUBMODULE_SELMER_SET) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term
     ("!v. v IN Sv ==> module_homomorphism (k:K ring) (" ^ tb_h1 ^ "," ^
      tb_hv "v" "1" ^ ") (" ^ tb_res "v" ^ ") /\\ submodule k (" ^
      tb_hv "v" "1" ^ ") (if v = vinf then group_carrier(FST(" ^
      tb_hv "vinf" "1" ^
        ")) else (Ltb:W->(((num->E)->(num->K)->num->K)->bool)->bool) v)"))
    ASSUME_TAC THENL
     [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
          SPEC `v:W` o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `profinite_group:E group->E topology->bool`))
              (concl th) && not (rq_has "discrete_group_module" (concl th))))
                THEN
        MP_TAC(ISPECL [`k:K ring`; `G:H group`; `top:H topology`;
          `(Gv:W->E group) v`; `(topv:W->E topology) v`; parse_term rq_ad0;
          `hom_module_action (G:H group) (free_module (k:K ring) {i:num | i <
            2})
             (rb:H->(num->K)->num->K) rb`;
          parse_term rq_ad0; parse_term (rq_acttw "v");
          `(iv:W->E->H) v`; `\x:(num->K)->num->K. x`; `1`]
          GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
        MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
        MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
        ASM_REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[profinite_group];
        COND_CASES_TAC THENL
         [FIRST_X_ASSUM(SUBST_ALL_TAC o check
                        (fun th -> concl th = `v:W = vinf`)) THEN
          MP_TAC(ISPECL [`k:K ring`;
            parse_term ("FST(" ^ tb_hv "vinf" "1" ^ ")");
            parse_term ("SND(" ^ tb_hv "vinf" "1" ^ ")")] SUBMODULE_CARRIER)
              THEN
          REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
          FIRST_ASSUM(MP_TAC o C MP (ASSUME `(vinf:W) IN Sv UNION Q`) o
            SPECL [`vinf:W`; `1`] o check rq_modfact) THEN SIMP_TAC[];
          SUBGOAL_THEN `(v:W) IN Sv DELETE vinf` ASSUME_TAC THENL
           [ASM_SMT_TAC[]; ALL_TAC] THEN
          FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
            SPEC `v:W` o check rq_ltprop) THEN
          FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
            SPECL [`v:W`; `1`] o check rq_conv) THEN
          SIMP_TAC[]]];
      ALL_TAC]) THEN
    (FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(topv:W->E topology) vinf`))) THEN
    (SUBGOAL_THEN (parse_term
                   ("submodule (k:K ring) (" ^ tb_h1 ^ ") " ^ rq_sellc))
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; parse_term tb_h1;
        parse_term ("\\v:W. " ^ tb_hv "v" "1");
        parse_term ("\\v:W. " ^ tb_res "v");
        parse_term ("\\v:W. if v = vinf then group_carrier(FST(" ^
          tb_hv "vinf" "1" ^
          ")) else (Ltb:W->(((num->E)->(num->K)->num->K)->bool)->bool) v");
        `Sv:W->bool`] SUBMODULE_SELMER_SET) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `v:W` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`v:W`; `1`] o check rq_modfact) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_UNION] THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term (rq_seldet ^ " SUBSET " ^ rq_sellc))
     ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `y:((num->H)->(num->K)->num->K)->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:W` THEN DISCH_TAC THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o check
                      (fun th -> concl th = `v:W = vinf`)) THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          CONJUNCT1
          o
          C MP (ASSUME `(vinf:W) IN Sv`) o SPEC `vinf:W` o check (fun th ->
            is_forall(concl th) && rq_has "module_homomorphism" (concl th) &&
            free_in `Ltb:W->(((num->E)->(num->K)->num->K)->bool)->bool`
              (concl th))) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `(v:W) IN Sv DELETE vinf /\ (v:W) IN Sv UNION Q`
          STRIP_ASSUME_TAC THENL
         [REWRITE_TAC[IN_DELETE; IN_UNION] THEN ASM_REWRITE_TAC[]; ALL_TAC]
           THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
          SPEC `v:W` o check rq_ltprop) THEN
        FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
          SPEC `v:W` o check (fun th -> is_forall(concl th) &&
            free_in `y:((num->H)->(num->K)->num->K)->bool` (concl th))) THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
          SPEC `v:W` o check (fun th -> is_forall(concl th) &&
            (match fst(strip_forall(concl th)) with [_] -> true | _ -> false)
              &&
            rq_has "group_continuous_compatible_cohomology_map" (concl th) &&
            not (rq_has "module_homomorphism" (concl th)) &&
            not (rq_has "submodule" (concl th)))) THEN
        DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
        DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN REWRITE_TAC[SUBSET]
          THEN
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC]) THEN
    (MATCH_MP_TAC(ARITH_RULE
      `!a b c d e:num. a <= b /\ c = d /\ b + d <= e ==> a + c <= e`) THEN
    EXISTS_TAC (parse_term
                ("module_dimension (k:K ring) (subgroup_generated (FST(" ^
      tb_h1 ^ ")) " ^ rq_sellc ^ ",SND(" ^ tb_h1 ^ "))")) THEN
    EXISTS_TAC (parse_term
      ("nsum (Zt:W->bool) (\\v. module_dimension (k:K ring) (" ^
      tb_hv "v" "0" ^ "))")) THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `v:W` THEN DISCH_TAC THEN
       REWRITE_TAC[] THEN
      SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL [ASM SET_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPECL [`v:W`; `0:num`] o check rq_conv) THEN
      SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC]]) THEN
    (MP_TAC(ISPECL [`k:K ring`;
      parse_term ("subgroup_generated (FST(" ^ tb_h1 ^ ")) " ^ rq_seldet);
      parse_term ("SND(" ^ tb_h1 ^ ")");
      parse_term ("subgroup_generated (FST(" ^ tb_h1 ^ ")) " ^ rq_sellc);
      parse_term ("SND(" ^ tb_h1 ^ ")");
      `\x:((num->H)->(num->K)->num->K)->bool. x`]
      MODULE_DIMENSION_KERNEL_TRIVIAL_LE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR] THEN NO_TAC)
      THEN
    TRY(MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
          MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC (parse_term ("group_carrier(FST(" ^ tb_h1 ^ "))")) THEN
          ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]] THEN
          NO_TAC) THEN
    TRY(SIMP_TAC[] THEN NO_TAC) THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; parse_term tb_h1; parse_term tb_h1;
        parse_term rq_seldet; `\x:((num->H)->(num->K)->num->K)->bool. x`]
        MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBMODULE_IMP_SUBGROUP;
                   IMAGE_ID; FST] THEN
      REWRITE_TAC[IMAGE_I; I_DEF] THEN ASM_REWRITE_TAC[]]) THEN
    (MP_TAC(ISPECL [`k:K ring`; parse_term ("FST(" ^ tb_h1 ^ ")");
      parse_term ("SND(" ^ tb_h1 ^ ")"); parse_term rq_seldet]
      SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* Generators: if the points of r in the dual numbers over lb inject into    *)
(* the deformations of the tangent space and #Q <= n + the sum over Zt of    *)
(* h^0(Gv v,ad0), then n elements of the maximal ideal of r generate it      *)
(* topologically over lb (the Selmer set has at most (#k)^n elements;        *)
(* POWSER_EXTEND_SURJECTIVE_TANGENT_CARD of FLT/powsertangent.ml).           *)
(* ------------------------------------------------------------------------- *)

let TAYLOR_WILES_BLOC_GENERATORS_GW =
  let tb_h1 =
    "group_continuous_cohomology (G:H group) (top:H topology) " ^
    "(trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) " ^
    "(hom_module_action G (free_module k {i | i < 2}) " ^
    "(rb:H->(num->K)->num->K) rb) 1" in
  let tb_hv v n =
    "group_continuous_cohomology ((Gv:W->E group) " ^ v ^ ") (topv " ^ v ^
    ") (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) " ^
    "(\\gq. hom_module_action (G:H group) (free_module k {i | i < 2}) " ^
    "(rb:H->(num->K)->num->K) rb ((iv:W->E->H) " ^ v ^ " gq)) " ^ n in
  let rq_actl v =
    "(hom_module_action ((Gv:W->E group) " ^ v ^
      ") (free_module (k:K ring) {i:num | i < 2}) " ^
    "(\\gq. (rb:H->(num->K)->num->K) ((iv:W->E->H) " ^ v ^
      " gq)) (\\gq. rb (iv " ^
      v ^ " gq)))" in
  let rq_acttw v =
    "(\\gq. hom_module_action (G:H group) " ^
    "(free_module (k:K ring) {i:num | i < 2}) " ^
    "(rb:H->(num->K)->num->K) rb ((iv:W->E->H) " ^ v ^ " gq))" in
  let rq_ad0 = "(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))"
    in
  let rq_h1l v n =
    "group_continuous_cohomology ((Gv:W->E group) " ^ v ^ ") (topv "
      ^ v ^ ") " ^
    rq_ad0 ^ " " ^ rq_actl v ^ " " ^ n in
  let rq_classes v =
    "{right_coset (subgroup_generated (FST(group_cochains ((Gv:W->E group) " ^
      v
      ^
    ") " ^ rq_ad0 ^ " 1)) (group_continuous_cocycles (Gv " ^ v ^
      ") (topv " ^ v ^
    ") " ^ rq_ad0 ^ " " ^ rq_actl v ^
      " 1)) (group_continuous_coboundaries (Gv " ^
    v ^ ") (topv " ^ v ^ ") " ^ rq_ad0 ^ " " ^ rq_actl v ^ " 1) " ^
    "(RESTRICTION (group_tuples (Gv " ^ v ^ ") 1) (\\t. c(t 0))) |c| " ^
    "c IN {d | d IN condition_cocycles (Gv " ^ v ^ ") 2 k (\\gq. rb (iv " ^ v ^
    " gq)) (pl:L->K) ((Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->" ^
    "(E->(num->K#K)->num->K#K)->bool) " ^
    v ^ ") /\\ !gq. gq IN group_carrier(Gv " ^ v ^ ") ==> module_trace k " ^
    "(free_module k {i | i < 2}) (d gq) = ring_0 k}}" in
  let rq_lc =
    "\\v:W. if v = vinf then group_carrier(FST(" ^ tb_hv "vinf" "1" ^
    ")) else (Ltb:W->(((num->E)->(num->K)->num->K)->bool)->bool) v" in
  let rq_has s tm = can
    (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let rq_ltprop th = is_forall(concl th) &&
    free_in `Ltb:W->(((num->E)->(num->K)->num->K)->bool)->bool` (concl th) &&
    rq_has "submodule" (concl th) in
  let rq_conv th = is_forall(concl th) &&
    (match fst(strip_forall(concl th)) with [_;_] -> true | _ -> false) &&
    rq_has "group_continuous_coboundaries" (concl th) in
  let rq_modfact th = is_forall(concl th) &&
    (match fst(strip_forall(concl th)) with [_;_] -> true | _ -> false) &&
    rq_has "module" (concl th) && not
      (rq_has "group_continuous_coboundaries" (concl th)) in
  let rq_resl v =
    "group_continuous_compatible_cohomology_map ((Gv:W->E group) " ^ v ^
    ") (topv " ^ v ^ ") " ^ rq_ad0 ^ " " ^ rq_actl v ^ " 1 ((iv:W->E->H) " ^ v
      ^
    ") (\\x. x)" in
  let rq_clprop th = is_forall(concl th) &&
    rq_has "lift_condition_strict" (concl th) in
  let rq_seldet =
    "{y | y IN group_carrier(FST(" ^ tb_h1 ^
      ")) /\\ !v. v IN Sv DELETE vinf ==> " ^
    rq_resl "v" ^ " y IN " ^ rq_classes "v" ^ "}" in
  let TWZ_TRIV = prove
   (`!(k:K ring) (M:B group) (e:K->B->B) L.
          field k /\ module k (M,e) /\ FINITE(group_carrier M) /\
          submodule k (M,e) L /\ module_dimension k (subgroup_generated M L,e)
            <= 0
          ==> L = {group_id M}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `subgroup_generated (M:B group) L`; `e:K->B->B`]
      MODULE_DIMENSION_ZERO_TRIVIAL) THEN
    SUBGOAL_THEN `(L:B->bool) subgroup_of M` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `M:B group`; `e:K->B->B`; `L:B->bool`]
        SUBMODULE_IMP_SUBGROUP) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONJUNCT2
      SUBGROUP_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `module (k:K ring) (subgroup_generated (M:B group) L,e)`
      ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN ASM_REWRITE_TAC[]
      THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(M:B group)` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]) in
  let TWBG_SEL =
    let th = TAYLOR_WILES_TANGENT_SPACE_Q_ZERO_GW in
    let vs,bod = strip_forall(concl th) in
    prove
     (list_mk_forall(vs,mk_imp(fst(dest_imp bod),parse_term
       ("module (k:K ring) (" ^ tb_h1 ^ ") /\\ FINITE(group_carrier(FST(" ^
        tb_h1 ^ "))) /\\ submodule k (" ^ tb_h1 ^ ") " ^ rq_seldet))),
    (REPEAT GEN_TAC THEN STRIP_TAC) THEN
    (MP_TAC(ISPECL [`G:H group`; `top:H topology`; `2`; `k:K ring`;
      `rb:H->(num->K)->num->K`; `l:L ring`; `pl:L->K`; `delta:H->L`;
      `Gv:W->E group`; `topv:W->E topology`; `iv:W->E->H`;
      `Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool`;
      `Sv DELETE (vinf:W)`] LOCAL_CONDITIONS_SELMER_DET_TRACE_ZERO)) THEN
    (ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `profinite_group:E group->E topology->bool`))
            (concl th))) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "lift_condition_strict")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:K ring`;
        `FST(product_module (group_carrier((Gv:W->E group) v))
               (\gq. hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i | i < 2})))`;
        `SND(product_module (group_carrier((Gv:W->E group) v))
               (\gq. hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i | i < 2})))`;
        `condition_cocycles ((Gv:W->E group) v) 2 (k:K ring)
           (\gq. (rb:H->(num->K)->num->K) ((iv:W->E->H) v gq)) (pl:L->K)
           ((Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->
            bool)
              v)`] SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      DISCH_THEN(CHOOSE_THEN (ASSUME_TAC o CONJUNCT1))]) THEN
    (SUBGOAL_THEN (parse_term
     ("!v n. v IN Sv UNION Q ==> " ^
      "group_continuous_cocycles ((Gv:W->E group) v) (topv v) " ^ rq_ad0 ^ " "
        ^
      rq_actl "v" ^ " n = group_continuous_cocycles (Gv v) (topv v) " ^ rq_ad0
        ^
      " " ^ rq_acttw "v" ^ " n /\\ " ^
      "group_continuous_coboundaries (Gv v) (topv v) " ^ rq_ad0 ^ " " ^
      rq_actl "v" ^ " n = group_continuous_coboundaries (Gv v) (topv v) " ^
      rq_ad0 ^ " " ^ rq_acttw "v" ^ " n /\\ " ^
      "group_continuous_cohomology (Gv v) (topv v) " ^ rq_ad0 ^ " " ^
      rq_actl "v" ^ " n = group_continuous_cohomology (Gv v) (topv v) " ^
      rq_ad0 ^ " " ^ rq_acttw "v" ^ " n"))
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ACTION_EQ THEN
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC HOM_MODULE_ACTION_PULLBACK THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `profinite_group:E group->E topology->bool`))
            (concl th))) THEN
      SIMP_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term
     ("!v. v IN Sv UNION Q ==> " ^
      "group_continuous_compatible_cohomology_map ((Gv:W->E group) v) " ^
      "(topv v) "
        ^
      rq_ad0 ^ " " ^ rq_actl "v" ^ " 1 ((iv:W->E->H) v) (\\x. x) = " ^
      "group_continuous_compatible_cohomology_map (Gv v) (topv v) " ^
      rq_ad0 ^ " " ^ rq_acttw "v" ^ " 1 (iv v) (\\x. x)"))
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; group_continuous_compatible_cohomology_map] THEN
      ASM_SIMP_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term
     ("?Ltb:W->(((num->E)->(num->K)->num->K)->bool)->bool. " ^
      "!v. v IN Sv DELETE vinf ==> submodule (k:K ring) (" ^ rq_h1l "v" "1" ^
      ") (Ltb v) /\\ module_dimension k (subgroup_generated (FST(" ^
      rq_h1l "v" "1" ^ ")) (Ltb v),SND(" ^ rq_h1l "v" "1" ^
      ")) <= (if v IN Zt then 0 else module_dimension k (" ^ rq_h1l "v" "0" ^
      ") + (if v = vp then 1 else 0)) /\\ " ^ rq_classes "v" ^
        " SUBSET Ltb v"))
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `v:W` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "lift_condition_strict")) (concl th))) THEN
      SMT_TAC[];
      ALL_TAC]) THEN
    (FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group]
      o
      check (fun th -> concl th =
             `profinite_group (G:H group) (top:H topology)`))) THEN
    (SUBGOAL_THEN
     `discrete_group_module k G top
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action (G:H group) (free_module k {i | i < 2}) rb rb)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term
     ("!v n. v IN Sv UNION Q ==> module (k:K ring) (" ^ tb_hv "v" "n" ^ ")"))
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `profinite_group:E group->E topology->bool`))
            (concl th))) THEN
      MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[]
        THEN
      MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
      MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
      ASM_REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[profinite_group];
      ALL_TAC]) THEN
    (MP_TAC(INST [parse_term rq_lc,
                 `Lc:W->(((num->E)->(num->K)->num->K)->bool)->bool`]
           (SPEC_ALL TAYLOR_WILES_TANGENT_BOUND_Q_ZERO_GW)) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      (CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [X_GEN_TAC `v:W` THEN DISCH_TAC
        THEN
         SUBGOAL_THEN `(v:W) IN Sv DELETE vinf /\ (v:W) IN Sv UNION Q /\ ~(v =
           vinf)`
           STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
         ASM_REWRITE_TAC[] THEN
         FIRST_ASSUM(fun th -> if rq_has "greenberg_wiles_bound_q" (concl th)
           then
           MP_TAC(MP (SPEC `v:W` (CONJUNCT2(CONJUNCT2(MP (SPEC `1:num`
             (CONJUNCT1(GEN_REWRITE_RULE I [greenberg_wiles_bound_q] th)))
             (ARITH_RULE `(1:num) <= 2`))))) (ASSUME `(v:W) IN Sv UNION Q`))
           else NO_TAC) THEN
         FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
           SPECL [`v:W`; `1:num`] o check rq_modfact) THEN
         FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
           SPEC `v:W` o check rq_ltprop) THEN
         FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
           SPECL [`v:W`; `1:num`] o check rq_conv) THEN
         FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
           SPECL [`v:W`; `0:num`] o check rq_conv) THEN
         SIMP_TAC[ASSUME `(v:W) IN Zt`] THEN REPEAT STRIP_TAC THEN
         W(fun (_,w) ->
           let fx = rand(rand(rator(rand w))) in
           let x = rand fx in
           MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:K ring`; fx;
             mk_icomb(`SND:A#B->B`, x); lhs w]
             TWZ_TRIV))) THEN
         ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]; ALL_TAC]]
           THEN
       X_GEN_TAC `v:W` THEN STRIP_TAC THENL
     [SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o check
                      (fun th -> concl th = `v:W = vinf`)) THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME `(vinf:W) IN Sv UNION Q`) o
          SPECL [`vinf:W`; `1`] o check rq_modfact) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:K ring`;
          parse_term ("FST(" ^ tb_hv "vinf" "1" ^ ")");
          parse_term ("SND(" ^ tb_hv "vinf" "1" ^ ")")] SUBMODULE_CARRIER) THEN
        ASM_REWRITE_TAC[PAIR];
        SUBGOAL_THEN `(v:W) IN Sv DELETE vinf` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
          SPEC `v:W` o check rq_ltprop) THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
          SPECL [`v:W`; `1`] o check rq_conv) THEN
        SIMP_TAC[]];
      SUBGOAL_THEN `(v:W) IN Sv UNION Q /\ ~(v = vinf)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
        SPEC `v:W` o check rq_ltprop) THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPECL [`v:W`; `1`] o check rq_conv) THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPECL [`v:W`; `0`] o check rq_conv) THEN
      SIMP_TAC[ASSUME `~((v:W) IN Zt)`]]);
      ALL_TAC]) THEN
    (DISCH_TAC) THEN
    (SUBGOAL_THEN (parse_term
     ("!v. v IN Sv DELETE vinf ==> module (k:K ring) (" ^ rq_h1l "v" "1" ^
      ") /\\ module_homomorphism k (" ^ tb_h1 ^ "," ^ rq_h1l "v" "1" ^ ") (" ^
      rq_resl "v" ^ ") /\\ submodule k (" ^ rq_h1l "v" "1" ^ ") " ^
      rq_classes "v"))
    ASSUME_TAC THENL
     [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(v:W) IN Sv UNION Q` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv UNION Q`) o
        SPEC `v:W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `profinite_group:E group->E topology->bool`))
            (concl th) && not (rq_has "discrete_group_module" (concl th))))
              THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(v:W) IN Sv DELETE vinf`) o
        SPEC `v:W` o check rq_clprop) THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group]
        o
        check (fun th -> concl th =
          `profinite_group ((Gv:W->E group) v) ((topv:W->E topology) v)`)) THEN
      SUBGOAL_THEN
       `discrete_group_module k ((Gv:W->E group) v) (topv v)
          (free_module (k:K ring) {i:num | i < 2})
          (\gq. (rb:H->(num->K)->num->K) ((iv:W->E->H) v gq))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
        MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
        ASM_REWRITE_TAC[ETA_AX];
        ALL_TAC] THEN
      SUBGOAL_THEN (parse_term
       ("discrete_group_module (k:K ring) ((Gv:W->E group) v) (topv v) " ^
        rq_ad0 ^ " " ^ rq_actl "v"))
      ASSUME_TAC THENL
       [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(Gv:W->E group) v`; `(topv:W->E topology) v`; `2`;
        `k:K ring`; `\gq. (rb:H->(num->K)->num->K) ((iv:W->E->H) v gq)`;
        `condition_cocycles ((Gv:W->E group) v) 2 (k:K ring)
           (\gq. (rb:H->(num->K)->num->K) ((iv:W->E->H) v gq)) (pl:L->K)
           ((Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->
            bool)
              v)`] TRACE_ZERO_LOCAL_CONDITION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`k:K ring`; `G:H group`; `top:H topology`; `(Gv:W->E group) v`;
          `(topv:W->E topology) v`; parse_term rq_ad0;
          `hom_module_action G (free_module (k:K ring) {i:num | i < 2})
             (rb:H->(num->K)->num->K) rb`;
          parse_term rq_ad0; parse_term (rq_actl "v");
          `(iv:W->E->H) v`; `\x:(num->K)->num->K. x`; `1`]
          GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
        REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC HOM_MODULE_ACTION_PULLBACK THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_1_SUBMODULE THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term ("module (k:K ring) (" ^ tb_h1 ^ ") /\\ " ^
      "FINITE(group_carrier(FST(" ^ tb_h1 ^ ")))"))
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(MP_TAC o SPEC `1` o CONJUNCT1 o
          GEN_REWRITE_RULE I [greenberg_wiles_bound_q]) THEN
        REWRITE_TAC[ARITH_RULE `(1:num) <= 2`] THEN SIMP_TAC[]];
      ALL_TAC]) THEN
    (SUBGOAL_THEN (parse_term
                   ("submodule (k:K ring) (" ^ tb_h1 ^ ") " ^ rq_seldet))
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; parse_term tb_h1;
        parse_term ("\\v:W. " ^ rq_h1l "v" "1");
        parse_term ("\\v:W. " ^ rq_resl "v");
        parse_term ("\\v:W. " ^ rq_classes "v");
        `Sv DELETE (vinf:W)`] SUBMODULE_SELMER_SET) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC]) THEN
    ASM_REWRITE_TAC[]) in
  let TWBG_CNT2 = prove
   (`!(f0:A->B) s t (f:C->B) u.
          BIJ f0 s t ==> INJ f u t ==> FINITE s
          ==> FINITE u /\ CARD u <= CARD s`,
    REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; SURJ; INJ] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `t = IMAGE (f0:A->B) s` SUBST_ALL_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(IMAGE (f:C->B) u)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `IMAGE (f0:A->B) s` THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(u:C->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `CARD(IMAGE (f:C->B) u)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
      TRANS_TAC LE_TRANS `CARD(IMAGE (f0:A->B) s)` THEN
      ASM_SIMP_TAC[CARD_IMAGE_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN ASM SET_TAC[]]) in
  let sel = rq_seldet and h1 = tb_h1 in
  prove
   (`!(k:K ring) (G:H group) (top:H topology) (Gv:W->E group) topv (iv:W->E->H)
         Sv Q vp vinf (rb:H->(num->K)->num->K) (Ms:Y group#(K->Y->Y))
           (acts:H->Y->Y)
         L Lsd Iq frob qn (c:E) l (pl:L->K) (delta:H->L) (Zt:W->bool)
         (Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool)
         (lb:C ring) (pb:C->K) (r:A ring) (hb:C->A) (p:A->K) n.
          field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides 2) /\
          Zt SUBSET Sv DELETE vinf /\ ~(vp IN Zt) /\
          profinite_group G top /\
          discrete_group_module k G top (free_module k {i:num | i < 2}) rb /\
          (!f. group_module_homomorphism k G
                 (free_module k {i:num | i < 2},free_module k {i | i < 2})
                 (rb,rb) f
               ==> ?lam. lam IN ring_carrier k /\
                         !y. y IN group_carrier(FST(free_module k {i | i < 2}))
                             ==> f y = SND(free_module k {i | i < 2}) lam y) /\
          discrete_group_module k G top Ms acts /\
          FINITE Sv /\ FINITE Q /\ DISJOINT Sv Q /\
          vp IN Sv /\ vinf IN Sv /\ ~(vp = vinf) /\
          (!v. v IN Sv UNION Q
               ==> profinite_group (Gv v) (topv v) /\
                   group_homomorphism(Gv v,G) (iv v) /\
                   continuous_map (topv v,top) (iv v)) /\
          (!v. v IN Sv
               ==> L v = {group_id(FST(group_continuous_cohomology (Gv v) (topv
                 v)
                            (trace_zero_module k (free_module k {i | i < 2}))
                            (\gq. hom_module_action G (free_module k {i | i <
                              2})
                                   rb rb (iv v gq)) 1))} /\
                   Lsd v = group_carrier(FST(group_continuous_cohomology (Gv v)
                            (topv v) Ms (\gq. acts(iv v gq)) 1))) /\
          (!v. v IN Q
               ==> L v = group_carrier(FST(group_continuous_cohomology (Gv v)
                           (topv v)
                           (trace_zero_module k (free_module k {i | i < 2}))
                           (\gq. hom_module_action G (free_module k {i | i <
                             2})
                                  rb rb (iv v gq)) 1)) /\
                   Lsd v = {group_id(FST(group_continuous_cohomology (Gv v)
                     (topv
                     v)
                             Ms (\gq. acts(iv v gq)) 1))}) /\
          c IN group_carrier(Gv vinf) /\
          (!gq. gq IN group_carrier(Gv vinf) ==> gq = group_id(Gv vinf) \/ gq =
            c)
            /\
          topv vinf = discrete_topology(group_carrier(Gv vinf)) /\
          module_det k (free_module k {i | i < 2}) (rb(iv vinf c)) =
          ring_neg k (ring_1 k) /\
          (!v. v IN Q
               ==> tame_local_structure (Gv v,topv v) (Iq v) (frob v) (qn v) /\
                   ring_of_num k (qn v) = ring_1 k /\
                   (!gq x. gq IN Iq v /\
                          x IN group_carrier(FST(free_module k {i | i < 2}))
                          ==> rb(iv v gq) x = x) /\
                   ~(?a. a IN ring_carrier k /\
                         !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                             ==> rb(iv v (frob v)) x =
                                 SND(free_module k {i | i < 2}) a x)) /\
          greenberg_wiles_bound_q k (G,top) (Gv,topv,iv) (Sv UNION Q,vp,vinf)
            (trace_zero_module k (free_module k {i | i < 2}),
             hom_module_action G (free_module k {i | i < 2}) rb rb)
            (Ms,acts) L Lsd /\
          residue_map (l,k) pl /\
          (!gq. gq IN group_carrier G ==> delta gq IN ring_carrier l) /\
          (!gq. gq IN group_carrier G
               ==> module_det k (free_module k {i | i < 2}) (rb gq) = pl(delta
                 gq))
                 /\
          (!v. v IN Sv DELETE vinf
               ==> lift_condition_strict (Gv v) 2 k (\gq. rb (iv v gq))
                 (l,pl) (Qv v) /\
                   submodule k
                     (product_module (group_carrier(Gv v))
                      (\gq. (hom_module k
                            (free_module k {i | i < 2},free_module k {i | i <
                              2}))))
                     (condition_cocycles (Gv v) 2 k (\gq. rb (iv v gq)) pl (Qv
                       v))
                       /\
                   principal_crossed_homomorphisms (Gv v)
                     (hom_module k (free_module k {i | i < 2},free_module k
                                    {i | i < 2}))
                     (hom_module_action (Gv v) (free_module k {i | i < 2})
                        (\gq. rb (iv v gq)) (\gq. rb (iv v gq)))
                   SUBSET condition_cocycles (Gv v) 2 k (\gq. rb (iv v gq))
                     pl (Qv v) /\
                   condition_cocycles (Gv v) 2 k (\gq. rb (iv v gq)) pl (Qv v)
                   SUBSET continuous_crossed_homomorphisms (Gv v) (topv v)
                     (hom_module k (free_module k {i | i < 2},free_module k
                                    {i | i < 2}))
                     (hom_module_action (Gv v) (free_module k {i | i < 2})
                        (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) /\
                   ?Ltb. submodule k (group_continuous_cohomology (Gv v) (topv
                     v)
                      (trace_zero_module k (free_module k {i | i < 2}))
                      (hom_module_action (Gv v) (free_module k {i | i < 2})
                        (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1) Ltb /\
                        module_dimension k
                          (subgroup_generated
                           (FST(group_continuous_cohomology (Gv v) (topv v)
                      (trace_zero_module k (free_module k {i | i < 2}))
                      (hom_module_action (Gv v) (free_module k {i | i < 2})
                        (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1)) Ltb,
                           SND(group_continuous_cohomology (Gv v) (topv v)
                      (trace_zero_module k (free_module k {i | i < 2}))
                      (hom_module_action (Gv v) (free_module k {i | i < 2})
                        (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1)) <=
                        (if v IN Zt then 0 else
                        module_dimension k
                          (group_continuous_cohomology (Gv v) (topv v)
                      (trace_zero_module k (free_module k {i | i < 2}))
                      (hom_module_action (Gv v) (free_module k {i | i < 2})
                        (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 0) +
                        (if v = vp then 1 else 0)) /\
                        {right_coset
                        (subgroup_generated
                         (FST(group_cochains (Gv v)
                              (trace_zero_module k (free_module k {i | i < 2}))
                                1))
                           (group_continuous_cocycles (Gv v) (topv v)
                            (trace_zero_module k (free_module k {i | i < 2}))
                              (hom_module_action (Gv v) (free_module k {i | i <
                                2})
                        (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1))
                        (group_continuous_coboundaries (Gv v) (topv v)
                         (trace_zero_module k (free_module k {i | i < 2}))
                           (hom_module_action (Gv v) (free_module k {i | i <
                             2})
                        (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 1)
                        (RESTRICTION (group_tuples (Gv v) 1) (\t. c(t 0))) |c|
                       c IN {d | d IN condition_cocycles (Gv v) 2 k (\gq. rb
                         (iv
                         v
                         gq))
                             pl (Qv v) /\
                                !gq. gq IN group_carrier(Gv v)
                                    ==> module_trace k
                                      (free_module k {i | i < 2}) (d gq) =
                                        ring_0 k}} SUBSET Ltb) /\
          module_dimension k
            (subgroup_generated (FST(group_continuous_cohomology G top Ms acts
              1))
               {y | y IN group_carrier(FST(group_continuous_cohomology G top
                                           Ms acts 1)) /\
                    !v. v IN Sv UNION Q
                        ==> group_continuous_compatible_cohomology_map
                          (Gv v) (topv v) Ms
                        (\gq. acts(iv v gq)) 1 (iv v) (\x. x) y IN Lsd v},
             SND(group_continuous_cohomology G top Ms acts 1)) = 0 /\
          residue_map (lb,k) pb /\ adically_complete lb (ring_kernel (lb,k) pb)
            /\
          noetherian_ring r /\ residue_map (r,k) p /\
          adically_complete r (ring_kernel (r,k) p) /\
          ring_homomorphism(lb,r) hb /\
          (!x. x IN ring_carrier lb ==> p(hb x) = pb x) /\
          (?f. INJ f
             {gq | gq IN EXTENSIONAL (ring_carrier r) /\
                       ring_homomorphism(r,dual_numbers_ring k) gq /\
                       (!x. x IN ring_carrier r ==> FST(gq x) = p x) /\
                       (!x. x IN ring_carrier lb ==> gq(hb x) = (pb x,ring_0
                         k))}
             (deformations_cond G 2 k rb
                   (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)
                   (\x rho. fixed_determinant G 2 delta x rho /\
                            family_condition (Sv DELETE vinf)
                              (\v. restriction_condition (iv v) (Qv v)) x rho
                                /\
                            kernel_condition G 2
                              {h | h subgroup_of G /\ open_in top h} x rho)))
                                /\
          CARD Q <= n + nsum Zt (\v.
                        module_dimension k
                          (group_continuous_cohomology (Gv v) (topv v)
                      (trace_zero_module k (free_module k {i | i < 2}))
                      (hom_module_action (Gv v) (free_module k {i | i < 2})
                        (\gq. rb (iv v gq)) (\gq. rb (iv v gq))) 0))
          ==> ?x:num->A.
                (!i. i < n
                     ==> x i IN ring_kernel (r,k) p) /\
                IMAGE (powser_extend (lb,r) (ring_kernel (r,k) p) hb x)
                  (ring_carrier(powser_ring lb {i:num | i < n})) =
                ring_carrier r`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      let a0,x0 = chop_list (length cs - 9) cs in
      let a = end_itlist CONJ a0 in
      MP_TAC(MP (SPEC_ALL TAYLOR_WILES_TANGENT_SPACE_Q_ZERO_GW) a) THEN
      MP_TAC(MP (SPEC_ALL TWBG_SEL) a) THEN
      MAP_EVERY ASSUME_TAC (el 0 a0 :: el 1 a0 :: x0)) THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CHOOSE_THEN ASSUME_TAC) ASSUME_TAC) THEN
    MATCH_MP_TAC(ISPECL [`lb:C ring`; `k:K ring`; `pb:C->K`; `r:A ring`;
      `hb:C->A`; `p:A->K`; `n:num`] POWSER_EXTEND_SURJECTIVE_TANGENT_CARD) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(CHOOSE_THEN ASSUME_TAC o check (is_exists o concl)) THEN
    SUBGOAL_THEN (parse_term ("FINITE " ^ sel)) ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC (parse_term ("group_carrier(FST(" ^ h1 ^ "))")) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SMT_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun tb -> FIRST_ASSUM(fun ti ->
      MP_TAC(MATCH_MP (MATCH_MP TWBG_CNT2 tb) ti))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (parse_term ("CARD " ^ sel)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN (parse_term (sel ^ " subgroup_of FST(" ^ h1 ^ ")"))
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; parse_term ("FST(" ^ h1 ^ ")");
        parse_term ("SND(" ^ h1 ^ ")"); parse_term sel]
        SUBMODULE_IMP_SUBGROUP) THEN ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    SUBGOAL_THEN (parse_term ("module (k:K ring) (subgroup_generated (FST(" ^
      h1 ^ ")) " ^ sel ^ ",SND(" ^ h1 ^ "))")) ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; parse_term ("FST(" ^ h1 ^ ")");
        parse_term ("SND(" ^ h1 ^ ")"); parse_term sel] MODULE_SUBMODULE) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; parse_term ("(subgroup_generated (FST(" ^
      h1 ^ ")) " ^ sel ^ ",SND(" ^ h1 ^ "))")] CARD_MODULE_DIMENSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE
       THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
    SUBGOAL_THEN `~(CARD(ring_carrier(k:K ring)) = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[RING_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LE_EXP] THEN DISJ2_TAC THEN ASM_ARITH_TAC);;

the_interface := twcountgw_saved_interface;;
type_invention_error := twcountgw_saved_tie;;
