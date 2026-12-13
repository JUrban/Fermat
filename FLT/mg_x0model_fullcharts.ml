(* ========================================================================= *)
(* The full charts of X_0(N q) at a prime q not dividing N: the two charts   *)
(* of a model with their domains extended over the places fixed by the       *)
(* square of Frobenius that are not supersingular; the statement on them is  *)
(* reduced here to its obligations.                                          *)
(*                                                                           *)
(* The charts of a model (X0NQ_COMPONENT_CHART_FST, _SND) have the places of *)
(* strict type as domain and every place of the residue curve fixed by the   *)
(* square of Frobenius as a node. Here the domains are extended over         *)
(* the fixed places that are not supersingular: over an affine one by the    *)
(* places where the modular unit Delta(z)/Delta(q z) has a value that is a   *)
(* unit of v (first chart) or not (second chart); over a cusp by the         *)
(* places of the infinity side (first chart) or of the zero side (second     *)
(* chart).                                                                   *)
(*                                                                           *)
(* Contents:                                                                 *)
(* - FRAG_OF_FUNCTION: the divisor of a function with                        *)
(*   finitely many zeros and poles as a frag, and its images as sums;        *)
(* - the new parts of the domains are x0nq_fixed_dom_fst, x0nq_fixed_dom_snd *)
(*   of FLT/mg_x0model_doms.ml;                                              *)
(* - X0NQ_ORDER_LAW_FIXED_SUM, X0NQ_CUSP_LAW_INFTY_SUM, _ZERO_SUM: the laws  *)
(*   of a model as sums over fibres;                                         *)
(* - X0NQ_FULL_CHARTS_JOIN: the statement from the degree laws on the new    *)
(*   fibres, coordinates and the partition of the places;                    *)
(* - X0NQ_FULL_CHARTS_AFFINE: the degree laws of both charts over an affine  *)
(*   place fixed by the square of Frobenius, from facts on the modular       *)
(*   unit, coordinates and the two reductions (CHART_FIBRE_SPLIT);           *)
(* - X0NQ_FULL_CHARTS_CUSP_FST, _CUSP_SND: the degree law over a fixed cusp  *)
(*   from the cusp laws (CHART_FIBRE_ONE_SIDED).                             *)
(* The statement on the full charts itself is not reached in this file:      *)
(* what remains is the antecedents of these four theorems.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "FLT/mg_x0node_charts.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_attach.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_fst.ml";;
needs "FLT/mg_x0model_fibres.ml";;
needs "FLT/mg_x0model_doms.ml";;

let mg_x0model_fullcharts_saved_interface = !the_interface;;
prioritize_num();;
let mg_x0model_fullcharts_saved_tie = !type_invention_error;;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* A function n on a set pl with finitely many nonzero values is the         *)
(* coefficient function of a frag d over pl; the image of d under a map r of *)
(* the generators, and of a filter of d, are sums of n over fibres of r.     *)
let FRAG_OF_FUNCTION = prove
 (`!(pl:A->bool) (n:A->int).
        FINITE {x | x IN pl /\ ~(n x = &0)}
        ==> ?d. d IN group_carrier(free_abelian_group pl) /\
                (!x. x IN pl ==> dest_frag d x = n x) /\
                (!(r:A->B) y.
                     dest_frag (frag_extend (frag_of o r) d) y =
                     isum {x | x IN pl /\ r x = y /\ ~(n x = &0)} n) /\
                (!(p:A->bool) (r:A->B) y.
                     dest_frag
                      (frag_extend (frag_of o r)
                        (frag_extend
                          (\x. if p x then frag_of x else frag_0) d)) y =
                     isum {x | x IN pl /\ p x /\ r x = y /\ ~(n x = &0)} n)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `mk_frag(\x:A. if x IN pl then (n:A->int) x else &0)` THEN
  SUBGOAL_THEN
   `dest_frag(mk_frag(\x:A. if x IN pl then (n:A->int) x else &0)) =
    (\x. if x IN pl then n x else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x:A | x IN pl /\ ~((n:A->int) x = &0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_support(mk_frag(\x:A. if x IN pl then (n:A->int) x else &0)) =
    {x | x IN pl /\ ~(n x = &0)}`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `{x:A | (x IN pl /\ ~((n:A->int) x = &0)) /\ (r:A->B) x = y} =
      {x | x IN pl /\ r x = y /\ ~(n x = &0)}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      GEN_TAC THEN CONV_TAC TAUT;
      MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    REPEAT GEN_TAC THEN REWRITE_TAC[CURVE_FILTER_IMAGE_APPLY] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{x:A | x IN pl /\ (p:A->bool) x /\ (r:A->B) x = y /\
             ~((n:A->int) x = &0)} =
      {x | x IN {x | x IN pl /\ ~(n x = &0)} /\ p x /\ r x = y}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      GEN_TAC THEN CONV_TAC TAUT;
      REWRITE_TAC[ISUM_RESTRICT_SET] THEN MATCH_MP_TAC ISUM_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The laws of a model as sums over fibres.                                  *)
(* ------------------------------------------------------------------------- *)

(* Typed variables for the instantiations below: functions and places of    *)
(* level N q, places of the residue curve, divisors of level N q.            *)
let x7_fb_ty = `:((1->num)->B)#((1->num)->B)->bool`;;
let x7_pa_ty = `:(((1->num)->A)#((1->num)->A)->bool)->bool`;;
let x7_f = mk_var("f",x7_fb_ty) and x7_y = mk_var("y",x7_pa_ty);;
let x7_W = mk_var("W",mk_fun_ty x7_fb_ty bool_ty);;
let x7_D = mk_var("D",mk_type("frag",[mk_fun_ty x7_fb_ty bool_ty]));;

(* The frag lemma at the places of level N q and of the residue curve.       *)
let X0NQ_FRAG_OF_FUNCTION =
  INST_TYPE
   [`:(((1->num)->B)#((1->num)->B)->bool)->bool`,`:A`;
    `:(((1->num)->A)#((1->num)->A)->bool)->bool`,`:B`] FRAG_OF_FUNCTION;;

(* The order law at an affine place u fixed by the square of Frobenius: the  *)
(* orders of f at the places over u add up to the order of the first         *)
(* residue at u plus the order of the second residue at Frobenius u.         *)
let X0NQ_ORDER_LAW_FIXED_SUM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N sp (kr:C ring) redbar iota
    w1 r1 w2 r2 f y.
        prolong_tuple_order_law_fixed k k0 hq q N sp kr
          (redbar,iota,(w1,r1),(w2,r2)) /\
        FINITE {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                                (laurent_const k0) W /\
                    ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                W f = &0)} /\
        f IN w1 /\ f IN w2 /\
        ~(r1 f = ring_0(x0_function_field_full kr N)) /\
        ~(r2 f = ring_0(x0_function_field_full kr N)) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        frob_on_places_geom_level k q N (frob_on_places_geom_level k q N y) =
        y /\
        is_affine_geom_place k N y
        ==> isum {W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                      place_spec_reduce_fst k0 hq N q sp W = y /\
                      ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                  W f = &0)}
                 (\W. curve_ord (modular_function_field_bar k0 hq (N * q))
                                W f) =
            curve_ord (x0_function_field k N) y (iota(r1 f)) +
            curve_ord (x0_function_field k N)
                      (frob_on_places_geom_level k q N y) (iota(r2 f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROLONG_TUPLE_ORDER_LAW_FIXED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "LAW") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`{W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W}`;
    `\W. curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) W
                   f`]
   X0NQ_FRAG_OF_FUNCTION) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   STRIP_ASSUME_TAC) THEN
  USE_THEN "LAW" (MP_TAC o SPECL [x7_f; x7_D; x7_y]) THEN
  ANTS_TAC THEN ASM_REWRITE_TAC[]);;

(* The cusp law on the infinity side: the orders of f at the places of the   *)
(* infinity side with the first reduction of c add up to the order of the    *)
(* first residue there.                                                      *)
let X0NQ_CUSP_LAW_INFTY_SUM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) sp (kr:C ring)
    redbar iota w1 r1 w2 r2 f c.
        prolong_tuple_cusp_law_infty k k0 hq q N v red sp kr
          (redbar,iota,(w1,r1),(w2,r2)) /\
        FINITE {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                                (laurent_const k0) W /\
                    ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                W f = &0)} /\
        f IN w1 /\ f IN w2 /\
        ~(r1 f = ring_0(x0_function_field_full kr N)) /\
        ~(r2 f = ring_0(x0_function_field_full kr N)) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) c /\
        prolong_tuple_is_infty_side k k0 hq N q v red c
        ==> isum {W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                      prolong_tuple_is_infty_side k k0 hq N q v red W /\
                      place_spec_reduce_fst k0 hq N q sp W =
                      place_spec_reduce_fst k0 hq N q sp c /\
                      ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                  W f = &0)}
                 (\W. curve_ord (modular_function_field_bar k0 hq (N * q))
                                W f) =
            curve_ord (x0_function_field k N)
                      (place_spec_reduce_fst k0 hq N q sp c) (iota(r1 f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROLONG_TUPLE_CUSP_LAW_INFTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "LAW") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`{W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W}`;
    `\W. curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) W
                   f`]
   X0NQ_FRAG_OF_FUNCTION) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   STRIP_ASSUME_TAC) THEN
  USE_THEN "LAW" (MP_TAC o SPEC_ALL) THEN
  ANTS_TAC THEN ASM_REWRITE_TAC[]);;

(* The cusp law on the zero side, with the second reduction and residue.     *)
let X0NQ_CUSP_LAW_ZERO_SUM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) sp (kr:C ring)
    redbar iota w1 r1 w2 r2 f c.
        prolong_tuple_cusp_law_zero k k0 hq q N v red sp kr
          (redbar,iota,(w1,r1),(w2,r2)) /\
        FINITE {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                                (laurent_const k0) W /\
                    ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                W f = &0)} /\
        f IN w1 /\ f IN w2 /\
        ~(r1 f = ring_0(x0_function_field_full kr N)) /\
        ~(r2 f = ring_0(x0_function_field_full kr N)) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) c /\
        prolong_tuple_is_zero_side k k0 hq N q v red c
        ==> isum {W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                      prolong_tuple_is_zero_side k k0 hq N q v red W /\
                      place_spec_reduce_snd k0 hq N q sp W =
                      place_spec_reduce_snd k0 hq N q sp c /\
                      ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                  W f = &0)}
                 (\W. curve_ord (modular_function_field_bar k0 hq (N * q))
                                W f) =
            curve_ord (x0_function_field k N)
                      (place_spec_reduce_snd k0 hq N q sp c) (iota(r2 f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROLONG_TUPLE_CUSP_LAW_ZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "LAW") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`{W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W}`;
    `\W. curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) W
                   f`]
   X0NQ_FRAG_OF_FUNCTION) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   STRIP_ASSUME_TAC) THEN
  USE_THEN "LAW" (MP_TAC o SPEC_ALL) THEN
  ANTS_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The setting, and the statement from its obligations.                      *)
(* ------------------------------------------------------------------------- *)

(* The hypotheses of the statement on the full charts.                       *)
let x0nq_full_charts_setting = new_definition
 `x0nq_full_charts_setting (k:A ring) (k0:B ring) (hq:real->B) N q v m
    (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws <=>
    field k0 /\ algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
    valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
    ring_homomorphism(subring_generated k0 v,k) red /\
    hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
    N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
    /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
    ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
    k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
    red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
    algebraically_closed_field k /\ ~(q divides N) /\ IMAGE red v =
    ring_carrier k /\
    FINITE Ws /\ (!w. w IN Ws <=> w IN ss_places q N k) /\
    prolong_tuple_is_model k k0 hq q N v red sp kr
    (redbar,iota,(w1,r1),(w2,r2)) /\ prolong_tuple_regularity_law k k0
    hq q N sp kr (redbar,iota,(w1,r1),(w2,r2)) Ws /\
    prolong_tuple_node_value_law k k0 hq q N sp kr
    (redbar,iota,(w1,r1),(w2,r2)) Ws /\ prolong_tuple_order_law_fixed k
    k0 hq q N sp kr (redbar,iota,(w1,r1),(w2,r2))`;;

(* ------------------------------------------------------------------------- *)
(* The affine places fixed by the square of Frobenius: the split.            *)
(* ------------------------------------------------------------------------- *)

(* The two prolongations of the charts, the places of the residue curve and  *)
(* the zero of iota, in the setting.                                         *)
let X0NQ_FULL_CHARTS_REGPRO = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws
        ==> regular_prolongation
             (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) v
             (x0_function_field k N,laurent_const k o red) (w1,iota o r1) /\
            regular_prolongation
             (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) v
             (x0_function_field k N,laurent_const k o red) (w2,iota o r2) /\
            (!u. curve_place
                  (subfield_generated (x0_function_field k N)
                     (IMAGE (laurent_const k o red) v),x0_function_field k N)
                  I u <=>
                 curve_place (k,x0_function_field k N) (laurent_const k) u) /\
            iota(ring_0(x0_function_field_full kr N)) =
            ring_0(x0_function_field k N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths =
      CONJUNCTS(GEN_REWRITE_RULE I [x0nq_full_charts_setting] th) in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths)
     [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;22])) THEN
  MP_TAC(SPEC_ALL X0NQ_COMPONENT_CHART_SND) THEN
  MP_TAC(SPEC_ALL X0NQ_COMPONENT_CHART_FST) THEN
  ASM_REWRITE_TAC[component_chart] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) ASSUME_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE] o
    check (fun th -> can (find_term
     (fun t -> is_const t && fst(dest_const t) = "prolongation_tuple"))
     (concl th))) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[ring_homomorphism] THEN SIMP_TAC[]);;

(* The arguments of a regular prolongation, for the instantiation below.     *)
let x7_regpro_args th =
  match snd(strip_comb(concl th)) with
    [kl; h; v; fbs; wr] ->
      let k,l = dest_pair kl and fb,s = dest_pair fbs
      and w,r = dest_pair wr in
      [k; l; h; v; fb; s; w; r]
  | _ -> failwith "x7_regpro_args";;

(* THE SPLIT AT AN AFFINE PLACE y FIXED BY THE SQUARE OF FROBENIUS AND NOT   *)
(* IN Ws: the instance of CHART_FIBRE_SPLIT. The order law at fixed places   *)
(* and the regularity law of the setting give its sum law and its two-sided  *)
(* regularity; what remains is asked of the modular unit (first integer and  *)
(* second integer without zero or pole over y, residue a unit at y), of a    *)
(* partner u' with the same for the second chart at Frobenius y and          *)
(* u u' a constant of the maximal ideal, of the compensation by powers of    *)
(* the two, of coordinates z, z', and of the two reductions (the places      *)
(* over y are the places with second reduction Frobenius y). Then the two    *)
(* charts have the degree law on the new fibres over y and Frobenius y.      *)
let X0NQ_FULL_CHARTS_AFFINE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws y u' z z'.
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
        &0 < curve_ord (x0_function_field k N) y ((iota o r1) z')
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
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th ->
      let ths =
        CONJUNCTS(GEN_REWRITE_RULE I [x0nq_full_charts_setting] th) in
      let rp = CONJUNCTS(MATCH_MP X0NQ_FULL_CHARTS_REGPRO th) in
      LABEL_TAC "RLAW" (CONJUNCT1(GEN_REWRITE_RULE I
        [PROLONG_TUPLE_REGULARITY_LAW] (el 23 ths))) THEN
      LABEL_TAC "OLAW" (el 25 ths) THEN
      ASSUME_TAC(CONJUNCT1(REWRITE_RULE[valuation_lies_over] (el 5 ths))) THEN
      LABEL_TAC "RP1" (el 0 rp) THEN LABEL_TAC "RP2" (el 1 rp) THEN
      ASSUME_TAC (el 2 rp) THEN
      LABEL_TAC "IZ" (MATCH_MP (MESON[]
        `(i:M->R) a = b ==> !x. ~(i x = b) ==> ~(x = a)`) (el 3 rp)) THEN
      LABEL_TAC "NZ1" (MATCH_MP CHART_FIBRE_REGPRO_NONZERO (el 0 rp)) THEN
      LABEL_TAC "NZ2" (MATCH_MP CHART_FIBRE_REGPRO_NONZERO (el 1 rp)))
   (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i ths)
       ([0;1] @ (3--9) @ (11--21) @ (24--35))) THEN
      LABEL_TAC "FIN" (el 2 ths) THEN LABEL_TAC "FI" (el 10 ths) THEN
      LABEL_TAC "COMP1" (el 22 ths) THEN
      LABEL_TAC "COMP2" (el 23 ths))) THEN
  USE_THEN "RP1" (fun rp1 -> USE_THEN "RP2" (fun rp2 ->
    let a1 = x7_regpro_args rp1 and a2 = x7_regpro_args rp2 in
    MP_TAC(ISPECL
     (a1 @
      [el 6 a2; el 7 a2; x7_y;
       mk_comb(`frob_on_places_geom_level (k:A ring) q N`,x7_y);
       `{W | curve_place
              (k0:B ring,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) W /\
             place_spec_reduce_fst k0 hq N q sp W =
             (y:(((1->num)->A)#((1->num)->A)->bool)->bool)}`;
       `{W | ring_inv (k0:B ring)
              (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0) W
                 (laurent_coeffmap (rational_field,k0) hq
                    (modular_unit_series q))) IN v}`;
       `laurent_coeffmap (rational_field,k0:B ring) hq
          (modular_unit_series q)`;
       mk_var("u'",x7_fb_ty); mk_var("z",x7_fb_ty);
       mk_var("z'",x7_fb_ty)])
     CHART_FIBRE_SPLIT))) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INTER; IN_DIFF] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{W | curve_place
              (k0:B ring,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) W /\
             ~(curve_ord (modular_function_field_bar k0 hq (N * q)) W f =
               &0)}` THEN
      CONJ_TAC THENL
       [USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
      GEN_TAC THEN REWRITE_TAC[o_THM; GSYM CONJ_ASSOC] THEN STRIP_TAC THEN
      MATCH_MP_TAC(SPEC_ALL X0NQ_ORDER_LAW_FIXED_SUM) THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [USE_THEN "FIN" MATCH_MP_TAC THEN USE_THEN "NZ1" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[o_THM];
        USE_THEN "IZ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "IZ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      GEN_TAC THEN REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
      USE_THEN "RLAW" (MATCH_MP_TAC o SPECL [x7_f; x7_y]) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`; mk_var("U",mk_fun_ty x7_fb_ty bool_ty);
        x7_f] CURVE_PLACE_ORD_NONNEG) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    CONJ_TAC THENL [MP_TAC(el 1 cs); MP_TAC(el 3 cs)]) THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; x0nq_fixed_dom_fst; x0nq_fixed_dom_snd] THEN
  X_GEN_TAC (x7_W) THENL
   [ASM_CASES_TAC
     `place_spec_reduce_fst (k0:B ring) hq N q sp W =
      (y:(((1->num)->A)#((1->num)->A)->bool)->bool)` THEN
    ASM_REWRITE_TAC[];
    ASM_CASES_TAC
     `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) W` THEN
    ASM_REWRITE_TAC[] THEN
    (USE_THEN "FI"
      (MP_TAC o SPEC (x7_W)) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    ASM_CASES_TAC
     `place_spec_reduce_fst (k0:B ring) hq N q sp W =
      (y:(((1->num)->A)#((1->num)->A)->bool)->bool)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The cusps fixed by the square of Frobenius: the one-sided law.            *)
(* ------------------------------------------------------------------------- *)

(* THE FIRST CHART AT A CUSP y FIXED BY THE SQUARE OF FROBENIUS: the        *)
(* instance of CHART_FIBRE_ONE_SIDED on the places of the infinity side      *)
(* over y. The                                                               *)
(* cusp law of a model is its law for common units; it needs one place c of  *)
(* the infinity side over y. Asked: a function u of w1 with nonzero residue  *)
(* that satisfies the law and whose powers compensate for w2.                *)
let X0NQ_FULL_CHARTS_CUSP_FST = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws y c u.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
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
        ~(is_affine_geom_place k N y) /\ ~(y IN Ws) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) c /\
        prolong_tuple_is_infty_side k k0 hq N q v red c /\
        place_spec_reduce_fst k0 hq N q sp c = y /\
        u IN w1 /\ ~((iota o r1) u = ring_0(x0_function_field k N)) /\
        isum {W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                      prolong_tuple_is_infty_side k k0 hq N q v red W /\
                      place_spec_reduce_fst k0 hq N q sp W = y /\
                      ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                  W u = &0)}
             (\W. curve_ord (modular_function_field_bar k0 hq (N * q))
                            W u) =
        curve_ord (x0_function_field k N) y ((iota o r1) u) /\
        (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
             ==> ?n j.
                  ~(n = 0) /\
                  ring_mul (modular_function_field_bar k0 hq (N * q))
                   (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                   (group_zpow
                     (unit_group(modular_function_field_bar k0 hq (N * q)))
                     u j) IN w2 /\
                  ~((iota o r2)
                     (ring_mul (modular_function_field_bar k0 hq (N * q))
                      (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                      (group_zpow
                        (unit_group(modular_function_field_bar k0 hq (N * q)))
                        u j)) =
                    ring_0(x0_function_field k N)))
        ==> !f. f IN w1 /\ ~((iota o r1) f = ring_0(x0_function_field k N))
                ==> isum
                     {W | W IN x0nq_fixed_dom_fst k k0 hq N q v red sp
                                Ws /\
                          place_spec_reduce_fst k0 hq N q sp W = y /\
                          ~(curve_ord
                             (modular_function_field_bar k0 hq (N * q))
                             W f = &0)}
                     (\W. curve_ord
                           (modular_function_field_bar k0 hq (N * q))
                           W f) =
                    curve_ord (x0_function_field k N) y ((iota o r1) f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th ->
      let ths =
        CONJUNCTS(GEN_REWRITE_RULE I [x0nq_full_charts_setting] th) in
      let rp = CONJUNCTS(MATCH_MP X0NQ_FULL_CHARTS_REGPRO th) in
      LABEL_TAC "CLAW" (el 2 (CONJUNCTS(GEN_REWRITE_RULE I
        [PROLONG_TUPLE_IS_MODEL] (el 22 ths)))) THEN
      LABEL_TAC "RP1" (el 0 rp) THEN LABEL_TAC "RP2" (el 1 rp) THEN
      ASSUME_TAC (el 2 rp) THEN
      LABEL_TAC "IZ" (MATCH_MP (MESON[]
        `(i:M->R) a = b ==> !x. ~(i x = b) ==> ~(x = a)`) (el 3 rp)) THEN
      LABEL_TAC "NZ" (MATCH_MP CHART_FIBRE_REGPRO_NONZERO (el 0 rp)))
   (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) (1--11)) THEN
      LABEL_TAC "FIN" (el 0 ths))) THEN
  USE_THEN "RP1" (fun rp1 -> USE_THEN "RP2" (fun rp2 ->
    let a1 = x7_regpro_args rp1 and a2 = x7_regpro_args rp2 in
    MP_TAC(ISPECL
     (a1 @
      [el 6 a2; el 7 a2; x7_y;
       `{W | curve_place
              (k0:B ring,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) W /\
             prolong_tuple_is_infty_side (k:A ring) k0 hq N q v red W /\
             place_spec_reduce_fst k0 hq N q sp W =
             (y:(((1->num)->A)#((1->num)->A)->bool)->bool)}`;
       mk_var("u",x7_fb_ty)])
     CHART_FIBRE_ONE_SIDED))) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{W | curve_place
              (k0:B ring,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) W /\
             ~(curve_ord (modular_function_field_bar k0 hq (N * q)) W f =
               &0)}` THEN
      CONJ_TAC THENL
       [USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
      GEN_TAC THEN REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL X0NQ_CUSP_LAW_INFTY_SUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "FIN" MATCH_MP_TAC THEN USE_THEN "NZ" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[o_THM];
        USE_THEN "IZ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "IZ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; x0nq_fixed_dom_fst] THEN
  X_GEN_TAC x7_W THEN
  ASM_CASES_TAC
   `place_spec_reduce_fst (k0:B ring) hq N q sp W =
    (y:(((1->num)->A)#((1->num)->A)->bool)->bool)` THEN
  ASM_REWRITE_TAC[GSYM CONJ_ASSOC]);;

(* THE SECOND CHART AT A FIXED CUSP: the same on the zero side, with the    *)
(* second reduction and residue and the compensation for w1.                 *)
let X0NQ_FULL_CHARTS_CUSP_SND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws y c u.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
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
        ~(is_affine_geom_place k N y) /\ ~(y IN Ws) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) c /\
        prolong_tuple_is_zero_side k k0 hq N q v red c /\
        place_spec_reduce_snd k0 hq N q sp c = y /\
        u IN w2 /\ ~((iota o r2) u = ring_0(x0_function_field k N)) /\
        isum {W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                      prolong_tuple_is_zero_side k k0 hq N q v red W /\
                      place_spec_reduce_snd k0 hq N q sp W = y /\
                      ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                  W u = &0)}
             (\W. curve_ord (modular_function_field_bar k0 hq (N * q))
                            W u) =
        curve_ord (x0_function_field k N) y ((iota o r2) u) /\
        (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
             ==> ?n j.
                  ~(n = 0) /\
                  ring_mul (modular_function_field_bar k0 hq (N * q))
                   (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                   (group_zpow
                     (unit_group(modular_function_field_bar k0 hq (N * q)))
                     u j) IN w1 /\
                  ~((iota o r1)
                     (ring_mul (modular_function_field_bar k0 hq (N * q))
                      (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                      (group_zpow
                        (unit_group(modular_function_field_bar k0 hq (N * q)))
                        u j)) =
                    ring_0(x0_function_field k N)))
        ==> !f. f IN w2 /\ ~((iota o r2) f = ring_0(x0_function_field k N))
                ==> isum
                     {W | W IN x0nq_fixed_dom_snd k k0 hq N q v red sp
                                Ws /\
                          place_spec_reduce_snd k0 hq N q sp W = y /\
                          ~(curve_ord
                             (modular_function_field_bar k0 hq (N * q))
                             W f = &0)}
                     (\W. curve_ord
                           (modular_function_field_bar k0 hq (N * q))
                           W f) =
                    curve_ord (x0_function_field k N) y ((iota o r2) f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th ->
      let ths =
        CONJUNCTS(GEN_REWRITE_RULE I [x0nq_full_charts_setting] th) in
      let rp = CONJUNCTS(MATCH_MP X0NQ_FULL_CHARTS_REGPRO th) in
      LABEL_TAC "CLAW" (el 3 (CONJUNCTS(GEN_REWRITE_RULE I
        [PROLONG_TUPLE_IS_MODEL] (el 22 ths)))) THEN
      LABEL_TAC "RP1" (el 0 rp) THEN LABEL_TAC "RP2" (el 1 rp) THEN
      ASSUME_TAC (el 2 rp) THEN
      LABEL_TAC "IZ" (MATCH_MP (MESON[]
        `(i:M->R) a = b ==> !x. ~(i x = b) ==> ~(x = a)`) (el 3 rp)) THEN
      LABEL_TAC "NZ" (MATCH_MP CHART_FIBRE_REGPRO_NONZERO (el 1 rp)))
   (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) (1--11)) THEN
      LABEL_TAC "FIN" (el 0 ths))) THEN
  USE_THEN "RP1" (fun rp1 -> USE_THEN "RP2" (fun rp2 ->
    let a1 = x7_regpro_args rp2 and a2 = x7_regpro_args rp1 in
    MP_TAC(ISPECL
     (a1 @
      [el 6 a2; el 7 a2; x7_y;
       `{W | curve_place
              (k0:B ring,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) W /\
             prolong_tuple_is_zero_side (k:A ring) k0 hq N q v red W /\
             place_spec_reduce_snd k0 hq N q sp W =
             (y:(((1->num)->A)#((1->num)->A)->bool)->bool)}`;
       mk_var("u",x7_fb_ty)])
     CHART_FIBRE_ONE_SIDED))) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{W | curve_place
              (k0:B ring,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) W /\
             ~(curve_ord (modular_function_field_bar k0 hq (N * q)) W f =
               &0)}` THEN
      CONJ_TAC THENL
       [USE_THEN "FIN" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
      GEN_TAC THEN REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL X0NQ_CUSP_LAW_ZERO_SUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "FIN" MATCH_MP_TAC THEN USE_THEN "NZ" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[o_THM];
        USE_THEN "IZ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "IZ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; x0nq_fixed_dom_snd] THEN
  X_GEN_TAC x7_W THEN
  ASM_CASES_TAC
   `place_spec_reduce_snd (k0:B ring) hq N q sp W =
    (y:(((1->num)->A)#((1->num)->A)->bool)->bool)` THEN
  ASM_REWRITE_TAC[GSYM CONJ_ASSOC]);;

type_invention_error := mg_x0model_fullcharts_saved_tie;;
the_interface := mg_x0model_fullcharts_saved_interface;;
