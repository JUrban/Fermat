(* ========================================================================= *)
(* The charts of X_0(N q) on all places from the degree laws of the fibres   *)
(* over single places.                                                       *)
(*                                                                           *)
(* In the setting of FLT/mg_x0model_explicit.ml the charts on all            *)
(* places (with the domains written out) follow from three families of       *)
(* degree laws, each over one place y of the residue curve that is fixed by  *)
(* the square of Frobenius and not supersingular:                            *)
(*  - y affine: the law of the first chart on the new fibre over y and the   *)
(*    law of the second chart on the new fibre over Frobenius y (the         *)
(*    conclusion of X0NQ_FULL_CHARTS_AFFINE);                                *)
(*  - y a cusp: the law of the first chart over y (the conclusion of         *)
(*    X0NQ_FULL_CHARTS_CUSP_FST) and the law of the second chart over y      *)
(*    (X0NQ_FULL_CHARTS_CUSP_SND).                                           *)
(* The law of the second chart over an affine y comes from the first family  *)
(* at Frobenius y, which is again a place, fixed, affine and not             *)
(* supersingular, with Frobenius of it equal to y                            *)
(* (X0NQ_FULL_CHARTS_FROB_FIXED, which also says that the places with second *)
(* reduction Frobenius y are the places with first reduction y).             *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_fullchartlaws_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_coords.ml";;
type_invention_error := true;;

let mg_x0model_fullchartlaws_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Frobenius of a place of the residue curve fixed by its square.            *)
(* ------------------------------------------------------------------------- *)

(* For a place y fixed by the square of Frobenius: Frobenius y is a place,   *)
(* fixed, affine iff y is, supersingular iff y is; a place of level N q has  *)
(* second reduction Frobenius y iff its first reduction is y, and first      *)
(* reduction Frobenius y iff its second reduction is y.                      *)
let X0NQ_FULL_CHARTS_FROB_FIXED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) y.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ field k /\ algebraically_closed_field k /\
        ring_char k = q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        frob_on_places_geom_level k q N (frob_on_places_geom_level k q N y) =
        y
        ==> curve_place (k,x0_function_field k N) (laurent_const k)
                        (frob_on_places_geom_level k q N y) /\
            frob_on_places_geom_level k q N
             (frob_on_places_geom_level k q N
               (frob_on_places_geom_level k q N y)) =
            frob_on_places_geom_level k q N y /\
            (is_affine_geom_place k N (frob_on_places_geom_level k q N y) <=>
             is_affine_geom_place k N y) /\
            (frob_on_places_geom_level k q N y IN ss_places q N k <=>
             y IN ss_places q N k) /\
            (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                             (laurent_const k0) W
                 ==> (place_spec_reduce_snd k0 hq N q sp W =
                      frob_on_places_geom_level k q N y <=>
                      place_spec_reduce_fst k0 hq N q sp W = y)) /\
            (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                             (laurent_const k0) W
                 ==> (place_spec_reduce_fst k0 hq N q sp W =
                      frob_on_places_geom_level k q N y <=>
                      place_spec_reduce_snd k0 hq N q sp W = y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; x7b_vy]
    CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; x7b_vy]
      SS_PLACES_FROB_ON_PLACES_GEOM_LEVEL) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                   `frob_on_places_geom_level (k:A ring) q N y`]
      SS_PLACES_FROB_ON_PLACES_GEOM_LEVEL) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; x7b_vy]
      IS_AFFINE_GEOM_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                   `frob_on_places_geom_level (k:A ring) q N y`]
      IS_AFFINE_GEOM_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(!W:X. P W ==> Q W /\ R W)
    ==> (!W. P W ==> Q W) /\ (!W. P W ==> R W)`) THEN
  X_GEN_TAC x7b_W THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_FULL_CHARTS_REDUCE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `place_spec_reduce_fst (k0:B ring) hq N q sp W =
    frob_on_places_geom_level (k:A ring) q N
     (place_spec_reduce_snd k0 hq N q sp W) \/
    frob_on_places_geom_level k q N (place_spec_reduce_fst k0 hq N q sp W) =
    place_spec_reduce_snd k0 hq N q sp W`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o el 6 o CONJUNCTS o
      GEN_REWRITE_RULE I [place_specialization]) THEN
    REWRITE_TAC[place_spec_d1; place_spec_reduce_fst;
                place_spec_reduce_snd] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `(a:(((1->num)->A)#((1->num)->A)->bool)->bool) =
    place_spec_reduce_fst (k0:B ring) hq N q sp W` THEN
  ABBREV_TAC
   `(b:(((1->num)->A)#((1->num)->A)->bool)->bool) =
    place_spec_reduce_snd (k0:B ring) hq N q sp W` THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; mk_var("a",x7b_pa_ty);
                 mk_var("b",x7b_pa_ty)]
    FROB_ON_PLACES_GEOM_LEVEL_FIXED_PAIR) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement from the degree laws of the fibres over single places.      *)
(* ------------------------------------------------------------------------- *)

(* THE CHARTS ON ALL PLACES, WITH THE DOMAINS WRITTEN OUT, from: over every  *)
(* affine place y fixed by the square of Frobenius and not in Ws the degree  *)
(* law of the first chart on the new fibre over y and of the second chart on *)
(* the new fibre over Frobenius y; over every such cusp y the degree law of  *)
(* the first chart and of the second chart on the new fibres over y.         *)
let X0NQ_FULL_CHARTS_EXPLICIT_OF_FIBRE_LAWS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        (!y. curve_place (k,x0_function_field k N) (laurent_const k) y /\
             frob_on_places_geom_level k q N
              (frob_on_places_geom_level k q N y) = y /\
             is_affine_geom_place k N y /\ ~(y IN Ws)
             ==>
            (!f. f IN w1 /\ ~((iota o r1) f = ring_0(x0_function_field k N))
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
                      ((iota o r2) f))) /\
        (!y. curve_place (k,x0_function_field k N) (laurent_const k) y /\
             frob_on_places_geom_level k q N
              (frob_on_places_geom_level k q N y) = y /\
             ~(is_affine_geom_place k N y) /\ ~(y IN Ws)
             ==>
            !f. f IN w1 /\ ~((iota o r1) f = ring_0(x0_function_field k N))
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
                    curve_ord (x0_function_field k N) y ((iota o r1) f)) /\
        (!y. curve_place (k,x0_function_field k N) (laurent_const k) y /\
             frob_on_places_geom_level k q N
              (frob_on_places_geom_level k q N y) = y /\
             ~(is_affine_geom_place k N y) /\ ~(y IN Ws)
             ==>
            !f. f IN w2 /\ ~((iota o r2) f = ring_0(x0_function_field k N))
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
                    curve_ord (x0_function_field k N) y ((iota o r2) f))
        ==>
          component_chart (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) v (x0_function_field k N,laurent_const k o
              red)
            (w1,iota o r1) (({U | curve_place (k0,modular_function_field_bar
                k0 hq (N * q)) (laurent_const k0) U /\ place_spec_strict_fst
                k k0 hq N q sp U} UNION x0nq_fixed_dom_fst k k0 hq N q v red
                sp Ws),Ws,(place_spec_reduce_fst k0 hq N q sp)) /\
          component_chart (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) v (x0_function_field k N,laurent_const k o
              red)
            (w2,iota o r2) (({U | curve_place (k0,modular_function_field_bar
                k0 hq (N * q)) (laurent_const k0) U /\ place_spec_strict_snd
                k k0 hq N q sp U} UNION x0nq_fixed_dom_snd k k0 hq N q v red
                sp Ws),Ws,(place_spec_reduce_snd k0 hq N q sp)) /\
          (!y. curve_place (subfield_generated (x0_function_field k N)
              (IMAGE (laurent_const k o red) v),x0_function_field k N) I y
              /\ ~(y IN Ws) ==> ?z. z IN w1 /\ ~((iota o r1) z =
              ring_0(x0_function_field k N)) /\ curve_ord (x0_function_field
              k N) y ((iota o r1) z) = &1 /\ (!P. P IN ({U | curve_place
                  (k0,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) U /\ place_spec_strict_fst k k0 hq N q
                  sp U} UNION x0nq_fixed_dom_fst k k0 hq N q v red sp Ws) /\
                  (place_spec_reduce_fst k0 hq N q sp) P = y ==>
              z IN P /\ curve_eval (k0,modular_function_field_bar k0 hq (N *
              q)) (laurent_const k0) P z IN v /\ (curve_eval
              (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
              k0) P z = ring_0 k0 \/ ~(ring_inv k0 (curve_eval
              (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
              k0) P z) IN v))) /\ (!c0. c0 IN v /\ (c0 = ring_0 k0 \/
              ~(ring_inv k0 c0 IN v)) ==> ?!P. P IN ({U | curve_place
                  (k0,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) U /\ place_spec_strict_fst k k0 hq N q
                  sp U} UNION x0nq_fixed_dom_fst k k0 hq N q v red sp Ws) /\
                  (place_spec_reduce_fst k0 hq N q sp) P = y /\
              curve_eval (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) P z = c0)) /\
          (!y. curve_place (subfield_generated (x0_function_field k N)
              (IMAGE (laurent_const k o red) v),x0_function_field k N) I y
              /\ ~(y IN Ws) ==> ?z. z IN w2 /\ ~((iota o r2) z =
              ring_0(x0_function_field k N)) /\ curve_ord (x0_function_field
              k N) y ((iota o r2) z) = &1 /\ (!P. P IN ({U | curve_place
                  (k0,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) U /\ place_spec_strict_snd k k0 hq N q
                  sp U} UNION x0nq_fixed_dom_snd k k0 hq N q v red sp Ws) /\
                  (place_spec_reduce_snd k0 hq N q sp) P = y ==>
              z IN P /\ curve_eval (k0,modular_function_field_bar k0 hq (N *
              q)) (laurent_const k0) P z IN v /\ (curve_eval
              (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
              k0) P z = ring_0 k0 \/ ~(ring_inv k0 (curve_eval
              (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
              k0) P z) IN v))) /\ (!c0. c0 IN v /\ (c0 = ring_0 k0 \/
              ~(ring_inv k0 c0 IN v)) ==> ?!P. P IN ({U | curve_place
                  (k0,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) U /\ place_spec_strict_snd k k0 hq N q
                  sp U} UNION x0nq_fixed_dom_snd k k0 hq N q v red sp Ws) /\
                  (place_spec_reduce_snd k0 hq N q sp) P = y /\
              curve_eval (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) P z = c0)) /\
          (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) W
               ==> W IN ({U | curve_place (k0,modular_function_field_bar k0
                   hq (N * q)) (laurent_const k0) U /\ place_spec_strict_fst
                   k k0 hq N q sp U} UNION x0nq_fixed_dom_fst k k0 hq N q v
                   red sp Ws) /\ ~(W IN ({U | curve_place
                   (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) U /\ place_spec_strict_snd k k0 hq N q
                   sp U} UNION x0nq_fixed_dom_snd k k0 hq N q v red sp Ws))
                   /\ ~(place_spec_reduce_fst k0
                   hq N q sp W IN Ws) \/
                   W IN ({U | curve_place (k0,modular_function_field_bar k0
                       hq (N * q)) (laurent_const k0) U /\
                       place_spec_strict_snd k k0 hq N q sp U} UNION
                       x0nq_fixed_dom_snd k k0 hq N q v red sp Ws) /\ ~(W IN
                       ({U | curve_place (k0,modular_function_field_bar k0
                       hq (N * q)) (laurent_const k0) U /\
                       place_spec_strict_fst k k0 hq N q sp U} UNION
                       x0nq_fixed_dom_fst k k0 hq N q v red sp Ws)) /\
                       ~(place_spec_reduce_fst k0
                       hq N q sp W IN Ws) \/
                   ~(W IN ({U | curve_place (k0,modular_function_field_bar
                       k0 hq (N * q)) (laurent_const k0) U /\
                       place_spec_strict_fst k k0 hq N q sp U} UNION
                       x0nq_fixed_dom_fst k k0 hq N q v red sp Ws)) /\ ~(W
                       IN ({U | curve_place (k0,modular_function_field_bar
                       k0 hq (N * q)) (laurent_const k0) U /\
                       place_spec_strict_snd k k0 hq N q sp U} UNION
                       x0nq_fixed_dom_snd k k0 hq N q v red sp Ws)) /\
                       place_spec_reduce_fst k0
                       hq N q sp W IN Ws) /\
          (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) W /\ place_spec_strict_fst k k0 hq N q sp W
              ==> W IN ({U | curve_place (k0,modular_function_field_bar k0
                  hq (N * q)) (laurent_const k0) U /\ place_spec_strict_fst
                  k k0 hq N q sp U} UNION x0nq_fixed_dom_fst k k0 hq N q v
                  red sp Ws) /\ (place_spec_reduce_fst k0 hq N q sp) W =
                  place_spec_reduce_fst k0 hq N q sp W)
              /\
          (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) W /\ place_spec_strict_snd k k0 hq N q sp W
              ==> W IN ({U | curve_place (k0,modular_function_field_bar k0
                  hq (N * q)) (laurent_const k0) U /\ place_spec_strict_snd
                  k k0 hq N q sp U} UNION x0nq_fixed_dom_snd k k0 hq N q v
                  red sp Ws) /\ (place_spec_reduce_snd k0 hq N q sp) W =
                  place_spec_reduce_snd k0 hq N q sp W)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SET")
   (CONJUNCTS_THEN2 (LABEL_TAC "AFF")
     (CONJUNCTS_THEN2 (LABEL_TAC "CF") (LABEL_TAC "CS")))) THEN
  MP_TAC(SPEC_ALL X0NQ_FULL_CHARTS_EXPLICIT_OF_DEGREE_LAWS) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  USE_THEN "SET" (fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "SET" (fun th ->
    let ths =
      CONJUNCTS(GEN_REWRITE_RULE I [x0nq_full_charts_setting] th) in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;3;4;6;7;11;17]) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE
     [algebraic_extension; field_extension; ring_monomorphism]
     (el 2 ths)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[el 21 ths]) THEN
    REWRITE_TAC[el 21 ths]) THEN
  CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [mk_var("f",x7b_sb_ty); x7b_vy] THEN STRIP_TAC THENL
   [ASM_CASES_TAC `is_affine_geom_place (k:A ring) N y` THENL
     [REMOVE_THEN "AFF" (MP_TAC o SPEC x7b_vy) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC (mk_var("f",x7b_sb_ty)) o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "CF" (MP_TAC o SPEC x7b_vy) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC (mk_var("f",x7b_sb_ty))) THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`; x7b_vsp; x7b_vsppic; x7b_vy]
     X0NQ_FULL_CHARTS_FROB_FIXED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `is_affine_geom_place (k:A ring) N y` THENL
     [REMOVE_THEN "AFF" (MP_TAC o
        SPEC `frob_on_places_geom_level (k:A ring) q N y`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC (mk_var("f",x7b_sb_ty)) o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "CS" (MP_TAC o SPEC x7b_vy) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC (mk_var("f",x7b_sb_ty))) THEN
      ASM_REWRITE_TAC[]]]);;

type_invention_error := mg_x0model_fullchartlaws_saved_tie;;
the_interface := mg_x0model_fullchartlaws_saved_interface;;
