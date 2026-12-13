(* ========================================================================= *)
(* The values of a node integer of X_0(N q) at the places over a             *)
(* supersingular place w, and the values of its two residues.                *)
(*                                                                           *)
(* For a node integer f at w and a place W of level N q over w with value b  *)
(* of f: b lies in v, and red b is the value of the first residue of f at w  *)
(* and of the second residue at Frobenius w. This joins three facts: the two *)
(* residues are regular and red b is one of their two values                 *)
(* (X0NQ_NODE_RESIDUES_REGULAR_FIXED); the square of Frobenius fixes w       *)
(* (X0_SS_PLACES_FROB_SQ_FIXED); the two values are equal                    *)
(* (X0NQ_NODE_RESIDUES_GLUED).                                               *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_nodejoin_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_unit.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_crossing.ml";;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ratfuncreduction.ml";;
type_invention_error := false;;
needs "FLT/ratfuncordinfty.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvebcreduction.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/green.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvepathintegral.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curveperiods.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fieldcomplexembed.ml";;
type_invention_error := false;;
needs "FLT/tensorfield.ml";;
type_invention_error := false;;
needs "FLT/curvecfext.ml";;
type_invention_error := false;;
needs "FLT/curvecfdescent.ml";;
type_invention_error := false;;
needs "FLT/curvebcprincipal.ml";;
type_invention_error := false;;
needs "FLT/curvefrobdivisor.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsion.ml";;
type_invention_error := false;;
needs "FLT/curvegaloiscover.ml";;
type_invention_error := false;;
needs "FLT/curvekummer.ml";;
type_invention_error := false;;
needs "FLT/curvebcembed.ml";;
type_invention_error := false;;
needs "FLT/curvebcderiv.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsiongen.ml";;
type_invention_error := false;;
needs "FLT/curveprolongord.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvereduction.ml";;
type_invention_error := false;;
needs "FLT/curvebcdivisible.ml";;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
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
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/nodecoeffdvrchar.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_base.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0node_base2.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveholomorphy.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ecssjperfect.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobssplaces.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_x0curveover.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnsep.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_ssuniformiser.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_width_base.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/finflat.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/powsubst.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/nodecrossing.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_noderesidues.ml";;
type_invention_error := true;;

let mg_x0model_nodejoin_saved_interface = !the_interface;;
prioritize_num();;

(* The values of a node integer at the places over a supersingular place w,  *)
(* for a place map that reduces divisors: the value b lies in v, and red b   *)
(* is the value of the first residue at w and of the second at Frobenius w.  *)
let X0NQ_NODE_RESIDUE_VALUES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 w.
     field k0 /\ algebraically_closed_field k0 /\
         algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
         valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
         ring_homomorphism(subring_generated k0 v,k) red /\
         hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
         q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
         ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
         ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
         k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
         (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ algebraically_closed_field k
         /\ ~(q divides N) /\
     IMAGE red v = ring_carrier k /\
     place_spec_reduces_divisors k k0 hq N v red sp /\
         prolong_tuple_order_law_fixed k k0 hq q N sp kr
         (redbar,iota,(w1,r1),(w2,r2)) /\ w IN ss_places q N k
     ==> (!W f b. curve_place (k0,modular_function_field_bar k0 hq (N * q))
         (laurent_const k0) W /\ place_spec_reduce_fst k0 hq N q sp W = w /\ f
         IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
                  b IN ring_carrier k0 /\ (f IN W /\ (f = laurent_const k0 b \/
                      &0 < curve_ord (modular_function_field_bar k0 hq (N * q))
                      W (ring_sub (modular_function_field_bar k0 hq (N * q)) f
                      (laurent_const k0 b))))
                  ==> b IN v /\ ((iota(r1 f)) IN w /\ ((iota(r1 f)) =
                      laurent_const k (red b) \/ &0 < curve_ord
                      (x0_function_field k N) w (ring_sub (x0_function_field k
                      N) (iota(r1 f)) (laurent_const k (red b)))))) /\
         (!W f b. curve_place (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) W /\ place_spec_reduce_fst k0 hq N q sp W = w
             /\ f IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
                  b IN ring_carrier k0 /\ (f IN W /\ (f = laurent_const k0 b \/
                      &0 < curve_ord (modular_function_field_bar k0 hq (N * q))
                      W (ring_sub (modular_function_field_bar k0 hq (N * q)) f
                      (laurent_const k0 b))))
                  ==> b IN v /\
                      ((iota(r2 f)) IN (IMAGE (FST(arith_frob_c k q N)) w) /\
                        ((iota(r2 f)) = laurent_const k (red b) \/ &0 <
                        curve_ord (x0_function_field k N) (IMAGE
                        (FST(arith_frob_c k q N)) w) (ring_sub
                        (x0_function_field k N) (iota(r2 f)) (laurent_const k
                        (red b))))))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ack0 alg pq n0 vlo fk chk hr hai hbi ps fkr hres ires kres \
             pt ac qn imr rd ol wss" THEN
  USE_THEN "wss" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[SS_PLACES; IN_ELIM_THM;
                                    IS_SUPERSINGULAR_PLACE] th) in
    LABEL_TAC "wp" (el 0 cs) THEN LABEL_TAC "aff" (el 2 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_SS_PLACES_FROB_SQ_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fr2") THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
      `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0NQ_NODE_RESIDUES_REGULAR_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cmp") THEN
  SUBGOAL_THEN
   `!W f b. curve_place ((k0:B ring),modular_function_field_bar (k0:B ring) hq
       (N * q)) (laurent_const k0) W /\ place_spec_reduce_fst (k0:B ring) hq N
       q (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)) W =
       (w:(((1->num)->A)#((1->num)->A)->bool)->bool) /\ f IN
       prolong_tuple_node_integers (k0:B ring) hq q N
       (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool))
       (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
       (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
       (w:(((1->num)->A)#((1->num)->A)->bool)->bool) /\
            b IN ring_carrier k0 /\ (f IN W /\ (f = laurent_const k0 b \/ &0 <
                curve_ord (modular_function_field_bar k0 hq (N * q)) W
                (ring_sub (modular_function_field_bar k0 hq (N * q)) f
                (laurent_const k0 b))))
            ==> b IN v /\
                (((iota:(((1->num)->C)#((1->num)->C)->bool)->
                (((1->num)->A)#((1->num)->A)->bool))
                ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                (((1->num)->C)#((1->num)->C)->bool)) f)) IN w /\
                (((iota:(((1->num)->C)#((1->num)->C)->bool)->
                (((1->num)->A)#((1->num)->A)->bool))
                ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                (((1->num)->C)#((1->num)->C)->bool)) f)) = laurent_const k
                ((red:B->A) b) \/ &0 < curve_ord (x0_function_field k N) w
                (ring_sub (x0_function_field k N)
                ((iota:(((1->num)->C)#((1->num)->C)->bool)->
                (((1->num)->A)#((1->num)->A)->bool))
                ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                (((1->num)->C)#((1->num)->C)->bool)) f)) (laurent_const k
                ((red:B->A) b))))) /\
                (((iota:(((1->num)->C)#((1->num)->C)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool))
                    ((r2:(((1->num)->B)#((1->num)->B)->bool)->
                    (((1->num)->C)#((1->num)->C)->bool)) f)) IN (IMAGE
                    (FST(arith_frob_c (k:A ring) q N)) w) /\
                    (((iota:(((1->num)->C)#((1->num)->C)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool))
                    ((r2:(((1->num)->B)#((1->num)->B)->bool)->
                    (((1->num)->C)#((1->num)->C)->bool)) f)) = laurent_const k
                    ((red:B->A) b) \/ &0 < curve_ord (x0_function_field k N)
                    (IMAGE (FST(arith_frob_c (k:A ring) q N)) w) (ring_sub
                    (x0_function_field k N)
                    ((iota:(((1->num)->C)#((1->num)->C)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool))
                    ((r2:(((1->num)->B)#((1->num)->B)->bool)->
                    (((1->num)->C)#((1->num)->C)->bool)) f)) (laurent_const k
                    ((red:B->A) b)))))`
  (LABEL_TAC "both") THENL
   [ALL_TAC;
    CONJ_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "both" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `f:((1->num)->B)#((1->num)->B)->bool`; `b:B`] THEN
  INTRO_TAC "Wp Wr fn bc hvb" THEN
  REMOVE_THEN "cmp" (MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `a':A`
   (CONJUNCTS_THEN2 (LABEL_TAC "aa") (CONJUNCTS_THEN2 (LABEL_TAC "ab")
     (CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2 (LABEL_TAC "h2")
       (LABEL_TAC "vals"))))))) THEN
  REMOVE_THEN "vals" (MP_TAC o SPECL
      [`W:(((1->num)->B)#((1->num)->B)->bool)->bool`; `b:B`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bv") (LABEL_TAC "rb")) THEN
  (* the two values are equal *)
  MP_TAC(SPEC_ALL X0NQ_NODE_RESIDUES_GLUED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(red:B->A) b = a'` SUBST1_TAC THENL
   [USE_THEN "rb" MP_TAC THEN REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_nodejoin_saved_interface;;
type_invention_error := mg_x0model_nodejoin_saved_tie;;
