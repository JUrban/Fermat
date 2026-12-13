(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the two component      *)
(* charts.                                                                   *)
(*                                                                           *)
(* For a prolongation tuple that is a model, the first prolongation          *)
(* (w1, iota o r1) with the places of strict first kind as domain, the       *)
(* places of the residue curve fixed by the square of Frobenius as nodes     *)
(* and the first reduction as place map is a component chart                 *)
(* (X0NQ_COMPONENT_CHART_FST), and so is the second prolongation with the    *)
(* places of strict second kind and the second reduction                     *)
(* (X0NQ_COMPONENT_CHART_SND). The residue curve is x0_function_field k N    *)
(* with the constants laurent_const k o red; its places over the image of v  *)
(* are its places over k (X0NQ_RESIDUE_CURVE_PLACES of                       *)
(* FLT/mg_x0node_base3.ml).                                                  *)
(*                                                                           *)
(* Both charts are instances of one lemma on a regular prolongation          *)
(* (COMPONENT_CHART_OF_VALUE_AND_DIVISOR_LAWS): the clause of a component    *)
(* chart on the values at a place of the domain follows from a value law     *)
(* (a function regular on the fibre has a value a in v, and its residue the  *)
(* value of a at the image place), and the clause on the degrees from a      *)
(* divisor law (the divisor of a function with nonzero residue, restricted   *)
(* to the domain and pushed forward, is the divisor of its residue outside   *)
(* the nodes) by CURVE_FILTER_IMAGE_APPLY. For the first chart the two laws  *)
(* are the theorems X0NQ_SMOOTH_LOCAL_RING_FST_VALUE and                     *)
(* X0NQ_DIVISOR_LAW_FST_ONE_SIDED of FLT/mg_x0node_fst.ml, for the           *)
(* second X0NQ_SMOOTH_LOCAL_RING_SND_VALUE of that file and                  *)
(* X0NQ_DIVISOR_LAW_SND_ONE_SIDED of FLT/mg_x0model_onesided.ml.             *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0node_charts_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_fst.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_attach.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveplacemapcompat.ml";;
type_invention_error := false;;
needs "FLT/curvedivisorfilter.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_placespecord.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placespeccentre.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_x0curveover.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveweightfloor.ml";;
type_invention_error := false;;
needs "FLT/frobplacesfixedsq.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_onesided.ml";;
type_invention_error := true;;

let mg_x0node_charts_saved_interface = !the_interface;;
prioritize_num();;
(* ------------------------------------------------------------------------- *)
(* At a place where x - y has positive order the inverse of y - x is not     *)
(* regular.                                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_INV_SUB_NOT_IN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) w x y.
     curve_place (k,l) h w /\ x IN ring_carrier l /\ y IN ring_carrier l /\
     &0 < curve_ord l w (ring_sub l x y)
     ==> ~(ring_inv l (ring_sub l y x) IN w)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pw xl yl pos" THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_inv l (ring_sub l (y:B) x)`]
    CURVE_PLACE_ORD_NONNEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l (y:B) x`] CURVE_ORD_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l (x:B) y`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_SUB; RING_NEG_SUB] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN USE_THEN "pos" MP_TAC THEN
  INT_ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* A component chart from a value law and a divisor law.                     *)
(* ------------------------------------------------------------------------- *)

(* A regular prolongation (w,r) of v with residue field fb over (kb,hb), a   *)
(* finite set of nodes and a place map pm into the places of fb. If the      *)
(* functions of w regular on the fibre of a place P of the domain (the       *)
(* places with p) have a value a in v at P and their residue the value s a   *)
(* at pm P, and if the divisor of a function g of w with nonzero residue,    *)
(* restricted to the domain and pushed forward by pm, has the coefficient    *)
(* ord (r g) at every place outside the nodes, then (w,r) with the domain,   *)
(* the nodes and pm is a component chart.                                    *)
let COMPONENT_CHART_OF_VALUE_AND_DIVISOR_LAWS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v (fb:C ring) (s:A->C) (kb:D ring)
    (hb:D->C) w r p nodes pm.
     field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_has_principal_divisors (k,l) h /\ FINITE nodes /\
     (!u. curve_place (subfield_generated fb (IMAGE s v),fb) I u <=>
          curve_place (kb,fb) hb u) /\
     (!u. u IN nodes ==> curve_place (kb,fb) hb u) /\
     (!P. curve_place (k,l) h P ==> curve_place (kb,fb) hb (pm P)) /\
     (!P. curve_place (k,l) h P /\ p P ==> ~(pm P IN nodes)) /\
     (!P f. curve_place (k,l) h P /\ p P /\
            curve_place_degree (k,l) h P = 1 /\ f IN w /\
            (!P'. curve_place (k,l) h P' /\ p P' /\ pm P' = pm P
                  ==> f IN P')
            ==> ?a. a IN v /\
                    (f IN P /\
                     (f = h a \/
                      &0 < curve_ord l P (ring_sub l f (h a)))) /\
                    (r f IN pm P /\
                     (r f = s a \/
                      &0 < curve_ord fb (pm P) (ring_sub fb (r f) (s a))))) /\
     (!g D u.
        g IN w /\ ~(r g = ring_0 fb) /\
        D IN group_carrier(free_abelian_group {W | curve_place (k,l) h W}) /\
        (!W. curve_place (k,l) h W ==> dest_frag D W = curve_ord l W g) /\
        curve_place (kb,fb) hb u /\ ~(u IN nodes)
        ==> dest_frag
             (frag_extend (frag_of o pm)
               (frag_extend (\W. if p W then frag_of W else frag_0) D)) u =
            curve_ord fb u (r g))
     ==> component_chart (k,l) h v (fb,s) (w,r)
           ({W | curve_place (k,l) h W /\ p W},nodes,pm)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs ffb rp pd fin g3 nod pmp dn val div" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "ma ca ha" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "sv s1 sops sker" THEN
  REWRITE_TAC[component_chart; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    X_GEN_TAC `P:B->bool` THEN INTRO_TAC "pp pq pdeg" THEN
    X_GEN_TAC `f:B` THEN INTRO_TAC "fw ffib" THEN
    mg_x0node_use "val" [`P:B->bool`; `f:B`] [] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 (LABEL_TAC "av")
      (CONJUNCTS_THEN2 (LABEL_TAC "hv")
        (CONJUNCTS_THEN2 (LABEL_TAC "rm") (LABEL_TAC "rv"))))) THEN
    mg_x0node_use "sv" [`a:A`] [] THEN INTRO_TAC "ak sa" THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l` (LABEL_TAC "fl") THENL
     [USE_THEN "pp" (MP_TAC o el 3 o CONJUNCTS o MATCH_MP CURVE_PLACE_IMP) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "hv" MP_TAC THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`;
                   `a:A`] CURVE_HAS_VALUE_EVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rv" (DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
                                    (LABEL_TAC "pos")) THEN
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`kb:D ring`; `fb:C ring`; `hb:D->C`;
                   `(pm:(B->bool)->C->bool) P`; `(r:B->C) f`; `(s:A->C) a`]
      CURVE_PLACE_INV_SUB_NOT_IN) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:B` THEN INTRO_TAC "gw gres" THEN
    X_GEN_TAC `e:(B->bool)frag` THEN INTRO_TAC "e1 e0" THEN
    X_GEN_TAC `u:C->bool` THEN INTRO_TAC "pu un" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `g:B`]
      REGULAR_PROLONGATION_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN INTRO_TAC "gl g0" THEN
    USE_THEN "pd" (MP_TAC o SPEC `g:B` o
                   GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:(B->bool)frag` (CONJUNCTS_THEN2
      (LABEL_TAC "dc") (CONJUNCTS_THEN2 (LABEL_TAC "dv") (K ALL_TAC)))) THEN
    mg_x0node_use "div" [`g:B`; `D:(B->bool)frag`; `u:C->bool`] [] THEN
    REWRITE_TAC[CURVE_FILTER_IMAGE_APPLY] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `!x:B->bool. x IN frag_support D ==> curve_place (k,l) (h:A->B) x`
    (LABEL_TAC "sup") THENL
     [USE_THEN "dc" MP_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{P:B->bool | P IN frag_support e /\ pm P = (u:C->bool)} =
      {x | x IN frag_support D /\ p x /\ pm x = u}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B->bool` THEN
      ASM_CASES_TAC `(pm:(B->bool)->C->bool) x = u` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "sup" (MP_TAC o SPEC `x:B->bool`) THEN
      USE_THEN "dv" (MP_TAC o SPEC `x:B->bool`) THEN
      USE_THEN "e1" (MP_TAC o SPEC `x:B->bool`) THEN
      USE_THEN "e0" (MP_TAC o SPEC `x:B->bool`) THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN
      ASM_CASES_TAC `curve_place (k,l) (h:A->B) x` THEN
      ASM_CASES_TAC `(p:(B->bool)->bool) x` THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ISUM_RESTRICT_SET] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `x:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    mg_x0node_use "sup" [`x:B->bool`] [] THEN DISCH_TAC THEN
    mg_x0node_use "e1" [`x:B->bool`] [] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "dv" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The two charts                                                            *)
(* ------------------------------------------------------------------------- *)

(* The first prolongation with the places of strict first kind as domain,    *)
(* the places fixed by the square of Frobenius as nodes and the first        *)
(* reduction as place map is a component chart; the places of the residue    *)
(* curve over the image of v are its places over k.                          *)
let X0NQ_COMPONENT_CHART_FST = prove
 (`
  !(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))
      (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
      (res:B->C) redbar iota w1 r1 w2 r2.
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
         algebraically_closed_field k /\ ~(q divides N) /\
         prolong_tuple_is_model k k0 hq q N v red sp kr
         (redbar,iota,(w1,r1),(w2,r2))
     ==> component_chart (k0,modular_function_field_bar k0 hq (N * q))
         (laurent_const k0) v (x0_function_field k N,laurent_const k o red)
           (w1,iota o r1) ({W | curve_place (k0,modular_function_field_bar k0
               hq (N * q)) (laurent_const k0) W /\ place_spec_strict_fst k k0
               hq N q sp W},{u | curve_place (k,x0_function_field k N)
               (laurent_const k) u /\ frob_on_places_geom_level k q N
               (frob_on_places_geom_level k q N u) = u},place_spec_reduce_fst
               k0 hq N q sp) /\
         (!u. curve_place (subfield_generated (x0_function_field k N) (IMAGE
             (laurent_const k o red) v),x0_function_field k N) I u <=>
             curve_place (k,x0_function_field k N) (laurent_const k) u)
  `,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `valuation_subring (k0:B ring) v` (LABEL_TAC "vs") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`; `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
        `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`]
   PLACE_SPECIALIZATION_RED_SURJECTIVE_OF_LEVEL) THEN
  mg_x0node_ants [] THEN DISCH_THEN(LABEL_TAC "ronto") THEN
  SUBGOAL_THEN `IMAGE (red:B->A) v = ring_carrier k` (LABEL_TAC "rim") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ASSUME
       `ring_homomorphism (subring_generated k0 v,k) (red:B->A)`) THEN
      USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
      SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      mg_x0node_use "ronto" [`b:A`] [] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `v:B->bool`; `red:B->A`]
    X0NQ_RESIDUE_CURVE_PLACES) THEN
  mg_x0node_ants [] THEN DISCH_THEN(LABEL_TAC "g3") THEN
  USE_THEN "g3" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`; `v:B->bool`;
    `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))`;
        `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
    `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_TUPLE_REGULAR_PROLONGATION)
        THEN
  mg_x0node_ants [] THEN INTRO_TAC "rp1 rp2" THEN
  SUBGOAL_THEN `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool) SUBSET
      ring_carrier (modular_function_field_bar (k0:B ring) hq (N * q))`
      (LABEL_TAC "wc") THENL
   [USE_THEN "rp1" (MP_TAC o CONJUNCT1 o
                    GEN_REWRITE_RULE I [regular_prolongation]) THEN
    SIMP_TAC[valuation_subring; subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)) (ring_0 (x0_function_field_full
       (kr:C ring) N)) = ring_0 (x0_function_field (k:A ring) N)`
  (LABEL_TAC "i0") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!P:((((1->num)->B)#((1->num)->B)->bool)->bool). curve_place
      ((k0:B ring),modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
      P ==> curve_place ((k:A ring),x0_function_field k N) (laurent_const k)
      (place_spec_reduce_fst k0 hq N q sp P)` (LABEL_TAC "rpl")
  THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`;
          `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
          `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
          `P:((((1->num)->B)#((1->num)->B)->bool)->bool)`]
     X0NQ_REDUCE_FST_PLACE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
       `laurent_const (k0:B ring)`; `v:B->bool`; `x0_function_field (k:A ring)
       N`;
    `laurent_const (k:A ring) o (red:B->A)`; `k:A ring`;
    `laurent_const (k:A ring)`;
        `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) o
        (r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
    `place_spec_strict_fst (k:A ring) (k0:B ring) hq N q
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
    `{u | curve_place ((k:A ring),x0_function_field k N) (laurent_const k) u /\
          frob_on_places_geom_level k q N
           (frob_on_places_geom_level k q N u) = u}`;
    `place_spec_reduce_fst (k0:B ring) hq N q
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))`]
   COMPONENT_CHART_OF_VALUE_AND_DIVISOR_LAWS) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_SIMP_TAC
   [MODULAR_FUNCTION_FIELD_BAR_EXTENSION; MULT_EQ_0; PRIME_IMP_NZ;
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS;
    FINITE_FROB_ON_PLACES_GEOM_LEVEL_FROB_ON_PLACES_GEOM_LEVEL_EQ_SELF] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension];
    SIMP_TAC[IN_ELIM_THM];
    REWRITE_TAC[IN_ELIM_THM; place_spec_strict_fst] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`P:((((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `f:((1->num)->B)#((1->num)->B)->bool`] THEN
    INTRO_TAC "pp ps pd fw ffib" THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
        `v:B->bool`; `m:B->bool`; `red:B->A`;
        `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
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
        `P:((((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `f:((1->num)->B)#((1->num)->B)->bool`]
      X0NQ_SMOOTH_LOCAL_RING_FST_VALUE) THEN
    ANTS_TAC THENL
     [ALL_TAC; MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[PROLONG_TUPLE_SMOOTH_LOCAL_RING_FST; IN_ELIM_THM] THEN
    USE_THEN "wc" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:((1->num)->B)#((1->num)->B)->bool`;
        `D:(((((1->num)->B)#((1->num)->B)->bool)->bool))frag`;
        `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`] THEN
    REWRITE_TAC[o_THM; IN_ELIM_THM] THEN
    INTRO_TAC "gw gres dc dv pu un" THEN
    MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
        `v:B->bool`; `m:B->bool`; `red:B->A`;
        `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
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
        (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_DIVISOR_LAW_FST_ONE_SIDED)
        THEN
    mg_x0node_ants [] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN REMOVE_THEN "gres" MP_TAC THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "un" MP_TAC THEN ASM_REWRITE_TAC[]]]);;
(* The second prolongation with the places of strict second kind as domain,  *)
(* the places fixed by the square of Frobenius as nodes and the second       *)
(* reduction as place map is a component chart; the places of the residue    *)
(* curve over the image of v are its places over k.                          *)
let X0NQ_COMPONENT_CHART_SND = prove
 (`
  !(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
      (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool))
      (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
      (res:B->C) redbar iota w1 r1 w2 r2.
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
         algebraically_closed_field k /\ ~(q divides N) /\
         prolong_tuple_is_model k k0 hq q N v red sp kr
         (redbar,iota,(w1,r1),(w2,r2))
     ==> component_chart (k0,modular_function_field_bar k0 hq (N * q))
         (laurent_const k0) v (x0_function_field k N,laurent_const k o red)
           (w2,iota o r2) ({W | curve_place (k0,modular_function_field_bar k0
               hq (N * q)) (laurent_const k0) W /\ place_spec_strict_snd k k0
               hq N q sp W},{u | curve_place (k,x0_function_field k N)
               (laurent_const k) u /\ frob_on_places_geom_level k q N
               (frob_on_places_geom_level k q N u) = u},place_spec_reduce_snd
               k0 hq N q sp) /\
         (!u. curve_place (subfield_generated (x0_function_field k N) (IMAGE
             (laurent_const k o red) v),x0_function_field k N) I u <=>
             curve_place (k,x0_function_field k N) (laurent_const k) u)
  `,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `valuation_subring (k0:B ring) v` (LABEL_TAC "vs") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`; `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
        `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`]
   PLACE_SPECIALIZATION_RED_SURJECTIVE_OF_LEVEL) THEN
  mg_x0node_ants [] THEN DISCH_THEN(LABEL_TAC "ronto") THEN
  SUBGOAL_THEN `IMAGE (red:B->A) v = ring_carrier k` (LABEL_TAC "rim") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ASSUME
       `ring_homomorphism (subring_generated k0 v,k) (red:B->A)`) THEN
      USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
      SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      mg_x0node_use "ronto" [`b:A`] [] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `v:B->bool`; `red:B->A`]
    X0NQ_RESIDUE_CURVE_PLACES) THEN
  mg_x0node_ants [] THEN DISCH_THEN(LABEL_TAC "g3") THEN
  USE_THEN "g3" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`; `v:B->bool`;
    `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))`;
        `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
    `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_TUPLE_REGULAR_PROLONGATION)
        THEN
  mg_x0node_ants [] THEN INTRO_TAC "rp1 rp2" THEN
  SUBGOAL_THEN `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool) SUBSET
      ring_carrier (modular_function_field_bar (k0:B ring) hq (N * q))`
      (LABEL_TAC "wc") THENL
   [USE_THEN "rp2" (MP_TAC o CONJUNCT1 o
                    GEN_REWRITE_RULE I [regular_prolongation]) THEN
    SIMP_TAC[valuation_subring; subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)) (ring_0 (x0_function_field_full
       (kr:C ring) N)) = ring_0 (x0_function_field (k:A ring) N)`
  (LABEL_TAC "i0") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!P:((((1->num)->B)#((1->num)->B)->bool)->bool). curve_place
      ((k0:B ring),modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
      P ==> curve_place ((k:A ring),x0_function_field k N) (laurent_const k)
      (place_spec_reduce_snd k0 hq N q sp P)` (LABEL_TAC "rpl")
  THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`;
          `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
          `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
          `P:((((1->num)->B)#((1->num)->B)->bool)->bool)`]
     X0NQ_REDUCE_SND_PLACE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
       `laurent_const (k0:B ring)`; `v:B->bool`; `x0_function_field (k:A ring)
       N`;
    `laurent_const (k:A ring) o (red:B->A)`; `k:A ring`;
    `laurent_const (k:A ring)`;
        `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) o
        (r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
    `place_spec_strict_snd (k:A ring) (k0:B ring) hq N q
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))`;
    `{u | curve_place ((k:A ring),x0_function_field k N) (laurent_const k) u /\
          frob_on_places_geom_level k q N
           (frob_on_places_geom_level k q N u) = u}`;
    `place_spec_reduce_snd (k0:B ring) hq N q
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))`]
   COMPONENT_CHART_OF_VALUE_AND_DIVISOR_LAWS) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_SIMP_TAC
   [MODULAR_FUNCTION_FIELD_BAR_EXTENSION; MULT_EQ_0; PRIME_IMP_NZ;
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS;
    FINITE_FROB_ON_PLACES_GEOM_LEVEL_FROB_ON_PLACES_GEOM_LEVEL_EQ_SELF] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension];
    SIMP_TAC[IN_ELIM_THM];
    REWRITE_TAC[IN_ELIM_THM; place_spec_strict_snd] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`P:((((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `f:((1->num)->B)#((1->num)->B)->bool`] THEN
    INTRO_TAC "pp ps pd fw ffib" THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
        `v:B->bool`; `m:B->bool`; `red:B->A`;
        `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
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
        `P:((((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `f:((1->num)->B)#((1->num)->B)->bool`]
      X0NQ_SMOOTH_LOCAL_RING_SND_VALUE) THEN
    ANTS_TAC THENL
     [ALL_TAC; MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[PROLONG_TUPLE_SMOOTH_LOCAL_RING_SND; IN_ELIM_THM] THEN
    USE_THEN "wc" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:((1->num)->B)#((1->num)->B)->bool`;
        `D:(((((1->num)->B)#((1->num)->B)->bool)->bool))frag`;
        `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`] THEN
    REWRITE_TAC[o_THM; IN_ELIM_THM] THEN
    INTRO_TAC "gw gres dc dv pu un" THEN
    MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
        `v:B->bool`; `m:B->bool`; `red:B->A`;
        `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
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
        (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_DIVISOR_LAW_SND_ONE_SIDED)
        THEN
    mg_x0node_ants [] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN REMOVE_THEN "gres" MP_TAC THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "un" MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_charts_saved_interface;;
type_invention_error := mg_x0node_charts_saved_tie;;
