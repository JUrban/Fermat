(* ========================================================================= *)
(* The charts of X_0(N q) at a prime q not dividing N, on all places, with   *)
(* their domains written out.                                                *)
(*                                                                           *)
(* Over an algebraically closed field k0 algebraic over the rationals, with  *)
(* a valuation ring v over q and residue field (k,red), a prolongation tuple *)
(* (redbar,iota,(w1,r1),(w2,r2)) that is a model with its laws gives two     *)
(* component charts of the function field of X_0(N q) whose only nodes are   *)
(* the supersingular places Ws of X_0(N) over k:                             *)
(*  - the first chart (w1,iota o r1) on the places of strict first kind      *)
(*    together with x0nq_fixed_dom_fst, with the first reduction as place    *)
(*    map;                                                                   *)
(*  - the second chart (w2,iota o r2) on the places of strict second kind    *)
(*    together with x0nq_fixed_dom_snd, with the second reduction;           *)
(*  - every place of the residue curve outside Ws has a disc in each chart;  *)
(*  - every place of X_0(N q) lies in exactly one of the two domains or      *)
(*    over Ws.                                                               *)
(* The domains and the place maps are stated, not asserted by existence: a   *)
(* statement on the action of inertia, of Frobenius or of a correspondence   *)
(* has to speak of them.                                                     *)
(*                                                                           *)
(* Contents:                                                                 *)
(* - CURVE_PRINCIPAL_DIVISORS_FINITE;                                        *)
(* - X0NQ_FULL_CHARTS_BASICS: the field of level N q is a field extension    *)
(*   of k0, its places have degree 1 and a nonzero function has finitely     *)
(*   many zeros and poles;                                                   *)
(* - X0NQ_FULL_CHARTS_REDUCE_PLACES: the two reductions of a place are       *)
(*   places of the residue curve;                                            *)
(* - FROB_ON_PLACES_GEOM_LEVEL_FIXED_PAIR: two places                        *)
(*   related by Frobenius in one direction, one of them fixed by its square; *)
(* - X0NQ_FULL_CHARTS_PARTITION: every place lies in exactly one of the two  *)
(*   domains or over Ws;                                                     *)
(* - X0NQ_FULL_CHARTS_EXPLICIT_JOIN: the statement with the domains written  *)
(*   out, from the curve facts, the degree laws on the new fibres,           *)
(*   coordinates and the partition;                                          *)
(* - X0NQ_FULL_CHARTS_EXPLICIT_OF_LAWS: the same from the degree laws on the *)
(*   new fibres and coordinates alone;                                       *)
(* - X0NQ_FULL_CHARTS_OF_LAWS: the form with the domains and place maps      *)
(*   asserted by existence.                                                  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

(* The needs block: the files of the closure are loaded by chains, each file *)
(* under the numeral priorities of the load of its own chain.                *)
let mg_x0model_explicit_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_fullcharts.ml";;
type_invention_error := false;;
needs "FLT/modcurve_bcconstants.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvepic0finite.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsiongen.ml";;
type_invention_error := false;;
needs "FLT/curvebcdivisible.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvebcreduction.ml";;
type_invention_error := false;;
needs "FLT/curvecfext.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_heckefibregeom.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_frobssplaces.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curveperiods.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobaffine.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "100/green.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sides.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_attach.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_charts.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_frame.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cuspsides.ml";;
type_invention_error := true;;

let mg_x0model_explicit_saved_interface = !the_interface;;
prioritize_num();;

(* Typed variables for the instantiations below: places of level N q and of *)
(* the residue curve.                                                        *)
let x7b_W = mk_var("W",`:(((1->num)->B)#((1->num)->B)->bool)->bool`);;
let x7b_pa_ty = `:(((1->num)->A)#((1->num)->A)->bool)->bool`;;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* On a curve with principal divisors a nonzero function has finitely many   *)
(* zeros and poles.                                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_PRINCIPAL_DIVISORS_FINITE = prove
 (`!k l (h:A->B).
        curve_has_principal_divisors (k,l) h
        ==> !x. x IN ring_carrier l /\ ~(x = ring_0 l)
                ==> FINITE {w | curve_place (k,l) h w /\
                                ~(curve_ord l w x = &0)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_has_principal_divisors] THEN
  DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `frag_support(d:(B->bool)frag)` THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* THE CURVE FACTS OF THE FIELD OF LEVEL N q.                                *)
(* ========================================================================= *)

(* In the setting the field of level N q is a field extension of k0, its     *)
(* places have degree 1 and a nonzero function has finitely many zeros and   *)
(* poles.                                                                    *)
let X0NQ_FULL_CHARTS_BASICS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws
        ==> field_extension (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) /\
            (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                             (laurent_const k0) W
                 ==> curve_place_degree
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W = 1) /\
            (!f. f IN ring_carrier
                       (modular_function_field_bar k0 hq (N * q)) /\
                 ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
                 ==> FINITE
                      {W | curve_place
                            (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W /\
                           ~(curve_ord
                              (modular_function_field_bar k0 hq (N * q))
                              W f = &0)})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths =
      CONJUNCTS(GEN_REWRITE_RULE I [x0nq_full_charts_setting] th) in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;3;4]) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE
     [algebraic_extension; field_extension; ring_monomorphism]
     (el 2 ths))) THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_EXTENSION THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_FINITE THEN
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE TWO REDUCTIONS OF A PLACE.                                            *)
(* ========================================================================= *)

(* The two reductions of a place of level N q are places of the residue      *)
(* curve: the restrictions of the place along the two degeneracy maps are    *)
(* places of level N (the maps are finite for q prime and fix the            *)
(* constants), and the place map of a place specialization maps places to    *)
(* places.                                                                   *)
let X0NQ_FULL_CHARTS_REDUCE_PLACES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> curve_place (k,x0_function_field k N) (laurent_const k)
                        (place_spec_reduce_fst k0 hq N q sp W) /\
            curve_place (k,x0_function_field k N) (laurent_const k)
                        (place_spec_reduce_snd k0 hq N q sp W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "SP" o CONJUNCT1 o
    GEN_REWRITE_RULE I [place_specialization]) THEN
  REWRITE_TAC[place_spec_reduce_fst; place_spec_reduce_snd] THEN
  CONJ_TAC THEN USE_THEN "SP" MATCH_MP_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`; `hecke_alpha_bar (k0:B ring) N q`;
      x7b_W] CURVE_PLACE_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
        ASM_SIMP_TAC[FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME];
        SUBGOAL_THEN
         `hecke_alpha_bar (k0:B ring) N q o laurent_const k0 =
          laurent_const k0`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar];
          ASM_REWRITE_TAC[]]];
      REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`; `hecke_beta_bar (k0:B ring) N q`;
      x7b_W] CURVE_PLACE_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
        ASM_SIMP_TAC[FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME];
        MP_TAC(ISPECL
         [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
          `hecke_beta_bar (k0:B ring) N q o laurent_const k0`;
          `laurent_const (k0:B ring)`] CURVE_PLACE_CONG) THEN
        ANTS_TAC THENL
         [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
          REWRITE_TAC[o_THM; hecke_beta_bar] THEN
          MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN
          ASM_SIMP_TAC[PRIME_IMP_NZ];
          DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]];
      REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* FROBENIUS ON THE PLACES OF X_0(N) IN CHARACTERISTIC q.                    *)
(* ========================================================================= *)

(* Two places a, b of X_0(N) over k with a = Frobenius b or Frobenius a = b: *)
(* a is fixed by the square of Frobenius iff b is, then each is Frobenius of *)
(* the other, and if both relations hold then a is fixed.                    *)
let FROB_ON_PLACES_GEOM_LEVEL_FIXED_PAIR = prove
 (`!(k:A ring) q N a b.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) a /\
        curve_place (k,x0_function_field k N) (laurent_const k) b /\
        (a = frob_on_places_geom_level k q N b \/
         frob_on_places_geom_level k q N a = b)
        ==> (frob_on_places_geom_level k q N
              (frob_on_places_geom_level k q N a) = a <=>
             frob_on_places_geom_level k q N
              (frob_on_places_geom_level k q N b) = b) /\
            (frob_on_places_geom_level k q N
              (frob_on_places_geom_level k q N a) = a
             ==> frob_on_places_geom_level k q N a = b /\
                 frob_on_places_geom_level k q N b = a) /\
            (frob_on_places_geom_level k q N a = b /\
             a = frob_on_places_geom_level k q N b
             ==> frob_on_places_geom_level k q N
                  (frob_on_places_geom_level k q N a) = a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5]) THEN
    MP_TAC(el 6 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    FROB_ON_PLACES_GEOM_LEVEL_INJECTIVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "PL") THEN DISCH_THEN(LABEL_TAC "INJ") THEN
  DISCH_THEN DISJ_CASES_TAC THEN
  (REPEAT CONJ_TAC THENL
    [EQ_TAC THEN DISCH_TAC; DISCH_TAC; STRIP_TAC] THEN
   ASM_SMT_TAC[]));;

(* The supersingular places are stable under Frobenius.                      *)
let SS_PLACES_FROB_ON_PLACES_GEOM_LEVEL = prove
 (`!(k:A ring) q N w.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\ w IN ss_places q N k
        ==> frob_on_places_geom_level k q N w IN ss_places q N k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; mk_var("w",x7b_pa_ty)]
    ARITH_FROB_C_SMUL_MEM_SS_PLACES) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; mk_var("w",x7b_pa_ty)]
    ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `w IN ss_places q N (k:A ring)` THEN
    REWRITE_TAC[SS_PLACES; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE PARTITION OF THE PLACES.                                              *)
(* ========================================================================= *)

(* Every place W of level N q lies in exactly one of the two domains or      *)
(* over Ws. With a, b the two reductions of W: one is Frobenius of the       *)
(* other. If a is not fixed by the square of Frobenius, W is of exactly one  *)
(* strict kind and in no new part. If a is fixed, so is b, each is Frobenius *)
(* of the other, both are supersingular or neither, both affine or neither,  *)
(* and W is of no strict kind: over Ws it is in neither domain; over an      *)
(* affine place outside Ws the value of the modular unit decides; over a     *)
(* cusp W is cuspidal, hence on exactly one side.                            *)
let X0NQ_FULL_CHARTS_PARTITION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws
        ==>
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W
             ==> W IN
                   ({W' | curve_place
                               (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) W' /\
                              place_spec_strict_fst k k0 hq N q sp W'} UNION
                    x0nq_fixed_dom_fst k k0 hq N q v red sp Ws) /\
                 ~(W IN
                     ({W' | curve_place
                                 (k0,modular_function_field_bar k0 hq (N * q))
                                 (laurent_const k0) W' /\
                                place_spec_strict_snd k k0 hq N q sp W'} UNION
                      x0nq_fixed_dom_snd k k0 hq N q v red sp Ws)) /\
                 ~(place_spec_reduce_fst k0 hq N q sp W IN Ws) \/
                 W IN
                   ({W' | curve_place
                               (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) W' /\
                              place_spec_strict_snd k k0 hq N q sp W'} UNION
                    x0nq_fixed_dom_snd k k0 hq N q v red sp Ws) /\
                 ~(W IN
                     ({W' | curve_place
                                 (k0,modular_function_field_bar k0 hq (N * q))
                                 (laurent_const k0) W' /\
                                place_spec_strict_fst k k0 hq N q sp W'} UNION
                      x0nq_fixed_dom_fst k k0 hq N q v red sp Ws)) /\
                 ~(place_spec_reduce_fst k0 hq N q sp W IN Ws) \/
                 ~(W IN
                     ({W' | curve_place
                                 (k0,modular_function_field_bar k0 hq (N * q))
                                 (laurent_const k0) W' /\
                                place_spec_strict_fst k k0 hq N q sp W'} UNION
                      x0nq_fixed_dom_fst k k0 hq N q v red sp Ws)) /\
                 ~(W IN
                     ({W' | curve_place
                                 (k0,modular_function_field_bar k0 hq (N * q))
                                 (laurent_const k0) W' /\
                                place_spec_strict_snd k k0 hq N q sp W'} UNION
                      x0nq_fixed_dom_snd k k0 hq N q v red sp Ws)) /\
                 place_spec_reduce_fst k0 hq N q sp W IN Ws)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths =
      CONJUNCTS(GEN_REWRITE_RULE I [x0nq_full_charts_setting] th) in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths)
     [0;1;2;3;4;5;6;7;8;9;10;11;17;18;21]) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE
     [algebraic_extension; field_extension; ring_monomorphism]
     (el 2 ths))) THEN
  X_GEN_TAC x7b_W THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_FULL_CHARTS_REDUCE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `place_spec_reduce_fst (k0:B ring) hq N q sp W =
    frob_on_places_geom_level (k:A ring) q N
     (place_spec_reduce_snd k0 hq N q sp W) \/
    frob_on_places_geom_level k q N (place_spec_reduce_fst k0 hq N q sp W) =
    place_spec_reduce_snd k0 hq N q sp W`
  (LABEL_TAC "D1") THENL
   [FIRST_ASSUM(MP_TAC o el 6 o CONJUNCTS o
      GEN_REWRITE_RULE I [place_specialization]) THEN
    REWRITE_TAC[place_spec_d1; place_spec_reduce_fst;
                place_spec_reduce_snd] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; x0nq_fixed_dom_fst; x0nq_fixed_dom_snd;
              place_spec_strict_fst; place_spec_strict_snd] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `(a:(((1->num)->A)#((1->num)->A)->bool)->bool) =
    place_spec_reduce_fst (k0:B ring) hq N q sp W` THEN
  ABBREV_TAC
   `(b:(((1->num)->A)#((1->num)->A)->bool)->bool) =
    place_spec_reduce_snd (k0:B ring) hq N q sp W` THEN
  SUBGOAL_THEN
   `(frob_on_places_geom_level (k:A ring) q N
      (frob_on_places_geom_level k q N a) = a <=>
     frob_on_places_geom_level k q N
      (frob_on_places_geom_level k q N b) = b) /\
    ~(frob_on_places_geom_level k q N a = b /\
      a = frob_on_places_geom_level k q N b /\
      ~(frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N a) = a)) /\
    (a IN ss_places q N k
     ==> frob_on_places_geom_level k q N
          (frob_on_places_geom_level k q N a) = a) /\
    (a IN ss_places q N k <=> b IN ss_places q N k) /\
    (frob_on_places_geom_level k q N
      (frob_on_places_geom_level k q N a) = a
     ==> (is_affine_geom_place k N a <=> is_affine_geom_place k N b)) /\
    (~is_affine_geom_place k N a
     ==> (prolong_tuple_is_infty_side k (k0:B ring) hq N q v red W \/
          prolong_tuple_is_zero_side k k0 hq N q v red W) /\
         ~(prolong_tuple_is_infty_side k k0 hq N q v red W /\
           prolong_tuple_is_zero_side k k0 hq N q v red W))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN
    MP_TAC(SPEC_ALL X0NQ_NOT_INFTY_SIDE_OF_ZERO_SIDE) THEN
    MP_TAC(SPEC_ALL X0NQ_INFTY_OR_ZERO_SIDE_OF_CUSPIDAL) THEN
    MP_TAC(SPEC_ALL X0NQ_CUSPIDAL_OF_REDUCE_FST_NOT_AFFINE) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; mk_var("b",x7b_pa_ty)]
      IS_AFFINE_GEOM_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; mk_var("a",x7b_pa_ty)]
      IS_AFFINE_GEOM_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; mk_var("b",x7b_pa_ty)]
      SS_PLACES_FROB_ON_PLACES_GEOM_LEVEL) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; mk_var("a",x7b_pa_ty)]
      SS_PLACES_FROB_ON_PLACES_GEOM_LEVEL) THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`; `q:num`; mk_var("b",x7b_pa_ty)]
      X0NQ_FROB_SQ_FIXES_SS_PLACES_GEOM) THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`; `q:num`; mk_var("a",x7b_pa_ty)]
      X0NQ_FROB_SQ_FIXES_SS_PLACES_GEOM) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; mk_var("a",x7b_pa_ty);
                   mk_var("b",x7b_pa_ty)]
      FROB_ON_PLACES_GEOM_LEVEL_FIXED_PAIR) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "D1" MP_TAC THEN CONV_TAC TAUT);;

(* ========================================================================= *)
(* THE STATEMENT WITH THE DOMAINS WRITTEN OUT.                               *)
(* ========================================================================= *)

(* THE JOIN. In the setting, with the curve facts of the field of level N q, *)
(* the degree law of each chart on the new fibres (over a place of the       *)
(* residue curve fixed by the square of Frobenius and not in Ws), a          *)
(* coordinate of each chart at every place not in Ws, and the partition of   *)
(* the places: the two charts with the supersingular places as their only    *)
(* nodes, the discs, the partition and the clauses on the places of strict   *)
(* kind, for the domains "places of strict kind UNION x0nq_fixed_dom_fst     *)
(* (_snd)" and the two reductions as place maps. The charts of a model on    *)
(* the places of strict kind are extended over the new fibres                *)
(* (COMPONENT_CHART_EXTEND_DISCS).                                           *)
let X0NQ_FULL_CHARTS_EXPLICIT_JOIN = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws.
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
        (!f y. f IN w1 /\
               ~((iota o r1) f = ring_0(x0_function_field k N)) /\
               curve_place (k,x0_function_field k N) (laurent_const k) y /\
               frob_on_places_geom_level k q N
                (frob_on_places_geom_level k q N y) = y /\
               ~(y IN Ws)
               ==> isum {W | W IN x0nq_fixed_dom_fst k k0 hq N q v red sp
                                    Ws /\
                             place_spec_reduce_fst k0 hq N q sp W = y /\
                             ~(curve_ord
                                (modular_function_field_bar k0 hq (N * q))
                                W f = &0)}
                        (\W. curve_ord
                              (modular_function_field_bar k0 hq (N * q))
                              W f) =
                   curve_ord (x0_function_field k N) y ((iota o r1) f)) /\
        (!f y. f IN w2 /\
               ~((iota o r2) f = ring_0(x0_function_field k N)) /\
               curve_place (k,x0_function_field k N) (laurent_const k) y /\
               frob_on_places_geom_level k q N
                (frob_on_places_geom_level k q N y) = y /\
               ~(y IN Ws)
               ==> isum {W | W IN x0nq_fixed_dom_snd k k0 hq N q v red sp
                                    Ws /\
                             place_spec_reduce_snd k0 hq N q sp W = y /\
                             ~(curve_ord
                                (modular_function_field_bar k0 hq (N * q))
                                W f = &0)}
                        (\W. curve_ord
                              (modular_function_field_bar k0 hq (N * q))
                              W f) =
                   curve_ord (x0_function_field k N) y ((iota o r2) f)) /\
        (!y. curve_place
              (subfield_generated (x0_function_field k N)
                 (IMAGE (laurent_const k o red) v),x0_function_field k N)
              I y /\
             ~(y IN Ws)
             ==> ?z. z IN w1 /\
                     curve_ord (x0_function_field k N) y ((iota o r1) z) =
                     &1 /\
                     (!W. curve_place
                           (k0,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) W /\
                          place_spec_reduce_fst k0 hq N q sp W = y
                          ==> z IN W)) /\
        (!y. curve_place
              (subfield_generated (x0_function_field k N)
                 (IMAGE (laurent_const k o red) v),x0_function_field k N)
              I y /\
             ~(y IN Ws)
             ==> ?z. z IN w2 /\
                     curve_ord (x0_function_field k N) y ((iota o r2) z) =
                     &1 /\
                     (!W. curve_place
                           (k0,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) W /\
                          place_spec_reduce_snd k0 hq N q sp W = y
                          ==> z IN W)) /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W
             ==> W IN
                   ({W' | curve_place
                               (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) W' /\
                              place_spec_strict_fst k k0 hq N q sp W'} UNION
                    x0nq_fixed_dom_fst k k0 hq N q v red sp Ws) /\
                 ~(W IN
                     ({W' | curve_place
                                 (k0,modular_function_field_bar k0 hq (N * q))
                                 (laurent_const k0) W' /\
                                place_spec_strict_snd k k0 hq N q sp W'} UNION
                      x0nq_fixed_dom_snd k k0 hq N q v red sp Ws)) /\
                 ~(place_spec_reduce_fst k0 hq N q sp W IN Ws) \/
                 W IN
                   ({W' | curve_place
                               (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) W' /\
                              place_spec_strict_snd k k0 hq N q sp W'} UNION
                    x0nq_fixed_dom_snd k k0 hq N q v red sp Ws) /\
                 ~(W IN
                     ({W' | curve_place
                                 (k0,modular_function_field_bar k0 hq (N * q))
                                 (laurent_const k0) W' /\
                                place_spec_strict_fst k k0 hq N q sp W'} UNION
                      x0nq_fixed_dom_fst k k0 hq N q v red sp Ws)) /\
                 ~(place_spec_reduce_fst k0 hq N q sp W IN Ws) \/
                 ~(W IN
                     ({W' | curve_place
                                 (k0,modular_function_field_bar k0 hq (N * q))
                                 (laurent_const k0) W' /\
                                place_spec_strict_fst k k0 hq N q sp W'} UNION
                      x0nq_fixed_dom_fst k k0 hq N q v red sp Ws)) /\
                 ~(W IN
                     ({W' | curve_place
                                 (k0,modular_function_field_bar k0 hq (N * q))
                                 (laurent_const k0) W' /\
                                place_spec_strict_snd k k0 hq N q sp W'} UNION
                      x0nq_fixed_dom_snd k k0 hq N q v red sp Ws)) /\
                 place_spec_reduce_fst k0 hq N q sp W IN Ws)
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
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th ->
      let ths =
        CONJUNCTS(GEN_REWRITE_RULE I [x0nq_full_charts_setting] th) in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i ths)
       [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19;20;22;23;24;25]) THEN
      ASSUME_TAC(CONJUNCT1(REWRITE_RULE[valuation_lies_over] (el 5 ths))) THEN
      LABEL_TAC "WS" (MATCH_MP (MESON[]
        `(!w:M. w IN s <=> w IN t) ==> (!w. w IN s ==> w IN t)`)
        (el 21 ths)))
   (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2]) THEN
      LABEL_TAC "DG1" (el 3 ths) THEN LABEL_TAC "DG2" (el 4 ths) THEN
      LABEL_TAC "CO1" (el 5 ths) THEN LABEL_TAC "CO2" (el 6 ths) THEN
      LABEL_TAC "PART" (el 7 ths))) THEN
  MP_TAC(SPEC_ALL X0NQ_COMPONENT_CHART_SND) THEN
  MP_TAC(SPEC_ALL X0NQ_COMPONENT_CHART_FST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "CH1") (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "CH2") (K ALL_TAC)) THEN
  W(fun (asl,w) ->
     let cs = conjuncts w in
     SUBGOAL_THEN (mk_conj(el 0 cs,el 2 cs)) STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC COMPONENT_CHART_EXTEND_DISCS THEN
    EXISTS_TAC
     `{u | curve_place (k:A ring,x0_function_field k N) (laurent_const k) u /\
           frob_on_places_geom_level k q N
            (frob_on_places_geom_level k q N u) = u}` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
      DISCH_THEN(fun th ->
        USE_THEN "WS" (fun ws -> ASSUME_TAC(MATCH_MP ws th))) THEN
      CONJ_TAC THENL
       [POP_ASSUM MP_TAC THEN REWRITE_TAC[SS_PLACES; IN_ELIM_THM] THEN
        SIMP_TAC[];
        MATCH_MP_TAC X0NQ_FROB_SQ_FIXES_SS_PLACES_GEOM THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[x0nq_fixed_dom_fst; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "DG1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  W(fun (asl,w) ->
     let cs = conjuncts w in
     SUBGOAL_THEN (mk_conj(el 1 cs,el 3 cs)) STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC COMPONENT_CHART_EXTEND_DISCS THEN
    EXISTS_TAC
     `{u | curve_place (k:A ring,x0_function_field k N) (laurent_const k) u /\
           frob_on_places_geom_level k q N
            (frob_on_places_geom_level k q N u) = u}` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
      DISCH_THEN(fun th ->
        USE_THEN "WS" (fun ws -> ASSUME_TAC(MATCH_MP ws th))) THEN
      CONJ_TAC THENL
       [POP_ASSUM MP_TAC THEN REWRITE_TAC[SS_PLACES; IN_ELIM_THM] THEN
        SIMP_TAC[];
        MATCH_MP_TAC X0NQ_FROB_SQ_FIXES_SS_PLACES_GEOM THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[x0nq_fixed_dom_snd; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "DG2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

(* THE STATEMENT FROM THE DEGREE LAWS ON THE NEW FIBRES AND COORDINATES: the *)
(* curve facts and the partition of the places hold in the setting.          *)
let X0NQ_FULL_CHARTS_EXPLICIT_OF_LAWS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        (!f y. f IN w1 /\
               ~((iota o r1) f = ring_0(x0_function_field k N)) /\
               curve_place (k,x0_function_field k N) (laurent_const k) y /\
               frob_on_places_geom_level k q N
                (frob_on_places_geom_level k q N y) = y /\
               ~(y IN Ws)
               ==> isum {W | W IN x0nq_fixed_dom_fst k k0 hq N q v red sp
                                    Ws /\
                             place_spec_reduce_fst k0 hq N q sp W = y /\
                             ~(curve_ord
                                (modular_function_field_bar k0 hq (N * q))
                                W f = &0)}
                        (\W. curve_ord
                              (modular_function_field_bar k0 hq (N * q))
                              W f) =
                   curve_ord (x0_function_field k N) y ((iota o r1) f)) /\
        (!f y. f IN w2 /\
               ~((iota o r2) f = ring_0(x0_function_field k N)) /\
               curve_place (k,x0_function_field k N) (laurent_const k) y /\
               frob_on_places_geom_level k q N
                (frob_on_places_geom_level k q N y) = y /\
               ~(y IN Ws)
               ==> isum {W | W IN x0nq_fixed_dom_snd k k0 hq N q v red sp
                                    Ws /\
                             place_spec_reduce_snd k0 hq N q sp W = y /\
                             ~(curve_ord
                                (modular_function_field_bar k0 hq (N * q))
                                W f = &0)}
                        (\W. curve_ord
                              (modular_function_field_bar k0 hq (N * q))
                              W f) =
                   curve_ord (x0_function_field k N) y ((iota o r2) f)) /\
        (!y. curve_place
              (subfield_generated (x0_function_field k N)
                 (IMAGE (laurent_const k o red) v),x0_function_field k N)
              I y /\
             ~(y IN Ws)
             ==> ?z. z IN w1 /\
                     curve_ord (x0_function_field k N) y ((iota o r1) z) =
                     &1 /\
                     (!W. curve_place
                           (k0,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) W /\
                          place_spec_reduce_fst k0 hq N q sp W = y
                          ==> z IN W)) /\
        (!y. curve_place
              (subfield_generated (x0_function_field k N)
                 (IMAGE (laurent_const k o red) v),x0_function_field k N)
              I y /\
             ~(y IN Ws)
             ==> ?z. z IN w2 /\
                     curve_ord (x0_function_field k N) y ((iota o r2) z) =
                     &1 /\
                     (!W. curve_place
                           (k0,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) W /\
                          place_spec_reduce_snd k0 hq N q sp W = y
                          ==> z IN W))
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
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SET") (LABEL_TAC "LAWS")) THEN
  MP_TAC(SPEC_ALL X0NQ_FULL_CHARTS_EXPLICIT_JOIN) THEN
  ANTS_TAC THENL
   [USE_THEN "SET" (fun th ->
      REWRITE_TAC[th; MATCH_MP X0NQ_FULL_CHARTS_BASICS th;
                  MATCH_MP X0NQ_FULL_CHARTS_PARTITION th]) THEN
    USE_THEN "LAWS" ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

type_invention_error := mg_x0model_explicit_saved_tie;;
the_interface := mg_x0model_explicit_saved_interface;;
