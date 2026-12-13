(* ========================================================================= *)
(* The two charts of a prolongation tuple of level N q on the places of      *)
(* strict kind: the value of a function of the smooth local ring at a place  *)
(* and the value of its residue at the reduction of the place, from the      *)
(* one-sided divisor law of that side.                                       *)
(*                                                                           *)
(* The one-sided divisor law at a place u of the residue curve that is not   *)
(* fixed by the square of Frobenius is the degree law of the chart on the    *)
(* fibre of the places of strict kind over u. The degree law gives the       *)
(* regularity of the residues and the pointwise law                          *)
(* (CHART_FIBRE_REGULAR_OF_DEGREE, CHART_FIBRE_POINTWISE of                  *)
(* FLT/mg_x0model_fibres.ml); the pointwise law at a place W of degree one   *)
(* says that the value of r at W lies in v and that the residue of r has     *)
(* the reduced value at u.                                                   *)
(*                                                                           *)
(* Contents:                                                                 *)
(* - CURVE_PLACE_ORD_SUB_POS_OF_INV_NOT_IN;                                  *)
(* - X0NQ_SMOOTH_LOCAL_RING_FST_VALUE_OF_DIVISOR_LAW,                        *)
(*   X0NQ_SMOOTH_LOCAL_RING_SND_VALUE_OF_DIVISOR_LAW.                        *)
(* ========================================================================= *)

let mg_x0node_fst_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_base3.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_fibres.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ecssjperfect.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/curvelocalplaces.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_affinebaseint.ml";;
type_invention_error := false;;
needs "FLT/valuationsuptop.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_jbarchart.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/fibremodelcentre.ml";;
type_invention_error := false;;
needs "FLT/fibremodelspplace.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/placespecredlevel.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveplacemapcompat.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvedivisorfilter.ml";;
type_invention_error := true;;

let mg_x0node_fst_base_saved_interface = !the_interface;;
prioritize_num();;
(* ------------------------------------------------------------------------- *)
(* At a place where the inverse of y - x is not regular, x - y has positive  *)
(* order.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_ORD_SUB_POS_OF_INV_NOT_IN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) w x y.
     curve_place (k,l) h w /\ x IN ring_carrier l /\ y IN ring_carrier l /\
     ~(ring_inv l (ring_sub l y x) IN w)
     ==> &0 < curve_ord l w (ring_sub l x y)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pw xl yl ninv" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_inv l (ring_sub l (y:B) x)`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l (y:B) x`] CURVE_ORD_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l (y:B) x`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_SUB; RING_INV; RING_NEG_SUB] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN INT_ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* The value of the first smooth local ring from the one-sided first         *)
(* divisor law                                                               *)
(* ------------------------------------------------------------------------- *)

(* A prolongation tuple over a place specialization with the one-sided       *)
(* first divisor law. A function r of w1 that is regular at every place of   *)
(* strict first kind with the first reduction of W has at W a value a in v,  *)
(* and its first residue has the value red a at the first reduction of W.    *)
(* (The law is the degree law of the first chart on the fibre of the places  *)
(* of strict first kind over u; the degree law gives the regularity of the   *)
(* residue and the pointwise law: CHART_FIBRE_REGULAR_OF_DEGREE and          *)
(* CHART_FIBRE_POINTWISE.)                                                   *)
let X0NQ_SMOOTH_LOCAL_RING_FST_VALUE_OF_DIVISOR_LAW = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 W r.
     field k0 /\ algebraically_closed_field k0 /\
         algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
         valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
         ring_homomorphism(subring_generated k0 v,k) red /\
         hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
         q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
         ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
         ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
         k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
         (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
     (!f D u. f IN w1 /\ ~(r1 f = ring_0(x0_function_field_full kr N)) /\ D IN
         group_carrier(free_abelian_group {W | curve_place
         (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W})
         /\ (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
         (laurent_const k0) W ==> dest_frag D W = curve_ord
         (modular_function_field_bar k0 hq (N * q)) W f) /\ curve_place
         (k,x0_function_field k N) (laurent_const k) u /\
         ~(frob_on_places_geom_level k q N (frob_on_places_geom_level k q N u)
         = u) ==> dest_frag (frag_extend (frag_of o place_spec_reduce_fst k0 hq
         N q sp) (frag_extend (\W. if place_spec_strict_fst k k0 hq N q sp W
         then frag_of W else frag_0) D)) u = curve_ord (x0_function_field k N)
         u (iota(r1 f))) /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
         k0) W /\ place_spec_strict_fst k k0 hq N q sp W /\
     r IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ r IN w1 /\
     r IN prolong_tuple_smooth_local_ring_fst k k0 hq q N sp w1
         (place_spec_reduce_fst k0 hq N q sp W)
     ==> ?a. a IN v /\ (r IN W /\ (r = laurent_const k0 a \/ &0 < curve_ord
         (modular_function_field_bar k0 hq (N * q)) W (ring_sub
         (modular_function_field_bar k0 hq (N * q)) r (laurent_const k0 a))))
         /\
             ((iota(r1 r)) IN (place_spec_reduce_fst k0 hq N q sp W) /\
                 ((iota(r1 r)) = laurent_const k (red a) \/ &0 < curve_ord
                 (x0_function_field k N) (place_spec_reduce_fst k0 hq N q sp W)
                 (ring_sub (x0_function_field k N) (iota(r1 r)) (laurent_const
                 k (red a)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun t ->
    let vs,_ = strip_forall(concl t) in
    if length vs = 3 then LABEL_TAC "law" t else ASSUME_TAC t)
    (CONJUNCTS th)) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `valuation_subring (k0:B ring) v` (LABEL_TAC "vs") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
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
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
      `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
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
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)) (ring_0 (x0_function_field_full
       (kr:C ring) N)) = ring_0 (x0_function_field (k:A ring) N)`
  (LABEL_TAC "i0") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  mg_x0node_ants [] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  mg_x0node_ants [] THEN
  DISCH_THEN(LABEL_TAC "pd" o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
      q)`; `laurent_const (k0:B ring)`; `v:B->bool`; `x0_function_field (k:A
      ring) N`; `laurent_const (k:A ring) o (red:B->A)`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) o
      (r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`]
      REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  mg_x0node_ants [] THEN
  DISCH_THEN(LABEL_TAC "sv" o CONJUNCT1) THEN
  ABBREV_TAC
   `u = place_spec_reduce_fst (k0:B ring) hq N q
       (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool))
       (W:((((1->num)->B)#((1->num)->B)->bool)->bool))` THEN
  SUBGOAL_THEN `curve_place ((k:A ring),x0_function_field k N) (laurent_const
      k) u` (LABEL_TAC "pu") THENL
   [MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
       `v:B->bool`; `m:B->bool`; `red:B->A`;
       `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
       `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
       `W:((((1->num)->B)#((1->num)->B)->bool)->bool)`] X0NQ_REDUCE_FST_PLACE)
       THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(frob_on_places_geom_level (k:A ring) q N
       (frob_on_places_geom_level k q N u) =
           (u:((((1->num)->A)#((1->num)->A)->bool)->bool)))`
  (LABEL_TAC "nf") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [place_spec_strict_fst]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:((1->num)->B)#((1->num)->B)->bool) IN
      (W:((((1->num)->B)#((1->num)->B)->bool)->bool))` (LABEL_TAC "rW") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
      [PROLONG_TUPLE_SMOOTH_LOCAL_RING_FST]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `W:((((1->num)->B)#((1->num)->B)->bool)->bool)` o
        CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = {P | curve_place ((k0:B ring),modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) P /\
             place_spec_strict_fst (k:A ring) k0 hq N q
                 (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                 ((((1->num)->A)#((1->num)->A)->bool)->bool)) P /\
             place_spec_reduce_fst k0 hq N q sp P =
                 (u:((((1->num)->A)#((1->num)->A)->bool)->bool))}` THEN
  SUBGOAL_THEN
   `!P:((((1->num)->B)#((1->num)->B)->bool)->bool). P IN d <=>
        curve_place ((k0:B ring),modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) P /\
        place_spec_strict_fst (k:A ring) k0 hq N q
            (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->A)#((1->num)->A)->bool)->bool)) P /\
        place_spec_reduce_fst k0 hq N q sp P =
            (u:((((1->num)->A)#((1->num)->A)->bool)->bool))`
  (LABEL_TAC "dmem") THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:((1->num)->B)#((1->num)->B)->bool. f IN w1 /\
       ~(((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)) o
       (r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool))) f = ring_0(x0_function_field (k:A
       ring) N))
        ==> isum {P:((((1->num)->B)#((1->num)->B)->bool)->bool) | P IN d /\
            ~(curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) P f
            = &0)}
                 (\P. curve_ord (modular_function_field_bar (k0:B ring) hq (N *
                     q)) P f) =
            curve_ord (x0_function_field (k:A ring) N) u ((iota o r1) f)`
  (LABEL_TAC "deg") THENL
   [X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN REWRITE_TAC[o_THM]
       THEN INTRO_TAC "fw fres" THEN
    SUBGOAL_THEN
     `~((r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))
         (f:((1->num)->B)#((1->num)->B)->bool) = ring_0(x0_function_field_full
         (kr:C ring) N))`
    (LABEL_TAC "fr") THENL
     [DISCH_TAC THEN REMOVE_THEN "fres" MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
        q)`; `laurent_const (k0:B ring)`; `v:B->bool`; `x0_function_field (k:A
        ring) N`; `laurent_const (k:A ring) o (red:B->A)`;
        `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) o
        (r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `f:((1->num)->B)#((1->num)->B)->bool`] REGULAR_PROLONGATION_NONZERO)
        THEN
    mg_x0node_ants [o_THM] THEN INTRO_TAC "fl f0" THEN
    mg_x0node_use "pd" [`f:((1->num)->B)#((1->num)->B)->bool`] [] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `D:(((((1->num)->B)#((1->num)->B)->bool)->bool))frag` (CONJUNCTS_THEN2
      (LABEL_TAC "dc") (CONJUNCTS_THEN2 (LABEL_TAC "dv") (K ALL_TAC)))) THEN
    mg_x0node_use "law" [`f:((1->num)->B)#((1->num)->B)->bool`;
        `D:(((((1->num)->B)#((1->num)->B)->bool)->bool))frag`;
        `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`] [] THEN
    REWRITE_TAC[CURVE_FILTER_IMAGE_APPLY] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `!x:((((1->num)->B)#((1->num)->B)->bool)->bool). x IN
        frag_support D ==> curve_place ((k0:B ring),modular_function_field_bar
        k0 hq (N * q)) (laurent_const k0) x`
    (LABEL_TAC "sup") THENL
     [USE_THEN "dc" MP_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{P:((((1->num)->B)#((1->num)->B)->bool)->bool) | P IN d /\ ~(curve_ord
         (modular_function_field_bar (k0:B ring) hq (N * q)) P
         (f:((1->num)->B)#((1->num)->B)->bool) = &0)} =
      {x | x IN frag_support D /\
           place_spec_strict_fst (k:A ring) k0 hq N q
               (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
               ((((1->num)->A)#((1->num)->A)->bool)->bool)) x /\
           place_spec_reduce_fst k0 hq N q sp x =
               (u:((((1->num)->A)#((1->num)->A)->bool)->bool))}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC
         `x:((((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "dmem" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "sup" (MP_TAC o SPEC
          `x:((((1->num)->B)#((1->num)->B)->bool)->bool)`) THEN
      USE_THEN "dv" (MP_TAC o SPEC
          `x:((((1->num)->B)#((1->num)->B)->bool)->bool)`) THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN
      ASM_CASES_TAC `curve_place ((k0:B ring),modular_function_field_bar k0 hq
          (N * q)) (laurent_const k0) x` THEN ASM_REWRITE_TAC[] THENL
       [DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT; SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[ISUM_RESTRICT_SET] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)` THEN DISCH_TAC
        THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "dv" MATCH_MP_TAC THEN USE_THEN "sup" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:((1->num)->B)#((1->num)->B)->bool. f IN
       ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q)) /\ ~(f =
       ring_0(modular_function_field_bar (k0:B ring) hq (N * q)))
        ==> FINITE {P:((((1->num)->B)#((1->num)->B)->bool)->bool) | P IN d /\
            ~(curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) P f
            = &0)}`
  (LABEL_TAC "fin") THENL
   [X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    mg_x0node_use "pd" [`f:((1->num)->B)#((1->num)->B)->bool`] [] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `D:(((((1->num)->B)#((1->num)->B)->bool)->bool))frag` (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "dv") (K ALL_TAC)))) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support
        (D:(((((1->num)->B)#((1->num)->B)->bool)->bool))frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `P:((((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
    USE_THEN "dmem" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    mg_x0node_use "dv" [`P:((((1->num)->B)#((1->num)->B)->bool)->bool)`] []
        THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
      q)`; `laurent_const (k0:B ring)`; `v:B->bool`; `x0_function_field (k:A
      ring) N`; `laurent_const (k:A ring) o (red:B->A)`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) o
      (r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool))->bool`]
    CHART_FIBRE_REGULAR_OF_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "reg") THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
      q)`; `laurent_const (k0:B ring)`; `v:B->bool`; `x0_function_field (k:A
      ring) N`; `laurent_const (k:A ring) o (red:B->A)`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) o
      (r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool))->bool`]
    CHART_FIBRE_POINTWISE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC
       `P:((((1->num)->B)#((1->num)->B)->bool)->bool)` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`W:((((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `r:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ANTS_TAC THENL
   [USE_THEN "dmem" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
      [PROLONG_TUPLE_SMOOTH_LOCAL_RING_FST]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  ABBREV_TAC
   `a = curve_eval (k0:B ring,modular_function_field_bar (k0:B ring) hq (N *
       q)) (laurent_const k0) (W:((((1->num)->B)#((1->num)->B)->bool)->bool))
                   (r:((1->num)->B)#((1->num)->B)->bool)` THEN
  INTRO_TAC "ru av rv" THEN
  mg_x0node_use "sv" [`a:B`] [] THEN INTRO_TAC "ak sa" THEN
  EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
         `laurent_const (k0:B ring)`;
         `W:((((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `r:((1->num)->B)#((1->num)->B)->bool`; `a:B`] CURVE_HAS_VALUE_EVAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    USE_THEN "rv" (DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
                                    (LABEL_TAC "ninv")) THEN
    DISJ2_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
         `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
     CURVE_PLACE_ORD_SUB_POS_OF_INV_NOT_IN) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "pu" (MP_TAC o el 3 o CONJUNCTS o MATCH_MP CURVE_PLACE_IMP)
      THEN REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "sa" MP_TAC THEN REWRITE_TAC[o_THM]]]);;
(* ------------------------------------------------------------------------- *)
(* The value of the second smooth local ring from the one-sided second
    *)
(* divisor law                                                               *)
(* ------------------------------------------------------------------------- *)

(* A prolongation tuple over a place specialization with the one-sided       *)
(* second divisor law. A function r of w2 that is regular at every place of
    *)
(* strict second kind with the second reduction of W has at W a value a in v,
    *)
(* and its second residue has the value red a at the second reduction of W.
    *)
(* (The law is the degree law of the second chart on the fibre of the places
    *)
(* of strict second kind over u; the degree law gives the regularity of the
    *)
(* residue and the pointwise law: CHART_FIBRE_REGULAR_OF_DEGREE and          *)
(* CHART_FIBRE_POINTWISE.)                                                   *)
let X0NQ_SMOOTH_LOCAL_RING_SND_VALUE_OF_DIVISOR_LAW = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 W r.
     field k0 /\ algebraically_closed_field k0 /\
         algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
         valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
         ring_homomorphism(subring_generated k0 v,k) red /\
         hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
         q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
         ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
         ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
         k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
         (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
     (!f D u. f IN w2 /\ ~(r2 f = ring_0(x0_function_field_full kr N)) /\ D IN
         group_carrier(free_abelian_group {W | curve_place
         (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W})
         /\ (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
         (laurent_const k0) W ==> dest_frag D W = curve_ord
         (modular_function_field_bar k0 hq (N * q)) W f) /\ curve_place
         (k,x0_function_field k N) (laurent_const k) u /\
         ~(frob_on_places_geom_level k q N (frob_on_places_geom_level k q N u)
         = u) ==> dest_frag (frag_extend (frag_of o place_spec_reduce_snd k0 hq
         N q sp) (frag_extend (\W. if place_spec_strict_snd k k0 hq N q sp W
         then frag_of W else frag_0) D)) u = curve_ord (x0_function_field k N)
         u (iota(r2 f))) /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
         k0) W /\ place_spec_strict_snd k k0 hq N q sp W /\
     r IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ r IN w2 /\
     r IN prolong_tuple_smooth_local_ring_snd k k0 hq q N sp w2
         (place_spec_reduce_snd k0 hq N q sp W)
     ==> ?a. a IN v /\ (r IN W /\ (r = laurent_const k0 a \/ &0 < curve_ord
         (modular_function_field_bar k0 hq (N * q)) W (ring_sub
         (modular_function_field_bar k0 hq (N * q)) r (laurent_const k0 a))))
         /\
             ((iota(r2 r)) IN (place_spec_reduce_snd k0 hq N q sp W) /\
                 ((iota(r2 r)) = laurent_const k (red a) \/ &0 < curve_ord
                 (x0_function_field k N) (place_spec_reduce_snd k0 hq N q sp W)
                 (ring_sub (x0_function_field k N) (iota(r2 r)) (laurent_const
                 k (red a)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun t ->
    let vs,_ = strip_forall(concl t) in
    if length vs = 3 then LABEL_TAC "law" t else ASSUME_TAC t)
    (CONJUNCTS th)) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `valuation_subring (k0:B ring) v` (LABEL_TAC "vs") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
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
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
      `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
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
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)) (ring_0 (x0_function_field_full
       (kr:C ring) N)) = ring_0 (x0_function_field (k:A ring) N)`
  (LABEL_TAC "i0") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  mg_x0node_ants [] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  mg_x0node_ants [] THEN
  DISCH_THEN(LABEL_TAC "pd" o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
      q)`; `laurent_const (k0:B ring)`; `v:B->bool`; `x0_function_field (k:A
      ring) N`; `laurent_const (k:A ring) o (red:B->A)`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) o
      (r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`]
      REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  mg_x0node_ants [] THEN
  DISCH_THEN(LABEL_TAC "sv" o CONJUNCT1) THEN
  ABBREV_TAC
   `u = place_spec_reduce_snd (k0:B ring) hq N q
       (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool))
       (W:((((1->num)->B)#((1->num)->B)->bool)->bool))` THEN
  SUBGOAL_THEN `curve_place ((k:A ring),x0_function_field k N) (laurent_const
      k) u` (LABEL_TAC "pu") THENL
   [MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
       `v:B->bool`; `m:B->bool`; `red:B->A`;
       `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
       `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
       `W:((((1->num)->B)#((1->num)->B)->bool)->bool)`] X0NQ_REDUCE_SND_PLACE)
       THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(frob_on_places_geom_level (k:A ring) q N
       (frob_on_places_geom_level k q N u) =
           (u:((((1->num)->A)#((1->num)->A)->bool)->bool)))`
  (LABEL_TAC "nf") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [place_spec_strict_snd]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:((1->num)->B)#((1->num)->B)->bool) IN
      (W:((((1->num)->B)#((1->num)->B)->bool)->bool))` (LABEL_TAC "rW") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
      [PROLONG_TUPLE_SMOOTH_LOCAL_RING_SND]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `W:((((1->num)->B)#((1->num)->B)->bool)->bool)` o
        CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = {P | curve_place ((k0:B ring),modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) P /\
             place_spec_strict_snd (k:A ring) k0 hq N q
                 (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                 ((((1->num)->A)#((1->num)->A)->bool)->bool)) P /\
             place_spec_reduce_snd k0 hq N q sp P =
                 (u:((((1->num)->A)#((1->num)->A)->bool)->bool))}` THEN
  SUBGOAL_THEN
   `!P:((((1->num)->B)#((1->num)->B)->bool)->bool). P IN d <=>
        curve_place ((k0:B ring),modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) P /\
        place_spec_strict_snd (k:A ring) k0 hq N q
            (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->A)#((1->num)->A)->bool)->bool)) P /\
        place_spec_reduce_snd k0 hq N q sp P =
            (u:((((1->num)->A)#((1->num)->A)->bool)->bool))`
  (LABEL_TAC "dmem") THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:((1->num)->B)#((1->num)->B)->bool. f IN w2 /\
       ~(((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)) o
       (r2:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool))) f = ring_0(x0_function_field (k:A
       ring) N))
        ==> isum {P:((((1->num)->B)#((1->num)->B)->bool)->bool) | P IN d /\
            ~(curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) P f
            = &0)}
                 (\P. curve_ord (modular_function_field_bar (k0:B ring) hq (N *
                     q)) P f) =
            curve_ord (x0_function_field (k:A ring) N) u ((iota o r2) f)`
  (LABEL_TAC "deg") THENL
   [X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN REWRITE_TAC[o_THM]
       THEN INTRO_TAC "fw fres" THEN
    SUBGOAL_THEN
     `~((r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))
         (f:((1->num)->B)#((1->num)->B)->bool) = ring_0(x0_function_field_full
         (kr:C ring) N))`
    (LABEL_TAC "fr") THENL
     [DISCH_TAC THEN REMOVE_THEN "fres" MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
        q)`; `laurent_const (k0:B ring)`; `v:B->bool`; `x0_function_field (k:A
        ring) N`; `laurent_const (k:A ring) o (red:B->A)`;
        `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) o
        (r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `f:((1->num)->B)#((1->num)->B)->bool`] REGULAR_PROLONGATION_NONZERO)
        THEN
    mg_x0node_ants [o_THM] THEN INTRO_TAC "fl f0" THEN
    mg_x0node_use "pd" [`f:((1->num)->B)#((1->num)->B)->bool`] [] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `D:(((((1->num)->B)#((1->num)->B)->bool)->bool))frag` (CONJUNCTS_THEN2
      (LABEL_TAC "dc") (CONJUNCTS_THEN2 (LABEL_TAC "dv") (K ALL_TAC)))) THEN
    mg_x0node_use "law" [`f:((1->num)->B)#((1->num)->B)->bool`;
        `D:(((((1->num)->B)#((1->num)->B)->bool)->bool))frag`;
        `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`] [] THEN
    REWRITE_TAC[CURVE_FILTER_IMAGE_APPLY] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `!x:((((1->num)->B)#((1->num)->B)->bool)->bool). x IN
        frag_support D ==> curve_place ((k0:B ring),modular_function_field_bar
        k0 hq (N * q)) (laurent_const k0) x`
    (LABEL_TAC "sup") THENL
     [USE_THEN "dc" MP_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{P:((((1->num)->B)#((1->num)->B)->bool)->bool) | P IN d /\ ~(curve_ord
         (modular_function_field_bar (k0:B ring) hq (N * q)) P
         (f:((1->num)->B)#((1->num)->B)->bool) = &0)} =
      {x | x IN frag_support D /\
           place_spec_strict_snd (k:A ring) k0 hq N q
               (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
               ((((1->num)->A)#((1->num)->A)->bool)->bool)) x /\
           place_spec_reduce_snd k0 hq N q sp x =
               (u:((((1->num)->A)#((1->num)->A)->bool)->bool))}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC
         `x:((((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "dmem" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "sup" (MP_TAC o SPEC
          `x:((((1->num)->B)#((1->num)->B)->bool)->bool)`) THEN
      USE_THEN "dv" (MP_TAC o SPEC
          `x:((((1->num)->B)#((1->num)->B)->bool)->bool)`) THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN
      ASM_CASES_TAC `curve_place ((k0:B ring),modular_function_field_bar k0 hq
          (N * q)) (laurent_const k0) x` THEN ASM_REWRITE_TAC[] THENL
       [DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT; SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[ISUM_RESTRICT_SET] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)` THEN DISCH_TAC
        THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "dv" MATCH_MP_TAC THEN USE_THEN "sup" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:((1->num)->B)#((1->num)->B)->bool. f IN
       ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q)) /\ ~(f =
       ring_0(modular_function_field_bar (k0:B ring) hq (N * q)))
        ==> FINITE {P:((((1->num)->B)#((1->num)->B)->bool)->bool) | P IN d /\
            ~(curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) P f
            = &0)}`
  (LABEL_TAC "fin") THENL
   [X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    mg_x0node_use "pd" [`f:((1->num)->B)#((1->num)->B)->bool`] [] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `D:(((((1->num)->B)#((1->num)->B)->bool)->bool))frag` (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "dv") (K ALL_TAC)))) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support
        (D:(((((1->num)->B)#((1->num)->B)->bool)->bool))frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `P:((((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
    USE_THEN "dmem" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    mg_x0node_use "dv" [`P:((((1->num)->B)#((1->num)->B)->bool)->bool)`] []
        THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
      q)`; `laurent_const (k0:B ring)`; `v:B->bool`; `x0_function_field (k:A
      ring) N`; `laurent_const (k:A ring) o (red:B->A)`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) o
      (r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool))->bool`]
    CHART_FIBRE_REGULAR_OF_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "reg") THEN
  MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N *
      q)`; `laurent_const (k0:B ring)`; `v:B->bool`; `x0_function_field (k:A
      ring) N`; `laurent_const (k:A ring) o (red:B->A)`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) o
      (r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool))->bool`]
    CHART_FIBRE_POINTWISE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC
       `P:((((1->num)->B)#((1->num)->B)->bool)->bool)` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`W:((((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `r:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ANTS_TAC THENL
   [USE_THEN "dmem" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
      [PROLONG_TUPLE_SMOOTH_LOCAL_RING_SND]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  ABBREV_TAC
   `a = curve_eval (k0:B ring,modular_function_field_bar (k0:B ring) hq (N *
       q)) (laurent_const k0) (W:((((1->num)->B)#((1->num)->B)->bool)->bool))
                   (r:((1->num)->B)#((1->num)->B)->bool)` THEN
  INTRO_TAC "ru av rv" THEN
  mg_x0node_use "sv" [`a:B`] [] THEN INTRO_TAC "ak sa" THEN
  EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
         `laurent_const (k0:B ring)`;
         `W:((((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `r:((1->num)->B)#((1->num)->B)->bool`; `a:B`] CURVE_HAS_VALUE_EVAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    USE_THEN "rv" (DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
                                    (LABEL_TAC "ninv")) THEN
    DISJ2_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
         `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
     CURVE_PLACE_ORD_SUB_POS_OF_INV_NOT_IN) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "pu" (MP_TAC o el 3 o CONJUNCTS o MATCH_MP CURVE_PLACE_IMP)
      THEN REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "sa" MP_TAC THEN REWRITE_TAC[o_THM]]]);;
type_invention_error := mg_x0node_fst_base_saved_tie;;
the_interface := mg_x0node_fst_base_saved_interface;;
