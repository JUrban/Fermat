(* ========================================================================= *)
(* The node value law of a prolongation tuple from its regularity law, at    *)
(* places that the square of Frobenius fixes.                                *)
(*                                                                           *)
(* Let (redbar,iota,(w1,r1),(w2,r2)) be a prolongation tuple of the field of *)
(* level N q over a place specialization sp, and Ws a set of places w of     *)
(* x0_function_field k N with Frobenius(Frobenius w) = w. If the tuple has   *)
(* the regularity law for Ws, it has the node value law for Ws               *)
(* (X0NQ_NODE_VALUE_LAW_OF_REGULARITY_LAW_FIXED): a function f whose two     *)
(* residues are not 0 and whose divisor avoids the places over the pair      *)
(* (w, Frobenius w) has residues with a common value c at w and at           *)
(* Frobenius w, and c is not 0.                                              *)
(*                                                                           *)
(* HOW. A place U of level N q with first reduction w has second reduction   *)
(* Frobenius w (X0NQ_REDUCE_SND_OF_FROBENIUS_SQUARE_FIXED: the law d1 of the *)
(* place specialization, and the image of places under the arithmetic        *)
(* Frobenius is injective, ARITH_FROB_C_IMAGE_INJECTIVE). So f has order 0   *)
(* at every place over w; f and 1/f lie in both valuation rings (their       *)
(* residues are not 0), the regularity law gives values c of the residues    *)
(* of f and c' of the first residue of 1/f, and c c' = 1.                    *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_nodevalue_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_width_base.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_phigenconj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigensum.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigendesc.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_qcoeffwidth.ml";;
type_invention_error := false;;
needs "FLT/mf_sigmatransport.ml";;
type_invention_error := false;;
needs "FLT/mf_zcyclo.ml";;
type_invention_error := false;;
needs "FLT/mf_ellcurve.ml";;
type_invention_error := false;;
needs "FLT/mf_ecgroup.ml";;
type_invention_error := false;;
needs "FLT/mf_ecclass.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_fricke.ml";;
type_invention_error := false;;
needs "FLT/mf_wpqexp.ml";;
type_invention_error := false;;
needs "FLT/mf_levelnstruct.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorsqn.ml";;
type_invention_error := false;;
needs "FLT/mf_heckemodp.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgred.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgeigen.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeintegral.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeint.ml";;
type_invention_error := false;;
needs "FLT/mf_cyclorational.ml";;
type_invention_error := false;;
needs "FLT/mf_esinj.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_jqintegral.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqfield.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
type_invention_error := false;;
needs "FLT/mf_deltadiag.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_basechangefix.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sharpmonic.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfield.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_base3.ml";;
type_invention_error := true;;

let mg_x0model_nodevalue_base_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The image of a set under the arithmetic Frobenius determines the set      *)
(* (the arithmetic Frobenius is a permutation: ARITH_FROB_C_SEMILINEAR).     *)
(* ------------------------------------------------------------------------- *)

let ARITH_FROB_C_IMAGE_INJECTIVE = prove
 (`!(k:A ring) q N (s:(((1->num)->A)#((1->num)->A)->bool)->bool) t.
     perfect_field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
     IMAGE (FST(arith_frob_c k q N)) s = IMAGE (FST(arith_frob_c k q N)) t
     ==> s = t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`] ARITH_FROB_C_SEMILINEAR) THEN
  ASM_REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INJECTIVE o CONJUNCT1) THEN
  SPEC_TAC(`FST(arith_frob_c (k:A ring) q
      N)`,`f:(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)`) THEN
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "inj") THEN DISCH_THEN(LABEL_TAC "im") THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THENL
   [SUBGOAL_THEN
       `(f:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)) x IN IMAGE f t` MP_TAC THENL
     [USE_THEN "im" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]];
    SUBGOAL_THEN
        `(f:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) x IN IMAGE f s` MP_TAC THENL
     [USE_THEN "im" SUBST1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A place U of level N q whose first reduction w is fixed by the square of  *)
(* Frobenius has the second reduction Frobenius w.                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_REDUCE_SND_OF_FROBENIUS_SQUARE_FIXED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) w U.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
     ~(N = 0) /\ algebraically_closed_field k /\ ring_char k = q /\
     place_specialization k k0 hq N q v m red sp sppic /\ curve_place
         (k,x0_function_field k N) (laurent_const k) w /\ IMAGE
         (FST(arith_frob_c k q N)) (IMAGE (FST(arith_frob_c k q N)) w) = w /\
         curve_place (k0,modular_function_field_bar k0 hq (N * q))
         (laurent_const k0) U /\ place_spec_reduce_fst k0 hq N q sp U = w
     ==> place_spec_reduce_snd k0 hq N q sp U = IMAGE (FST(arith_frob_c k q N))
         w`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk0 hh pq n0 ac chk ps wp f2 up rf" THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` (LABEL_TAC "pf") THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `v:B->bool`; `m:B->bool`; `red:B->A`;
                     `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                     ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                 `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                     bool)->
                     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;
                     `U:(((1->num)->B)#((1->num)->B)->bool)->bool`]
                     X0NQ_REDUCE_SND_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sp") THEN
  USE_THEN "ps" (MP_TAC o el 6 o CONJUNCTS o
    GEN_REWRITE_RULE I [place_specialization]) THEN
  REWRITE_TAC[place_spec_d1] THEN
  DISCH_THEN(MP_TAC o SPEC `U:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
  ASM_REWRITE_TAC[GSYM place_spec_reduce_fst; GSYM place_spec_reduce_snd] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `place_spec_reduce_snd (k0:B
      ring) hq N q (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool)) U`]
    ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (LABEL_TAC "c1")
    (fun th -> REWRITE_TAC[th])) THEN
  MATCH_MP_TAC ARITH_FROB_C_IMAGE_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `q:num`; `N:num`] THEN
  USE_THEN "f2" SUBST1_TAC THEN
  REMOVE_THEN "c1" (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE NODE VALUE LAW FROM THE REGULARITY LAW, for a set Ws of places of     *)
(* x0_function_field k N that the square of Frobenius fixes.                 *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_VALUE_LAW_OF_REGULARITY_LAW_FIXED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 Ws.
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
         /\
     (!w. w IN Ws ==> curve_place (k,x0_function_field k N) (laurent_const k) w
         /\ IMAGE (FST(arith_frob_c k q N)) (IMAGE (FST(arith_frob_c k q N)) w)
         = w) /\
     prolong_tuple_regularity_law k k0 hq q N sp kr
         (redbar,iota,(w1,r1),(w2,r2)) Ws
     ==> prolong_tuple_node_value_law k k0 hq q N sp kr
         (redbar,iota,(w1,r1),(w2,r2)) Ws`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ack0 alg pq n0 vlo fk chk hr hai hbi ps fkr hres ires kres \
             pt ac wsp rl" THEN
  REWRITE_TAC[PROLONG_TUPLE_NODE_VALUE_LAW] THEN
  MAP_EVERY X_GEN_TAC [`f:((1->num)->B)#((1->num)->B)->bool`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN
  INTRO_TAC "f1 f2 nz1 nz2 wW avoid" THEN
  REMOVE_THEN "wsp" (MP_TAC o SPEC
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "wp fr2" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,(k0:B ring)) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [USE_THEN "alg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  (* the two valuation rings and their residue maps *)
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
      `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_TUPLE_RESIDUE_HOMS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fFB fXK s1 s2 v1 v2 h1 h2" THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
      `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_TUPLE_RESIDUE_KERNELS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "k1") (LABEL_TAC "k2") o
    REWRITE_RULE[o_THM]) THEN
  (* f is not 0 and 1/f lies in both rings *)
  MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`; `x0_function_field (k:A
      ring) N`;
      `((iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))) o
      ((r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)))`;
      `f:((1->num)->B)#((1->num)->B)->bool`]
    RESIDUE_KERNEL_UNIT) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INTRO_TAC "fc fn0 i1 fi" THEN
  MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`; `x0_function_field (k:A
      ring) N`;
      `((iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))) o
      ((r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool)))`;
      `f:((1->num)->B)#((1->num)->B)->bool`]
    RESIDUE_KERNEL_UNIT) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "i2" o el 2 o CONJUNCTS) THEN
  (* f has order 0 at the places over w *)
  SUBGOAL_THEN
   `!U. curve_place ((k0:B ring),modular_function_field_bar (k0:B ring) hq (N *
       q)) (laurent_const k0) U /\ place_spec_reduce_fst (k0:B ring) hq N q
       (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)) U =
       (w:(((1->num)->A)#((1->num)->A)->bool)->bool) ==> curve_ord
       (modular_function_field_bar (k0:B ring) hq (N * q)) U f = &0`
  (LABEL_TAC "ordz") THENL
   [X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    REMOVE_THEN "avoid" (MP_TAC o SPEC
        `U:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC X0NQ_REDUCE_SND_OF_FROBENIUS_SQUARE_FIXED THEN
    MAP_EVERY EXISTS_TAC
     [`v:B->bool`; `m:B->bool`; `red:B->A`;
         `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!U. curve_place ((k0:B ring),modular_function_field_bar (k0:B ring) hq (N
       * q)) (laurent_const k0) U /\ place_spec_reduce_fst (k0:B ring) hq N q
       (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)) U =
       (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
         ==> &0 <= curve_ord (modular_function_field_bar (k0:B ring) hq (N *
             q)) U f) /\
    (!U. curve_place ((k0:B ring),modular_function_field_bar (k0:B ring) hq (N
        * q)) (laurent_const k0) U /\ place_spec_reduce_fst (k0:B ring) hq N q
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) U =
        (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
         ==> &0 <= curve_ord (modular_function_field_bar (k0:B ring) hq (N *
             q)) U (ring_inv (modular_function_field_bar (k0:B ring) hq (N *
             q)) f))`
  (CONJUNCTS_THEN2 (LABEL_TAC "nn1") (LABEL_TAC "nn2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
       STRIP_TAC THENL
     [ASM_SIMP_TAC[INT_LE_REFL];
      MP_TAC(ISPECL [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N
          * q)`; `laurent_const (k0:B ring)`;
                     `U:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                        `f:((1->num)->B)#((1->num)->B)->bool`] CURVE_ORD_INV)
                        THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  (* the regularity law at f and at 1/f *)
  USE_THEN "rl" (MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [PROLONG_TUPLE_REGULARITY_LAW]) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`ring_inv (modular_function_field_bar (k0:B ring) hq (N * q))
        (f:((1->num)->B)#((1->num)->B)->bool)`;
        `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] th) THEN
    MP_TAC(SPECL [`f:((1->num)->B)#((1->num)->B)->bool`;
        `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 (LABEL_TAC "cc")
    (CONJUNCTS_THEN2 (LABEL_TAC "hv1") (LABEL_TAC "hv2")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c':A` (CONJUNCTS_THEN2 (LABEL_TAC "cc'")
    (LABEL_TAC "hv1'" o CONJUNCT1))) THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  (* the common value is not 0: the values of the first residues of f and  *)
  (* of 1/f at w have the product 1                                        *)
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dg") THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f) IN
       ring_carrier(x0_function_field (k:A ring) N) /\
    (iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
        ((r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) (ring_inv
        (modular_function_field_bar (k0:B ring) hq (N * q)) f)) IN
        ring_carrier(x0_function_field (k:A ring) N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated (modular_function_field_bar (k0:B ring)
         hq (N * q)) ((w1:(((1->num)->B)#((1->num)->B)->bool)->bool))`;
         `x0_function_field (k:A ring) N`;
                     `((iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))) o
                        ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)))`;
                        `f:((1->num)->B)#((1->num)->B)->bool`]
        RING_HOMOMORPHISM_IN_CARRIER);
      MP_TAC(ISPECL [`subring_generated (modular_function_field_bar (k0:B ring)
          hq (N * q)) ((w1:(((1->num)->B)#((1->num)->B)->bool)->bool))`;
          `x0_function_field (k:A ring) N`;
                     `((iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))) o
                        ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                        (((1->num)->C)#((1->num)->C)->bool)))`; `ring_inv
                        (modular_function_field_bar (k0:B ring) hq (N * q))
                        (f:((1->num)->B)#((1->num)->B)->bool)`]
        RING_HOMOMORPHISM_IN_CARRIER)] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const
      (k:A ring)`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                     `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool))
                     ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool)) f)`; `ring_0 (k:A
                     ring)`]
    CURVE_HAS_VALUE_EQ_EVAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const
      (k:A ring)`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                     `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool))
                     ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool)) (ring_inv
                     (modular_function_field_bar (k0:B ring) hq (N * q)) f))`;
                     `c':A`]
    CURVE_HAS_VALUE_EQ_EVAL) THEN
  ASM_REWRITE_TAC[RING_0] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const
      (k:A ring)`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                     `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool))
                     ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool)) f)`;
                 `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool))
                     ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool)) (ring_inv
                     (modular_function_field_bar (k0:B ring) hq (N * q)) f))`]
                     CURVE_EVAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (x0_function_field (k:A ring) N)
       ((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) f))
       ((iota:(((1->num)->C)#((1->num)->C)->bool)->
       (((1->num)->A)#((1->num)->A)->bool))
       ((r1:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) (ring_inv
       (modular_function_field_bar (k0:B ring) hq (N * q)) f))) =
    ring_1 (x0_function_field (k:A ring) N)`
  SUBST1_TAC THENL
   [USE_THEN "h1" (fun th ->
      MP_TAC(SPECL [`f:((1->num)->B)#((1->num)->B)->bool`; `ring_inv
          (modular_function_field_bar (k0:B ring) hq (N * q))
          (f:((1->num)->B)#((1->num)->B)->bool)`]
        (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED; o_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const
      (k:A ring)`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] CURVE_EVAL_1)
                     THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_nodevalue_base_saved_interface;;
type_invention_error := mg_x0model_nodevalue_base_saved_tie;;
