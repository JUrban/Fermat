(* ========================================================================= *)
(* A place of the residue curve of X_0(N) is known by the nonunits of the    *)
(* finite chart; the finite chart at the places of X_0(N q) over an affine   *)
(* place.                                                                    *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*   CURVE_PLACE_NONUNIT_POS_ORD    at a place the nonunits are 0 and the    *)
(*       elements of positive order;                                         *)
(*   CURVE_PLACE_NONUNIT_SUB_CONST  if y - c is a nonunit for a constant c,  *)
(*       then y lies in the place and is a nonunit iff c = 0;                *)
(*   CURVE_EVAL_NONUNIT             the value of a nonunit at a place of     *)
(*       degree one is 0.                                                    *)
(* The finite chart x0n_chart_fin k0 hq N v (the functions of level N over   *)
(* k0 that are integral over v[j]) and a place map sp of the level N that    *)
(* reduces divisors, with r = modular_red_loc_hom the reduction of the       *)
(* localized modular ring:                                                   *)
(*   MODULAR_FIBREMODEL_SPPLACE_EQ_OF_BFIN_NONUNITS  let P be a place of     *)
(*       the level N over k0 whose specialization sp P holds j. A place Q of *)
(*       the residue curve that holds the reduction of the finite chart, and *)
(*       at which r b is a nonunit whenever b is a nonunit at P, is sp P.    *)
(*       (If not, a function b of the chart has different values at sp P     *)
(*       and at Q; with a the value of b at P, b - a is a nonunit at P, so   *)
(*       r b - red a is a nonunit at Q, and the value of r b at sp P is      *)
(*       red a: the two values are equal.)                                   *)
(* At X_0(N q), for a place U of level N q:                                  *)
(*   X0NQ_REDUCE_FST_RESTRICTION_PLACE   the restriction of U to the level N *)
(*       is a place;                                                         *)
(*   PLACE_SPECIALIZATION_JBAR_SUB_NONUNIT  at a place of level N whose      *)
(*       specialization holds j, j - a is a nonunit for some a in v (the     *)
(*       pole law of the specialization read backwards);                     *)
(*   X0NQ_BFIN_IN_PLACE_OVER_AFFINE      the finite chart lies in U when     *)
(*       the first reduction of U is an affine place;                        *)
(*   X0NQ_RESTRICTION_NONUNIT_EVAL       a function of level N that is a     *)
(*       nonunit of the restriction has the value 0 at U.                    *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_x0node_glue_sep_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_bfin.ml";;
type_invention_error := true;;

let mg_x0node_glue_sep_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Nonunits of a place                                                       *)
(* ------------------------------------------------------------------------- *)

(* The nonunits of a place: 0 and the elements of positive order.            *)
let CURVE_PLACE_NONUNIT_POS_ORD = prove
 (`!k l (h:A->B) w x.
     curve_place (k,l) h w /\ x IN ring_carrier l
     ==> (x IN w /\ ~ring_unit (subring_generated l w) x <=>
          x = ring_0 l \/ &0 < curve_ord l w x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_UNIT_INV_EQ] THEN
  ASM_CASES_TAC `(x:B) IN w` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_PLACE_NONUNIT_ORD) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ASM_MESON_TAC[CURVE_PLACE_MEM_OF_ORD_NONNEG; INT_LT_IMP_LE]]);;

(* If y - c is a nonunit of a place for a constant c, then y lies in the     *)
(* place, and y is a nonunit iff c = 0.                                      *)
let CURVE_PLACE_NONUNIT_SUB_CONST = prove
 (`!k l (h:A->B) w y c.
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     y IN ring_carrier l /\ c IN ring_carrier k /\
     ring_sub l y (h c) IN w /\
     ~ring_unit (subring_generated l w) (ring_sub l y (h c))
     ==> y IN w /\
         ((y = ring_0 l \/ ~(ring_inv l y IN w)) <=> c = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ h c IN w`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l y ((h:A->B) c) = ring_0 l \/
    ~(ring_inv l (ring_sub l y (h c)) IN w)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `~ring_unit (subring_generated l w) (ring_sub l y ((h:A->B) c))` THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_UNIT_INV_EQ] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN w` ASSUME_TAC THENL
   [SUBGOAL_THEN `y:B = ring_add l (ring_sub l y (h (c:A))) (h c)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE `y = ring_add r (ring_sub r y z) (z:B)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `c:A = ring_0 k` THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_sub l y ((h:A->B) c) = ring_0 l \/
      ~(ring_inv l (ring_sub l y (h c)) IN w)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) (ring_0 k) = ring_0 l` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated l w)
     {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `{z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`]
     CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated l (w:B->bool)`;
    `{z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`;
    `y:B`; `ring_sub l y ((h:A->B) c)`] IN_RING_IDEAL_SUB) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RING_SUB_SUBRING_GENERATED] THEN
  SUBGOAL_THEN `ring_sub l y (ring_sub l y ((h:A->B) c)) = h c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE `ring_sub r y (ring_sub r y z) = (z:B)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) c = ring_0 l) /\ ring_inv l (h c) IN w`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_INV]);;

(* At a place of degree one the value of a nonunit is 0.                     *)
let CURVE_EVAL_NONUNIT = prove
 (`!k l (h:A->B) w f.
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     curve_place_degree (k,l) h w = 1 /\
     f IN w /\ (f = ring_0 l \/ ~(ring_inv l f IN w))
     ==> curve_eval (k,l) h w f = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`;
                 `ring_0 k:A`] CURVE_HAS_VALUE_EQ_EVAL) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  SUBGOAL_THEN `(h:A->B) (ring_0 k) = ring_0 l` SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
    CURVE_PLACE_NONUNIT_ORD) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The specialization of a place of the level N is known by the nonunits of  *)
(* the finite chart                                                          *)
(* ------------------------------------------------------------------------- *)

(* Let P be a place of the level N over k0 whose specialization holds j. A   *)
(* place Q of the residue curve that holds the reduction of the finite       *)
(* chart, and at which the reduction of b is a nonunit whenever b is a       *)
(* nonunit at P, is the specialization of P.                                 *)
let MODULAR_FIBREMODEL_SPPLACE_EQ_OF_BFIN_NONUNITS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp P Q.
     field k0 /\ algebraically_closed_field k0 /\
     algebraic_extension(rational_field,k0) hq /\ prime q /\
     ~(N = 0) /\ ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
     field k /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     IMAGE red v = ring_carrier k /\
     (!a. a IN v ==> (red a = ring_0 k <=>
                      a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
     (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                      (laurent_const k0) w
          ==> curve_place (k,x0_function_field k N) (laurent_const k)
                          (sp w)) /\
     place_spec_reduces_divisors k k0 hq N v red sp /\
     curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
       P /\
     modular_jq k IN sp P /\
     curve_place (k,x0_function_field k N) (laurent_const k) Q /\
     (!b. b IN x0n_chart_fin k0 hq N v
          ==> modular_red_loc_hom (k0,k) v red N b IN Q) /\
     (!b. b IN x0n_chart_fin k0 hq N v /\ b IN P /\
          ~ring_unit
            (subring_generated (modular_function_field_bar k0 hq N) P) b
          ==> ~ring_unit (subring_generated (x0_function_field k N) Q)
                         (modular_red_loc_hom (k0,k) v red N b))
     ==> sp P = Q`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker ty rd cp jp cq hA hB" THEN
  (* the base, the charts, the reduction on the constants and on j *)
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `v:B->bool`; `m:B->bool`; `red:B->A`] X0N_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hh") (CONJUNCTS_THEN2
   (LABEL_TAC "vs") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "ack") (K ALL_TAC))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`] X0N_GAUSS_CHARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "c0" (el 0 ths) THEN LABEL_TAC "cj" (el 1 ths) THEN
    LABEL_TAC "cv" (el 5 ths) THEN LABEL_TAC "ce" (el 9 ths) THEN
    LABEL_TAC "cs" (el 10 ths)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`] X0N_CHART_RINGS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sr" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`;
                 `k:A ring`; `red:B->A`]
    MODULAR_RED_LOC_HOM_AFFINEBASE_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "rh" (el 0 ths) THEN LABEL_TAC "rk" (el 1 ths) THEN
    LABEL_TAC "rj" (el 2 ths)) THEN
  (* the two function fields; the places P and Q have degree one *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fe")] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fx")] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`;
                 `P:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "d0")] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`;
                 `Q:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dq")] THEN
  USE_THEN "cp" (LABEL_TAC "vp" o el 1 o CONJUNCTS o
    MATCH_MP CURVE_PLACE_IMP) THEN
  USE_THEN "cq" (fun th -> let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
    LABEL_TAC "vq" (el 1 ths) THEN LABEL_TAC "qs" (el 3 ths)) THEN
  (* j lies in Q; if sp P is not Q, a function b of the chart has different *)
  (* values at the two places                                               *)
  SUBGOAL_THEN `modular_jq (k:A ring) IN Q` (LABEL_TAC "jq") THENL
   [USE_THEN "rj" (SUBST1_TAC o SYM) THEN USE_THEN "hA" MATCH_MP_TAC THEN
    USE_THEN "cj" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_THEN(LABEL_TAC "ne") THEN
  USE_THEN "cs" (MP_TAC o SPECL
   [`(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (P:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
    `Q:(((1->num)->A)#((1->num)->A)->bool)->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ty" MATCH_MP_TAC THEN
    USE_THEN "cp" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:((1->num)->B)#((1->num)->B)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "bc") (LABEL_TAC "bn"))) THEN
  (* the value a of b at P lies in v, and the value of r b at sp P is red a *)
  USE_THEN "ce" (MP_TAC o SPECL
   [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `b:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `a = curve_eval (k0:B ring,modular_function_field_bar k0 hq N)
                   (laurent_const k0) P
                   (b:((1->num)->B)#((1->num)->B)->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bp") (CONJUNCTS_THEN2
   (LABEL_TAC "av") (CONJUNCTS_THEN2 (LABEL_TAC "rs") (LABEL_TAC "ev")))) THEN
  SUBGOAL_THEN
   `b IN modular_localized (k0,k) v (red:B->A) N /\
    laurent_const k0 (a:B) IN modular_localized (k0,k) v red N /\
    laurent_const k0 a IN x0n_chart_fin k0 hq N v`
  (CONJUNCTS_THEN2 (LABEL_TAC "bw") (CONJUNCTS_THEN2 (LABEL_TAC "aw")
    (LABEL_TAC "af"))) THENL
   [USE_THEN "cv" (MP_TAC o SPEC `a:B`) THEN
    USE_THEN "av" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "af0" o CONJUNCT1) THEN
    USE_THEN "c0" (fun th ->
      MP_TAC(SPEC `b:((1->num)->B)#((1->num)->B)->bool` th) THEN
      MP_TAC(SPEC `laurent_const (k0:B ring) a` th)) THEN
    USE_THEN "af0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "bc" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* b - a is a nonunit at P *)
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`;
    `P:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `b:((1->num)->B)#((1->num)->B)->bool`] CURVE_EVAL_SUB_CONST_NONUNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dp") (LABEL_TAC "dn")) THEN
  (* so its reduction r b - red a is a nonunit at Q *)
  USE_THEN "hB" (MP_TAC o SPEC
   `ring_sub (modular_function_field_bar (k0:B ring) hq N) b
             (laurent_const k0 a)`) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[];
      USE_THEN "dp" ACCEPT_TAC;
      USE_THEN "vp" (fun th ->
        REWRITE_TAC[MATCH_MP VALUATION_SUBRING_UNIT_INV_EQ th]) THEN
      USE_THEN "dn" MP_TAC THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  USE_THEN "hA" (MP_TAC o SPEC
   `ring_sub (modular_function_field_bar (k0:B ring) hq N) b
             (laurent_const k0 a)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_red_loc_hom (k0,k) v (red:B->A) N
      (ring_sub (modular_function_field_bar (k0:B ring) hq N) b
                (laurent_const k0 a)) =
    ring_sub (x0_function_field k N)
      (modular_red_loc_hom (k0,k) v red N b) (laurent_const k (red a))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                   `N:num`] X0N_GAUSS_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING o
      el 6 o CONJUNCTS) THEN
    USE_THEN "rh" (MP_TAC o SPECL
     [`b:((1->num)->B)#((1->num)->B)->bool`; `laurent_const (k0:B ring) a`] o
     MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
    USE_THEN "rk" (fun th -> USE_THEN "av" (fun av ->
      REWRITE_TAC[MATCH_MP th av])) THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                x0_function_field; RING_SUB_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tq") THEN
  DISCH_THEN(fun th -> USE_THEN "vq" (fun vq -> USE_THEN "tq" (fun tq ->
    LABEL_TAC "tn" (REWRITE_RULE
     [MATCH_MP VALUATION_SUBRING_UNIT_INV_EQ vq; tq] th)))) THEN
  (* hence the value of r b at Q is red a, as it is at sp P *)
  USE_THEN "cq" (LABEL_TAC "mq" o
    MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  SUBGOAL_THEN `(red:B->A) a IN ring_carrier k` (LABEL_TAC "rak") THENL
   [USE_THEN "im" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    USE_THEN "av" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_red_loc_hom (k0,k) v (red:B->A) N b IN Q`
  (LABEL_TAC "rq") THENL
   [USE_THEN "hA" MATCH_MP_TAC THEN USE_THEN "bc" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k:A ring,x0_function_field k N) (laurent_const k) Q
      (modular_red_loc_hom (k0,k) v (red:B->A) N b) = red (a:B)`
  (LABEL_TAC "eq") THENL
   [MATCH_MP_TAC CURVE_EVAL_UNIQUE THEN
    EXISTS_TAC
     `{y | y IN Q /\
           (y = ring_0 (x0_function_field (k:A ring) N) \/
            ~(ring_inv (x0_function_field k N) y IN Q))}` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`x0_function_field (k:A ring) N`;
      `Q:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `{y | y IN Q /\
            (y = ring_0 (x0_function_field (k:A ring) N) \/
             ~(ring_inv (x0_function_field k N) y IN Q))}`;
      `modular_red_loc_hom (k0,k) v (red:B->A) N
         (b:((1->num)->B)#((1->num)->B)->bool)`;
      `laurent_const (k:A ring) ((red:B->A) a)`]
     VALUATION_SUBRING_IDEAL_SUB_SYM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "qs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        USE_THEN "rq" ACCEPT_TAC;
        USE_THEN "fx" (MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
        DISCH_THEN(MATCH_MP_TAC o MATCH_MP
         (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
        USE_THEN "rak" ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "tq" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "tn" MP_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  REMOVE_THEN "bn" MP_TAC THEN
  USE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "eq" (fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The restriction of a place of level N q to the level N, and the finite    *)
(* chart of a place whose specialization holds j                             *)
(* ------------------------------------------------------------------------- *)

(* The restriction of a place of level N q along the first degeneracy map    *)
(* is a place of level N.                                                    *)
let X0NQ_REDUCE_FST_RESTRICTION_PLACE = prove
 (`!(k0:B ring) (hq:real->B) N q U.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
     ~(N = 0) /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) U
     ==> curve_place (k0,modular_function_field_bar k0 hq N)
           (laurent_const k0)
           {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                hecke_alpha_bar k0 N q x IN U}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `hecke_alpha_bar (k0:B ring) N q`;
    `U:(((1->num)->B)#((1->num)->B)->bool)->bool`] CURVE_PLACE_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
      ASM_SIMP_TAC[FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME];
      UNDISCH_TAC
       `curve_place ((k0:B ring),modular_function_field_bar k0 hq (N * q))
          (laurent_const k0) U` THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar]];
    REWRITE_TAC[]]);;

(* A place of level N whose specialization holds j: j - a is a nonunit of    *)
(* the place for some a in v (else j would have a pole at the                *)
(* specialization).                                                          *)
let PLACE_SPECIALIZATION_JBAR_SUB_NONUNIT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic P.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\
     valuation_subring k0 v /\
     place_specialization k k0 hq N q v m red sp sppic /\
     curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
       P /\
     modular_jq k IN sp P
     ==> ?a. a IN v /\
             ring_sub (modular_function_field_bar k0 hq N)
               (modular_jbar k0 hq) (laurent_const k0 a) IN P /\
             ~ring_unit
               (subring_generated (modular_function_field_bar k0 hq N) P)
               (ring_sub (modular_function_field_bar k0 hq N)
                  (modular_jbar k0 hq) (laurent_const k0 a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[place_specialization] THEN STRIP_TAC THEN
  mg_x0node_vars ["sp"; "P"]
   (fun vs -> MP_TAC(ISPECL
      [`k:A ring`; `x0_function_field (k:A ring) N`;
       `laurent_const (k:A ring)`; mk_comb(hd vs,hd(tl vs));
       `modular_jq (k:A ring)`] CURVE_PLACE_ORD_NONNEG)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  mg_x0node_vars ["P"]
   (fun vs -> FIRST_X_ASSUM(MP_TAC o SPECL vs o
      GEN_REWRITE_RULE I [place_spec_d0_j_pole])) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM]) THEN
  ASM_REWRITE_TAC[INT_NOT_LT; NOT_FORALL_THM; NOT_IMP; INT_NOT_LE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  mg_x0node_vars ["P"]
   (fun vs -> MP_TAC(ISPECL
      ([`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `laurent_const (k0:B ring)`] @ vs @
       [`ring_sub (modular_function_field_bar k0 hq N)
           (modular_jbar k0 hq) (laurent_const k0 (a:B))`])
      CURVE_PLACE_NONUNIT_POS_ORD)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
      MODULAR_JBAR_IN_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[modular_function_field_bar];
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
      MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The finite chart at the places of level N q over an affine place          *)
(* ------------------------------------------------------------------------- *)

(* The finite chart lies in every place of level N q whose first reduction   *)
(* is an affine place (such a place holds the constants and j, and the       *)
(* chart is integral over v[j]).                                             *)
let X0NQ_BFIN_IN_PLACE_OVER_AFFINE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    w U b.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
     place_specialization k k0 hq N q v m red sp sppic /\
     ~(N = 0) /\ valuation_subring k0 v /\
     is_affine_geom_place k N w /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) U /\
     place_spec_reduce_fst k0 hq N q sp U = w /\
     b IN x0n_chart_fin k0 hq N v
     ==> b IN U`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[place_spec_reduce_fst; IS_AFFINE_GEOM_PLACE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  mg_x0node_vars
   ["k0"; "hq"; "N"; "q"; "v"; "U"; "b"]
   (fun vs -> MP_TAC(ISPECL vs X0NQ_BFIN_IN_VALUATION_SUBRING)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ABBREV_TAC
   `PV = {x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
              hecke_alpha_bar k0 N q x IN U}` THEN
  SUBGOAL_THEN
   `curve_place (k0:B ring,modular_function_field_bar k0 hq N)
      (laurent_const k0) PV`
  ASSUME_TAC THENL
   [EXPAND_TAC "PV" THEN MATCH_MP_TAC X0NQ_REDUCE_FST_RESTRICTION_PLACE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  mg_x0node_vars ["U"]
   (fun vs -> MP_TAC(ISPECL
      ([`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`] @ vs) CURVE_PLACE_IMP)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[valuation_subring; subring_of; SUBSET];
    ALL_TAC] THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "PV"]
   (fun vs -> MP_TAC(ISPECL vs PLACE_SPECIALIZATION_JBAR_SUB_NONUNIT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  mg_x0node_vars ["PV"]
   (fun vs -> MP_TAC(ISPECL
      ([`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `laurent_const (k0:B ring)`] @ vs @
       [`modular_jbar (k0:B ring) hq`; `a:B`])
      CURVE_PLACE_NONUNIT_SUB_CONST)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
        MODULAR_JBAR_IN_BASE_CHANGE) THEN
      ASM_REWRITE_TAC[modular_function_field_bar];
      ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN EXPAND_TAC "PV" THEN
  REWRITE_TAC[IN_ELIM_THM; hecke_alpha_bar] THEN
  ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JQ_COEFFEMB] THEN SIMP_TAC[]);;

(* A function of level N that is a nonunit of the restriction of a place of  *)
(* level N q has the value 0 at that place.                                  *)
let X0NQ_RESTRICTION_NONUNIT_EVAL = prove
 (`!(k0:B ring) (hq:real->B) N q U b.
     algebraically_closed_field k0 /\
     ring_homomorphism(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) U /\
     b IN {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
               hecke_alpha_bar k0 N q x IN U} /\
     ~ring_unit
       (subring_generated (modular_function_field_bar k0 hq N)
         {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
              hecke_alpha_bar k0 N q x IN U}) b
     ==> curve_eval (k0,modular_function_field_bar k0 hq (N * q))
           (laurent_const k0) U b = ring_0 k0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ABBREV_TAC
   `PV = {x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
              hecke_alpha_bar k0 N q x IN U}` THEN
  SUBGOAL_THEN
   `curve_place (k0:B ring,modular_function_field_bar k0 hq N)
      (laurent_const k0) PV`
  ASSUME_TAC THENL
   [EXPAND_TAC "PV" THEN MATCH_MP_TAC X0NQ_REDUCE_FST_RESTRICTION_PLACE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    MODULAR_FUNCTION_FIELD_BAR_LEVEL_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(b:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ b IN U`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(b:((1->num)->B)#((1->num)->B)->bool) IN PV` THEN
    EXPAND_TAC "PV" THEN REWRITE_TAC[IN_ELIM_THM; hecke_alpha_bar];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_EVAL_NONUNIT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION];
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~ring_unit (subring_generated (modular_function_field_bar k0 hq N) PV)
               (b:((1->num)->B)#((1->num)->B)->bool)` THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_UNIT_INV_EQ] THEN
  SUBGOAL_THEN
   `ring_0 (modular_function_field_bar k0 hq (N * q)) =
    ring_0 (modular_function_field_bar (k0:B ring) hq N) /\
    ring_inv (modular_function_field_bar k0 hq (N * q)) b =
    ring_inv (modular_function_field_bar k0 hq N) b`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      REWRITE_TAC[I_THM] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      MP_TAC(ISPECL
       [`modular_function_field_bar (k0:B ring) hq N`;
        `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `I:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`] FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[I_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `b:((1->num)->B)#((1->num)->B)->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (modular_function_field_bar (k0:B ring) hq N) b IN PV <=>
    ring_inv (modular_function_field_bar k0 hq N) b IN U`
  SUBST1_TAC THENL
   [EXPAND_TAC "PV" THEN REWRITE_TAC[IN_ELIM_THM; hecke_alpha_bar] THEN
    ASM_SIMP_TAC[RING_INV];
    CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_glue_sep_saved_interface;;
type_invention_error := mg_x0node_glue_sep_saved_tie;;
