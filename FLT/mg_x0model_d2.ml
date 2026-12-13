(* ========================================================================= *)
(* The law d2 of a place map of X_0(N) that reduces divisors.                *)
(*                                                                           *)
(* Notation of FLT/mg_x0model_fibreid.ml. For a place u of LN whose image    *)
(* sp u is not fixed by the square of the Frobenius map F on the places of   *)
(* FB there is exactly one place W0 of L over u along beta whose             *)
(* restriction along alpha has the image F (sp u), and W0 is unramified      *)
(* over u along beta: X0NQ_SPPLACE_D2_OF_LEVEL. It replaces the three cases  *)
(* of the law (a smooth point of the modular equation, a singular point, a   *)
(* pole) by one argument, with no coupling of two coordinates.               *)
(*                                                                           *)
(* The proof. Let u2 be a place of FB with F u2 = sp u (F is onto). For a    *)
(* chart function x of the kind of u with image p the fibre identity says    *)
(* that the product over the places W over u of the                          *)
(* (g - p(sp (W restricted along alpha)))^e(W) is (g - p(u2))^q              *)
(* (g - p(F (sp u))), for all g in k; the e(W) add up to q + 1               *)
(* (X0NQ_FIBRE_DEGREE_SUM). The values of p at the three kinds of places     *)
(* are additive in x, so FIBRE_VALUES_LAWS applies: each sp (W restricted    *)
(* along alpha) has the values of F (sp u) or those of u2, hence is one of   *)
(* the two (a place is known by the values of the chart functions); and if   *)
(* F (sp u) and u2 differ, exactly one W has the values of F (sp u), with    *)
(* e(W) = 1 (X0NQ_FIBRE_PLACE_LAWS). The first half is the law d1 of         *)
(* FLT/mg_x0model_d1.ml.                                                     *)
(* ========================================================================= *)

let mg_x0model_d2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_fibreid.ml";;
type_invention_error := true;;

let mg_x0model_d2_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The places of L over a place u of LN along beta: finitely many, the       *)
(* ramification indices are positive with sum q + 1, and the order at W of   *)
(* beta x is the index times the order of x at u.                            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIBRE_DEGREE_SUM = prove
 (`
    !(k0:B ring) (hq:real->B) N q u. field k0 /\ algebraically_closed_field k0
    /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\ prime q /\ ~(q
    divides N) /\ curve_place (k0,modular_function_field_bar k0 hq N)
    (laurent_const k0) u ==> FINITE {W | curve_place
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W /\ {x |
    x IN ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0
    N q x IN W} = u} /\ nsum {W | curve_place (k0,modular_function_field_bar
    k0 hq (N * q)) (laurent_const k0) W /\ {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0 N q
    x IN W} = u} (\W. (ramification_index (subring_generated
    (modular_function_field_bar k0 hq N) u,subring_generated
    (modular_function_field_bar k0 hq (N * q)) W) (hecke_beta_bar k0 N q) {x |
    x IN W /\ (x = ring_0(modular_function_field_bar k0 hq (N * q)) \/
    ~(ring_inv (modular_function_field_bar k0 hq (N * q)) x IN W))})) = q + 1
    /\ (!W. W IN {W | curve_place (k0,modular_function_field_bar k0 hq (N *
    q)) (laurent_const k0) W /\ {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0 N q
    x IN W} = u} ==> 1 <= (ramification_index (subring_generated
    (modular_function_field_bar k0 hq N) u,subring_generated
    (modular_function_field_bar k0 hq (N * q)) W) (hecke_beta_bar k0 N q) {x |
    x IN W /\ (x = ring_0(modular_function_field_bar k0 hq (N * q)) \/
    ~(ring_inv (modular_function_field_bar k0 hq (N * q)) x IN W))})) /\ (!W
    x. W IN {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
    (laurent_const k0) W /\ {x | x IN ring_carrier(modular_function_field_bar
    k0 hq N) /\ hecke_beta_bar k0 N q x IN W} = u} /\ x IN
    ring_carrier(modular_function_field_bar k0 hq N) ==> curve_ord
    (modular_function_field_bar k0 hq (N * q)) W (hecke_beta_bar k0 N q x) =
    &(ramification_index (subring_generated (modular_function_field_bar k0 hq
    N) u,subring_generated (modular_function_field_bar k0 hq (N * q)) W)
    (hecke_beta_bar k0 N q) {x | x IN W /\ (x =
    ring_0(modular_function_field_bar k0 hq (N * q)) \/ ~(ring_inv
    (modular_function_field_bar k0 hq (N * q)) x IN W))}) * curve_ord
    (modular_function_field_bar k0 hq N) u x)
 `,
  let uv = `u:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and xv = `x:((1->num)->B)#((1->num)->B)->bool`
  and lnt = `LN:(((1->num)->B)#((1->num)->B)->bool)ring`
  and lt = `L:(((1->num)->B)#((1->num)->B)->bool)ring`
  and k0c = `laurent_const (k0:B ring)`
  and beta = `hecke_beta_bar (k0:B ring) N q` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_HECKE_BETA_BAR_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; uv]
    X0NQ_FIBRE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `LN = modular_function_field_bar (k0:B ring) hq N` THEN
  ABBREV_TAC `L = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  MP_TAC(ISPECL
   [`k0:B ring`; lt; `hecke_beta_bar (k0:B ring) N q o laurent_const k0`;
    k0c] CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `!W. (!z. z IN ring_carrier LN
             ==> (hecke_beta_bar (k0:B ring) N q z IN W <=> z IN u)) <=>
        {x | x IN ring_carrier LN /\ hecke_beta_bar k0 N q x IN W} = u`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k0,LN) (laurent_const (k0:B ring)) /\
    field_extension (LN,L) (hecke_beta_bar (k0:B ring) N q) /\
    (!W. curve_place (k0,L) (laurent_const (k0:B ring)) W
         ==> curve_place_degree (k0,L) (laurent_const k0) W = 1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "LN" THEN ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION];
      ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION];
      GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "L" THEN
      MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
      ASM_REWRITE_TAC[MULT_EQ_0]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; uv]
      SUM_RAMIFICATION_INDEX_ALONG_HECKE_BETA_BAR_OF_DEG_EQ_ONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
    X_GEN_TAC wv THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `0 < n ==> 1 <= n`) THEN
    MATCH_MP_TAC(ISPECL [`k0:B ring`; lnt; lt; k0c; beta; uv; wv]
      CURVE_RAMIFICATION_INDEX_POS) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [wv; xv] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k0:B ring`; lnt; lt; k0c; beta; uv; wv; xv]
      CURVE_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The two laws on the places over u: each restriction along alpha goes to   *)
(* F (sp u) or to u2; and if these differ, exactly one place over u goes to  *)
(* F (sp u), and its ramification index is 1.                                *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIBRE_PLACE_LAWS = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp u u2. field k0 /\
    algebraically_closed_field k0 /\ algebraic_extension(rational_field,k0) hq
    /\ ~(q divides N) /\ ~(N = 0) /\ valuation_subring k0 v /\ prime q /\
    field k /\ ring_char k = q /\ ring_homomorphism(subring_generated k0 v,k)
    red /\ (!w. curve_place (k0,modular_function_field_bar k0 hq N)
    (laurent_const k0) w ==> curve_place (k,x0_function_field k N)
    (laurent_const k) (sp w)) /\ place_spec_reduces_divisors k k0 hq N v red
    sp /\ hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
    N q /\ IMAGE red v = ring_carrier k /\ curve_place
    (k0,modular_function_field_bar k0 hq N) (laurent_const k0) u /\
    curve_place (k,x0_function_field k N) (laurent_const k) u2 /\
    frob_on_places_geom_level k q N u2 = sp u ==> (!W. curve_place
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W /\ {x |
    x IN ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0
    N q x IN W} = u ==> sp {x | x IN ring_carrier(modular_function_field_bar
    k0 hq N) /\ hecke_alpha_bar k0 N q x IN W} = frob_on_places_geom_level k q
    N (sp u) \/ sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N)
    /\ hecke_alpha_bar k0 N q x IN W} = u2) /\ (~(frob_on_places_geom_level k
    q N (sp u) = u2) ==> ?W1. curve_place (k0,modular_function_field_bar k0 hq
    (N * q)) (laurent_const k0) W1 /\ {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0 N q
    x IN W1} = u /\ sp {x | x IN ring_carrier(modular_function_field_bar k0 hq
    N) /\ hecke_alpha_bar k0 N q x IN W1} = frob_on_places_geom_level k q N
    (sp u) /\ (ramification_index (subring_generated
    (modular_function_field_bar k0 hq N) u,subring_generated
    (modular_function_field_bar k0 hq (N * q)) W1) (hecke_beta_bar k0 N q) {x
    | x IN W1 /\ (x = ring_0(modular_function_field_bar k0 hq (N * q)) \/
    ~(ring_inv (modular_function_field_bar k0 hq (N * q)) x IN W1))}) = 1 /\
    !W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
    (laurent_const k0) W /\ {x | x IN ring_carrier(modular_function_field_bar
    k0 hq N) /\ hecke_beta_bar k0 N q x IN W} = u /\ sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W} = frob_on_places_geom_level k q N (sp u) ==> W = W1)
 `,
  let uv = `u:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and w1v = `W1:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and u2v = `u2:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and pv = `P:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and xv = `x:((1->num)->B)#((1->num)->B)->bool`
  and yv = `y:((1->num)->B)#((1->num)->B)->bool`
  and sv = `s:((1->num)->A)#((1->num)->A)->bool`
  and tv = `t:((1->num)->A)#((1->num)->A)->bool`
  and b0v = `B0:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and pi0v = `pi0:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->A)#((1->num)->A)->bool)`
  and fb = `x0_function_field (k:A ring) N`
  and kc = `laurent_const (k:A ring)` in
  let ra w =
    vsubst [w,wv]
     `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
           hecke_alpha_bar k0 N q x IN
           (W:(((1->num)->B)#((1->num)->B)->bool)->bool)}` in
  let spu = mk_comb(x0nqd_spp,uv) in
  let fsu = mk_comb(`frob_on_places_geom_level (k:A ring) q N`,spu) in
  let kind =
   `?a. a IN v /\
        &0 < curve_ord (modular_function_field_bar (k0:B ring) hq N) u
               (ring_sub (modular_function_field_bar k0 hq N)
                  (modular_jbar k0 hq) (laurent_const k0 a))`
  and kind_inf =
   `!a. a IN v
        ==> curve_ord (modular_function_field_bar (k0:B ring) hq N) u
              (ring_sub (modular_function_field_bar k0 hq N)
                 (modular_jbar k0 hq) (laurent_const k0 a)) <= &0` in
  let chd =
    mk_disj
     (list_mk_conj [mk_eq(b0v,el 0 x0nqd_charts);
                    mk_eq(pi0v,x0nqd_red); kind],
      list_mk_conj [mk_eq(b0v,el 1 x0nqd_charts);
                    mk_eq(pi0v,x0nqd_red); kind_inf]) in
  let fib =
   `{W | curve_place (k0,modular_function_field_bar (k0:B ring) hq (N * q))
                     (laurent_const k0) W /\
         {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
              hecke_beta_bar k0 N q x IN W} =
         (u:(((1->num)->B)#((1->num)->B)->bool)->bool)}`
  and ew =
   `\W. ramification_index
         (subring_generated (modular_function_field_bar (k0:B ring) hq N)
            (u:(((1->num)->B)#((1->num)->B)->bool)->bool),
          subring_generated (modular_function_field_bar k0 hq (N * q)) W)
         (hecke_beta_bar k0 N q)
         {x | x IN W /\
              (x = ring_0(modular_function_field_bar k0 hq (N * q)) \/
               ~(ring_inv (modular_function_field_bar k0 hq (N * q)) x
                 IN W))}`
  and tvt =
   `
    \W b. curve_eval (k,x0_function_field (k:A ring) N) (laurent_const k)
    ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    {x | x IN ring_carrier
    (modular_function_field_bar (k0:B ring) hq N) /\ hecke_alpha_bar k0 N q x
    IN W})
    ((pi0:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->A)#((1->num)->A)->bool))
    b)`
  and avt =
   `
    \b. curve_eval (k,x0_function_field (k:A ring) N) (laurent_const k)
    (frob_on_places_geom_level (k:A ring) q N
    ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (u:(((1->num)->B)#((1->num)->B)->bool)->bool)))
    ((pi0:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->A)#((1->num)->A)->bool))
    b)`
  and bvt =
   `
    \b. curve_eval (k,x0_function_field (k:A ring) N) (laurent_const k)
    (u2:(((1->num)->A)#((1->num)->A)->bool)->bool)
    ((pi0:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->A)#((1->num)->A)->bool))
    b)` in
  let mem_tac t =
    USE_THEN "MEM" (MP_TAC o SPEC t) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th ->
        ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
        ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))] in
  (* a place of FB: an assumption, or the image of a restriction             *)
  let place_tac =
    FIRST_ASSUM ACCEPT_TAC ORELSE
    (USE_THEN "PLW" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  (* a chart value lies in a place: an assumption, or by one                 *)
  let in_tac =
    FIRST_ASSUM ACCEPT_TAC ORELSE
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC) in
  (* two places of FB with the same chart values are equal                   *)
  let peq_tac =
    USE_THEN "PEQ" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [place_tac; place_tac;
      X_GEN_TAC xv THEN DISCH_TAC THEN mem_tac xv THEN
      REPEAT CONJ_TAC THENL
       [in_tac; in_tac;
        FIRST_ASSUM(fun th ->
          MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC)]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `v:B->bool`; `q:num`; `red:B->A`]
    X0NQ_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN (list_mk_comb(`curve_place (k,x0_function_field (k:A ring) N)
                                (laurent_const k)`,[spu]))
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_comb(`curve_place (k,x0_function_field (k:A ring) N)
                                (laurent_const k)`,[fsu]))
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(wv,mk_imp
     (`curve_place (k0,modular_function_field_bar (k0:B ring) hq (N * q))
         (laurent_const k0) (W:(((1->num)->B)#((1->num)->B)->bool)->bool)`,
      list_mk_comb(`curve_place (k,x0_function_field (k:A ring) N)
                      (laurent_const k)`,[mk_comb(x0nqd_spp,ra wv)]))))
  (LABEL_TAC "PLW") THENL
   [X_GEN_TAC wv THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; wv]
      X0NQ_RESTRICT_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P s t. curve_place (k,x0_function_field (k:A ring) N)
              (laurent_const k) P /\ s IN P /\ t IN P
            ==> curve_eval (k,x0_function_field k N) (laurent_const k) P
                  (ring_add (x0_function_field k N) s t) =
                ring_add k
                  (curve_eval (k,x0_function_field k N) (laurent_const k)
                     P s)
                  (curve_eval (k,x0_function_field k N) (laurent_const k)
                     P t)`
  (LABEL_TAC "EVADD") THENL
   [MAP_EVERY X_GEN_TAC [pv; sv; tv] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; fb; kc; pv] CURVE_EVAL_RING_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC X0_FUNCTION_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [sv; tv] o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; fb; kc; pv] CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [fb; pv] CARRIER_SUBRING_GENERATED_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; uv]
    X0NQ_FIBRE_DEGREE_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  SUBGOAL_THEN (list_mk_exists([b0v; pi0v],chd))
   (X_CHOOSE_THEN b0v (X_CHOOSE_THEN pi0v (LABEL_TAC "CH"))) THENL
   [ASM_CASES_TAC kind THENL
     [MAP_EVERY EXISTS_TAC [el 0 x0nqd_charts; x0nqd_red] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [el 1 x0nqd_charts; x0nqd_red] THEN
      DISJ2_TAC THEN REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
      REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`;
                  INT_NOT_LT]];
    ALL_TAC] THEN
  MP_TAC(GENL [xv; `g:A`]
   (ISPECL (x0nqd_ctx_vars @ [uv; u2v; b0v; pi0v; xv; `g:A`])
     X0NQ_FIBRE_POLY_IDENTITY_CHART)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ID") THEN
  USE_THEN "ID" (fun th ->
    MP_TAC(GEN xv (SPECL [xv; `ring_0 (k:A ring)`] th))) THEN
  REWRITE_TAC[RING_0] THEN DISCH_THEN(LABEL_TAC "MEM") THEN
  MP_TAC(ISPECL (x0nqd_ctx_vars @ [b0v; pi0v]) X0NQ_CHART_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "CH" MP_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ADD")
   (CONJUNCTS_THEN2 (LABEL_TAC "CAR") (LABEL_TAC "PEQ"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; fib; ew; b0v; `ring_add (laurent_field (k0:B ring))`;
    tvt; avt; bvt; `q:num`] FIBRE_VALUES_LAWS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [xv; yv] THEN STRIP_TAC THEN
      USE_THEN "ADD" (MP_TAC o SPECL [xv; yv]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      mem_tac xv THEN mem_tac yv THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THEN USE_THEN "EVADD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [wv; xv; yv] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN
      USE_THEN "ADD" (MP_TAC o SPECL [xv; yv]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      mem_tac xv THEN mem_tac yv THEN
      USE_THEN "EVADD" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL [place_tac; in_tac; in_tac];
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      MAP_EVERY X_GEN_TAC [xv; `g:A`] THEN DISCH_TAC THEN
      USE_THEN "ID" (MP_TAC o SPECL [xv; `g:A`]) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "LA") (LABEL_TAC "LB")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC wv THEN STRIP_TAC THEN
    USE_THEN "LA" (MP_TAC o SPEC wv) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN DISCH_TAC THEN peq_tac;
    ALL_TAC] THEN
  DISCH_TAC THEN USE_THEN "LB" MP_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
        TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
      UNDISCH_TAC (mk_neg(mk_eq(fsu,u2v))) THEN
      REWRITE_TAC[] THEN peq_tac];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN w1v STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_ELIM_THM]) THEN
  EXISTS_TAC w1v THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [peq_tac;
    X_GEN_TAC wv THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The law d2 of a place map of level N that reduces divisors.               *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SPPLACE_D2_OF_LEVEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ ~(q divides N) /\
        ~(N = 0) /\ valuation_subring k0 v /\ prime q /\ field k /\
        ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N q
            /\
        IMAGE red v = ring_carrier k
        ==> place_spec_d2 k k0 hq N q sp`,
  let uv = `u:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and w1v = `W1:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and u2v = `u2:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and xv = `x:((1->num)->B)#((1->num)->B)->bool`
  and frob = `frob_on_places_geom_level (k:A ring) q N` in
  let spu = mk_comb(x0nqd_spp,uv) in
  let fsu = mk_comb(frob,spu) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `v:B->bool`; `q:num`; `red:B->A`]
    X0NQ_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[place_spec_d2] THEN X_GEN_TAC uv THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `
    curve_place (k,x0_function_field (k:A ring) N) (laurent_const k)
    ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (u:(((1->num)->B)#((1->num)->B)->bool)->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; spu]
    FROB_ON_PLACES_GEOM_LEVEL_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN u2v STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (x0nqd_ctx_vars @ [uv; u2v]) X0NQ_FIBRE_PLACE_LAWS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ANTS_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC (mk_neg(mk_eq(mk_comb(frob,fsu),spu))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN w1v STRIP_ASSUME_TAC) THEN
  EXISTS_TAC w1v THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC xv THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; uv]
    X0NQ_FIBRE_DEGREE_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [w1v; xv] o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; INT_MUL_LID]);;

the_interface := mg_x0model_d2_saved_interface;;
type_invention_error := mg_x0model_d2_saved_tie;;
