(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the ramification       *)
(* indices of the infinity side over a cuspidal place of level N add up to   *)
(* 1, and the cusp law at infinity of a prolongation tuple over a place      *)
(* specialization that reduces divisors.                                     *)
(*                                                                           *)
(*  - X0NQ_INFTY_SIDE_RAMIFICATION_OF_FIBREMODEL: for a cuspidal place b of  *)
(*    level N the ramification indices over b of the places of level N q on  *)
(*    the infinity side that restrict to b add up to 1. The reduction y of b *)
(*    is not affine and is the Frobenius image of a place u. If Frobenius    *)
(*    (Frobenius u) = u this is X0NQ_CUSP_INFTY_INDEX_FIXED; if not, the     *)
(*    second prolongation is regular on the places of strict second type     *)
(*    with second reduction u (X0NQ_STRICT_SND_REGULAR), their first         *)
(*    reduction is y, and X0NQ_CUSP_INFTY_INDEX_OF_REGULAR_SND applies.      *)
(*  - X0NQ_CUSP_DEGREE_INFTY_OF_INDEX: the degree law on the infinity side   *)
(*    over a place that is not affine, with that statement on the indices as *)
(*    an antecedent: CHART_FIBRE_DEGREE_INDUCT with the regularity on the    *)
(*    infinity side and exact slots.                                         *)
(*  - X0NQ_CUSP_LAW_INFTY: the cusp law at infinity.                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_cusplaw3_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_cusplaw3_zero.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_x0model_frame.ml";;
type_invention_error := true;;

let mg_x0model_cusplaw3_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The indices of the infinity side over a cuspidal place of level N.        *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INFTY_SIDE_RAMIFICATION_OF_FIBREMODEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 b.
   (field k0 /\ algebraically_closed_field k0 /\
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
   IMAGE red v = ring_carrier k /\ place_spec_reduces_divisors k k0 hq N v red
       sp) /\
   curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const k0) b
       /\
   (!a. a IN v
        ==> curve_ord (modular_function_field_bar k0 hq N) b
              (ring_sub (modular_function_field_bar k0 hq N) (modular_jbar
                  k0 hq) (laurent_const k0 a))
            <= &0)
   ==> isum {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) W /\ {x | x IN
       ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar
       k0 N q x IN W} = b /\ prolong_tuple_is_infty_side k k0 hq N q v red
       W}
            (\W. (&(ramification_index (subring_generated
                (modular_function_field_bar k0 hq N) ({x | x IN
                ring_carrier(modular_function_field_bar k0 hq N) /\
                hecke_alpha_bar k0 N q x IN W}),subring_generated
                (modular_function_field_bar k0 hq (N * q)) W)
                (hecke_alpha_bar k0 N q) {y | y IN W /\ (y =
                ring_0(modular_function_field_bar k0 hq (N * q)) \/
                ~(ring_inv (modular_function_field_bar k0 hq (N * q)) y IN
                W))}):int)) = &1`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let is_lt th =
    try fst(dest_const(fst(strip_comb(concl th)))) = "int_lt"
    with Failure _ -> false in
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)` in
  let bv = `b:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let uv = `u:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  let sdv = `sd:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool` in
  let ffk = `x0_function_field (k:A ring) N` in
  let fuu =
   `frob_on_places_geom_level (k:A ring) q N
      (frob_on_places_geom_level k q N u) = u` in
  let d20 =
   `{W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         place_spec_strict_snd (k:A ring) k0 hq N q
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
              ((((1->num)->A)#((1->num)->A)->bool)->bool)) W /\
         place_spec_reduce_snd k0 hq N q sp W =
         (u:(((1->num)->A)#((1->num)->A)->bool)->bool)}` in
  let MAIN_TAC spp =
    let AT l th = INST ((spp,spv)::l) (SPEC_ALL th) in
    let spb = mk_comb(spp,bv) in
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
    MP_TAC(AT [] X0NQ_STRICT_HAS_COORDINATES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      let cl = CONJUNCTS(GEN_REWRITE_RULE I [PLACE_SPECIALIZATION_ALT] th) in
      MP_TAC(SPEC bv (el 3 cl)) THEN MP_TAC(SPEC bv (el 0 cl))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     (mk_neg(mk_comb(`is_affine_geom_place (k:A ring) N`,spb)))
    ASSUME_TAC THENL
     [REWRITE_TAC[IS_AFFINE_GEOM_PLACE] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; spb;
                     `modular_jq (k:A ring)`] CURVE_PLACE_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check is_lt) THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; spb]
      FROB_ON_PLACES_GEOM_LEVEL_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN uv (CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
      SUBST_ALL_TAC(SYM th) THEN ASSUME_TAC(SYM th)))) THEN
    ASM_CASES_TAC fuu THENL
     [MP_TAC(AT [] X0NQ_CUSP_INFTY_INDEX_FIXED) THEN ASM_REWRITE_TAC[];
      MP_TAC(INST [vsubst [spp,spv] d20,sdv]
        (AT [] X0NQ_CUSP_INFTY_INDEX_OF_REGULAR_SND)) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC wv THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [place_spec_strict_snd] o
          check (has "place_spec_strict_snd")) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        MP_TAC(AT [] X0NQ_STRICT_SND_REGULAR) THEN ASM_REWRITE_TAC[]]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAIN_TAC spv);;

(* ------------------------------------------------------------------------- *)
(* The degree law on the infinity side over a place that is not affine.      *)
(* ------------------------------------------------------------------------- *)

(* For every f in w1 with nonzero first residue the orders of f at the       *)
(* places of the infinity side whose first reduction is y = Frobenius u, y   *)
(* not affine, add up to the order at y of the first residue of f, if for    *)
(* every cuspidal place b of level N the ramification indices of the places  *)
(* of the infinity side over b add up to 1. CHART_FIBRE_DEGREE_INDUCT with   *)
(* the regularity on the infinity side (X0NQ_CUSP_REGULAR_INFTY) and exact   *)
(* slots: over the restriction U0 of a place P0 of the infinity side P0 is   *)
(* the only place of the infinity side and its index is 1; the slot function *)
(* of P0 has order 1 at P0 and 0 at the others.                              *)
let X0NQ_CUSP_DEGREE_INFTY_OF_INDEX = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 u.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        IMAGE res v = ring_carrier kr /\
        (!a. a IN v ==> (res a = ring_0 kr <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        algebraically_closed_field k /\ ~(q divides N) /\
        IMAGE red v = ring_carrier k /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        place_spec_has_coordinates k k0 hq N v red sp /\
        curve_place (k,x0_function_field k N) (laurent_const k) u /\
        ~is_affine_geom_place k N (frob_on_places_geom_level k q N u) /\
        (!b. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) b /\
             (!a. a IN v
                  ==> curve_ord (modular_function_field_bar k0 hq N) b
                        (ring_sub (modular_function_field_bar k0 hq N)
                           (modular_jbar k0 hq) (laurent_const k0 a)) <=
                      &0)
             ==> isum {W | curve_place
                            (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W /\
                           {x | x IN ring_carrier
                                      (modular_function_field_bar k0 hq N) /\
                                hecke_alpha_bar k0 N q x IN W} = b /\
                           prolong_tuple_is_infty_side k k0 hq N q v red W}
                      (\W. &(ramification_index
                              (subring_generated
                                (modular_function_field_bar k0 hq N)
                                {x | x IN ring_carrier
                                       (modular_function_field_bar k0 hq
                                          N) /\
                                     hecke_alpha_bar k0 N q x IN W},
                               subring_generated
                                (modular_function_field_bar k0 hq (N * q))
                                W)
                              (hecke_alpha_bar k0 N q)
                              {y | y IN W /\
                                   (y = ring_0(modular_function_field_bar
                                                 k0 hq (N * q)) \/
                                    ~(ring_inv (modular_function_field_bar
                                                 k0 hq (N * q)) y IN W))})) =
                 &1)
        ==> !f. f IN w1 /\ ~(iota(r1 f) = ring_0(x0_function_field k N))
                ==> isum
                     {W | W IN
                          {W | curve_place
                                (k0,modular_function_field_bar k0 hq (N * q))
                                (laurent_const k0) W /\
                               place_spec_reduce_fst k0 hq N q sp W =
                               frob_on_places_geom_level k q N u /\
                               prolong_tuple_is_infty_side k k0 hq N q v red
                                 W} /\
                          ~(curve_ord
                             (modular_function_field_bar k0 hq (N * q)) W f =
                            &0)}
                     (\W. curve_ord
                           (modular_function_field_bar k0 hq (N * q)) W f) =
                    curve_ord (x0_function_field k N)
                      (frob_on_places_geom_level k q N u) (iota(r1 f))`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let head s th =
    try fst(dest_const(fst(strip_comb(concl th)))) = s
    with Failure _ -> false in
  let p0 = `P0:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let pv = `P:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ffl = `modular_function_field_bar (k0:B ring) hq (N * q)` in
  let ffn = `modular_function_field_bar (k0:B ring) hq N` in
  let ffk = `x0_function_field (k:A ring) N` in
  let ior =
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)) o
    (r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))` in
  let rp0 =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_alpha_bar k0 N q x IN
         (P0:(((1->num)->B)#((1->num)->B)->bool)->bool)}` in
  let zt =
   `ring_sub (modular_function_field_bar (k0:B ring) hq N)
      (modular_jbar k0 hq) (laurent_const k0 (a:B))` in
  let lem = prove
   (`!(t:K->bool) f.
        isum t f = &1
        ==> (!x. x IN t ==> &1 <= f x) ==> ?a. t = {a} /\ f a = &1`,
    MESON_TAC[ISUM_GE1_EQ_1_SING]) in
  let CUSP_TAC =
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_comb(mk_comb(
      `(IN):(((1->num)->B)#((1->num)->B)->bool)->
            ((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`,zt),
      mk_comb(`ring_carrier:(((1->num)->B)#((1->num)->B)->bool)ring->
                (((1->num)->B)#((1->num)->B)->bool)->bool`,ffn)))
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; p0; zt]
      X0NQ_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun p2 -> FIRST_ASSUM(fun p3 ->
      MATCH_MP_TAC(MATCH_MP (MATCH_MP INT_MUL_POS_LE_0 p2) p3))) THEN
    SUBGOAL_THEN
     `ring_sub (modular_function_field_bar (k0:B ring) hq N)
        (modular_jbar k0 hq) (laurent_const k0 (a:B)) =
      ring_sub (modular_function_field_bar k0 hq (N * q))
        (modular_jbar k0 hq) (laurent_const k0 a)`
    SUBST1_TAC THENL
     [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                  RING_SUB_SUBFIELD_GENERATED];
      ASM_SIMP_TAC[]] in
  let SLOTS_TAC =
    X_GEN_TAC p0 THEN DISCH_TAC THEN
    USE_THEN "D" (MP_TAC o SPEC p0) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(INST [p0,`W0:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      (SPEC_ALL X0NQ_CUSP_INFTY_SLOT)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:((1->num)->B)#((1->num)->B)->bool`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; p0;
                   mk_comb(`ring_0:(((1->num)->B)#((1->num)->B)->bool)ring->
                              ((1->num)->B)#((1->num)->B)->bool`,ffn)]
      X0NQ_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      REWRITE_RULE[PROLONG_TUPLE_IS_INFTY_SIDE; PROLONG_TUPLE_IS_CUSPIDAL] o
      check (head "prolong_tuple_is_infty_side")) THEN
    SUBGOAL_THEN
     (mk_forall(`a:B`,mk_imp(`(a:B) IN v`,
        mk_comb(mk_comb(`(<=):int->int->bool`,
          mk_comb(mk_comb(mk_comb(
           `curve_ord:(((1->num)->B)#((1->num)->B)->bool)ring->
              ((((1->num)->B)#((1->num)->B)->bool)->bool)->
              (((1->num)->B)#((1->num)->B)->bool)->int`,ffn),rp0),zt)),
          `&0:int`))))
    ASSUME_TAC THENL [CUSP_TAC; ALL_TAC] THEN
    USE_THEN "IDX" (MP_TAC o SPEC rp0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP lem) THEN BETA_TAC THEN
    ANTS_TAC THENL
     [X_GEN_TAC `W1:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                     `W1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                     mk_comb(`ring_0:(((1->num)->B)#((1->num)->B)->bool)ring->
                               ((1->num)->B)#((1->num)->B)->bool`,ffn)]
        X0NQ_ORD_RESTRICT) THEN
      ASM_REWRITE_TAC[RING_0; INT_OF_NUM_LE;
                      ARITH_RULE `1 <= e <=> 0 < e`] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `a1:(((1->num)->B)#((1->num)->B)->bool)->bool`
     (CONJUNCTS_THEN2
       (LABEL_TAC "ONE" o REWRITE_RULE[IN_ELIM_THM; IN_SING] o
        GEN_REWRITE_RULE I [EXTENSION]) ASSUME_TAC)) THEN
    USE_THEN "ONE" (MP_TAC o fst o EQ_IMP_RULE o SPEC p0) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE REFL_TAC);
      DISCH_THEN(SUBST_ALL_TAC o SYM)] THEN
    EXISTS_TAC `e:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC pv THEN DISCH_TAC THEN
    USE_THEN "D" (MP_TAC o SPEC pv) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "ONE" (MP_TAC o fst o EQ_IMP_RULE o SPEC pv) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[]]] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "IDX" (last ths) THEN
    MAP_EVERY ASSUME_TAC (butlast ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_CUSP_REGULAR_INFTY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "RI") THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `modular_jbar (k0:B ring) hq IN
    ring_carrier(modular_function_field_bar k0 hq N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[modular_function_field_bar; MODULAR_JBAR_IN_BASE_CHANGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B. a IN v
          ==> laurent_const k0 a IN
              ring_carrier(modular_function_field_bar k0 hq N)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k0:B ring`; ffn; `laurent_const (k0:B ring)`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    UNDISCH_TAC `(v:B->bool) subring_of k0` THEN
    UNDISCH_TAC `(a:B) IN v` THEN
    REWRITE_TAC[subring_of] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                 `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_SELF o check (fun th ->
    has "frob_on_places_geom_level" th && has "curve_place" th)) THEN
  ABBREV_TAC `y = frob_on_places_geom_level (k:A ring) q N u` THEN
  ABBREV_TAC
   `d = {W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W /\
             place_spec_reduce_fst k0 hq N q
              (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                  ((((1->num)->A)#((1->num)->A)->bool)->bool)) W = y /\
             prolong_tuple_is_infty_side (k:A ring) k0 hq N q v red W}` THEN
  SUBGOAL_THEN
   `!P. P IN d
        ==> curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) P /\
            place_spec_reduce_fst k0 hq N q
             (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                 ((((1->num)->A)#((1->num)->A)->bool)->bool)) P = y /\
            prolong_tuple_is_infty_side (k:A ring) k0 hq N q v red P`
  (LABEL_TAC "D") THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; ffl; `laurent_const (k0:B ring)`; `v:B->bool`; ffk;
    `laurent_const (k:A ring) o (red:B->A)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`; ior;
    `subring_generated (x0_function_field (k:A ring) N)
       (y:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `d:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`]
   CHART_FIBRE_DEGREE_INDUCT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "D" (fun th ->
        ASM_SIMP_TAC[th]);
      X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
      USE_THEN "RI" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXPAND_TAC "d" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      SLOTS_TAC];
    REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "DEG")] THEN
  X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(f:((1->num)->B)#((1->num)->B)->bool) IN w1` THEN
      FIRST_X_ASSUM(MP_TAC o check (head "SUBSET")) THEN SET_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "DEG" MATCH_MP_TAC THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN
  ASM_REWRITE_TAC[INT_EXISTS_NUM_GE] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) P /\
         ~(curve_ord (modular_function_field_bar k0 hq (N * q)) P f = &0)}`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_FINITE THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `f:((1->num)->B)#((1->num)->B)->bool` o
      GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "D" (fun th -> ASM_SIMP_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The cusp law at infinity.                                                 *)
(* ------------------------------------------------------------------------- *)

(* For a prolongation tuple over a place specialization that reduces         *)
(* divisors: the divisor of a common unit f, filtered to the places of the   *)
(* infinity side and pushed forward by the first reduction, has at the       *)
(* first reduction y of a place of the infinity side the order of the first  *)
(* residue of f. Such a y is not affine and is the Frobenius image of a      *)
(* place u; the filtered image at y is the sum of the orders of f over the   *)
(* infinity side over y (CURVE_FILTER_IMAGE_APPLY), and the degree law       *)
(* above applies. That the place map carries divisors to divisors is a       *)
(* hypothesis; then it has coordinates (X0NQ_STRICT_HAS_COORDINATES).        *)
let X0NQ_CUSP_LAW_INFTY = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 .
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
   IMAGE red v = ring_carrier k /\ place_spec_reduces_divisors k k0 hq N v red
       sp
   ==> prolong_tuple_cusp_law_infty k k0 hq q N v red sp kr
       (redbar,iota,(w1,r1),(w2,r2))`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let head s th =
    try fst(dest_const(fst(strip_comb(concl th)))) = s
    with Failure _ -> false in
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)` in
  let bv = `b:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let p0 = `P0:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let fv = `f:((1->num)->B)#((1->num)->B)->bool` in
  let dv = `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` in
  let isum_eq2 = prove
   (`!(s:K->bool) t f g.
        s = t /\ (!x. x IN t ==> f x = g x) ==> isum s f = isum t g`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ISUM_EQ THEN ASM_REWRITE_TAC[]) in
  let SET_TAC2 =
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; frag_support] THEN X_GEN_TAC wv THEN
    ASM_CASES_TAC
     `dest_frag (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) W = &0`
    THENL
     [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME
       `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W`))) THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> ASSUME_TAC(GSYM(MATCH_MP th (ASSUME
       `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W`)))) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT] in
  let MAIN_TAC spp =
    let AT l th = INST ((spp,spv)::l) (SPEC_ALL th) in
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
    MP_TAC(AT [] X0NQ_STRICT_HAS_COORDINATES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_ASSUM(fun th ->
      let cl = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
      ASSUME_TAC(el 5 (CONJUNCTS
        (MATCH_MP CHART_FIBRE_REGPRO_RING (el 4 cl))))) THEN
    REWRITE_TAC[PROLONG_TUPLE_CUSP_LAW_INFTY] THEN
    MAP_EVERY X_GEN_TAC [fv; dv; p0] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      REWRITE_RULE[PROLONG_TUPLE_IS_INFTY_SIDE] o
      check (head "prolong_tuple_is_infty_side")) THEN
    MP_TAC(AT [p0,wv] X0NQ_REDUCE_FST_NOT_AFFINE_OF_CUSPIDAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(AT [p0,wv] X0NQ_REDUCE_PLACES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
      FROB_ON_PLACES_GEOM_LEVEL_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th o
      check (has "place_spec_reduce_fst"))) THEN
    DISCH_THEN(X_CHOOSE_THEN
     `u:(((1->num)->A)#((1->num)->A)->bool)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    MP_TAC(AT [] X0NQ_CUSP_DEGREE_INFTY_OF_INDEX) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [X_GEN_TAC bv THEN STRIP_TAC THEN
      MP_TAC(AT [] X0NQ_INFTY_SIDE_RAMIFICATION_OF_FIBREMODEL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC fv) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `!x. ~(dest_frag
             (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) x = &0)
          ==> curve_place
               (k0:B ring,modular_function_field_bar k0 hq (N * q))
               (laurent_const k0) x`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (has "free_abelian_group")) THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support];
      ALL_TAC] THEN
    REWRITE_TAC[CURVE_FILTER_IMAGE_APPLY] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM ISUM_RESTRICT_SET] THEN
    MATCH_MP_TAC isum_eq2 THEN CONJ_TAC THENL
     [SET_TAC2;
      REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAIN_TAC spv);;

the_interface := mg_x0model_cusplaw3_saved_interface;;
type_invention_error := mg_x0model_cusplaw3_saved_tie;;
