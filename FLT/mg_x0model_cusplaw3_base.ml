(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the places of level    *)
(* N q over a place of level N, first facts for the count of the infinity    *)
(* side over a cusp.                                                         *)
(*                                                                           *)
(* For a place specialization sp with coordinates that reduces divisors, a   *)
(* prolongation tuple and a place b of level N with reduction y = sp b:      *)
(*                                                                           *)
(* X0NQ_CUSP_SLOT_OVER_PLACE: there is a function t of level N in the        *)
(* localized modular ring (the slot of level N at b) that lies in w1, whose  *)
(* first residue is its reduction and has order 1 at y, and whose order at   *)
(* a place W of level N q with first reduction y is the ramification index   *)
(* of W over its restriction to level N if that restriction is b, and 0      *)
(* otherwise.                                                                *)
(*                                                                           *)
(* X0NQ_CUSP_INFTY_SIDE_OVER_PLACE_EXISTS: if y = Frobenius u is not affine, *)
(* some place of the infinity side restricts to b. Proof: otherwise 1/t is   *)
(* regular at every place of the infinity side over y, so its first residue  *)
(* 1/(r t) is regular at y by the regularity of the first chart on the       *)
(* infinity side (X0NQ_CUSP_REGULAR_INFTY), while r t has order 1 at y.      *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_cusplaw3_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_cusplaw2.ml";;
type_invention_error := true;;

let mg_x0model_cusplaw3_base_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The slot of level N at a place b, on the places of level N q over sp b.   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CUSP_SLOT_OVER_PLACE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 b.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
     ~(N = 0) /\ valuation_subring k0 v /\ field k /\
     algebraically_closed_field k /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     IMAGE res v = ring_carrier kr /\ IMAGE red v = ring_carrier k /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     place_spec_has_coordinates k k0 hq N v red sp /\
     place_spec_reduces_divisors k k0 hq N v red sp /\
     curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const k0) b
     ==> ?t. t IN ring_carrier(modular_function_field_bar k0 hq N) /\
             t IN modular_localized (k0,k) v red N /\ t IN w1 /\
             iota(r1 t) = modular_red_loc_hom (k0,k) v red N t /\
             modular_red_loc_hom (k0,k) v red N t IN
             ring_carrier(x0_function_field k N) /\
             ~(modular_red_loc_hom (k0,k) v red N t =
               ring_0(x0_function_field k N)) /\
             curve_ord (x0_function_field k N) (sp b)
               (modular_red_loc_hom (k0,k) v red N t) = &1 /\
             (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                              (laurent_const k0) W /\
                  place_spec_reduce_fst k0 hq N q sp W = sp b
                  ==> curve_ord (modular_function_field_bar k0 hq (N * q))
                                W t =
                      if {x | x IN ring_carrier
                                    (modular_function_field_bar k0 hq N) /\
                              hecke_alpha_bar k0 N q x IN W} = b
                      then &(ramification_index
                              (subring_generated
                                (modular_function_field_bar k0 hq N)
                                {x | x IN ring_carrier
                                       (modular_function_field_bar k0 hq N) /\
                                     hecke_alpha_bar k0 N q x IN W},
                               subring_generated
                                (modular_function_field_bar k0 hq (N * q)) W)
                              (hecke_alpha_bar k0 N q)
                              {y | y IN W /\
                                   (y = ring_0(modular_function_field_bar k0
                                                 hq (N * q)) \/
                                    ~(ring_inv (modular_function_field_bar k0
                                                 hq (N * q)) y IN W))})
                      else &0)`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let tv = `t:((1->num)->B)#((1->num)->B)->bool` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let rw =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_alpha_bar k0 N q x IN
         (W:(((1->num)->B)#((1->num)->B)->bool)->bool)}` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[place_spec_reduce_fst] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [place_specialization]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `b:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   X0NQ_COORDINATE_SLOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN tv STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_LEVEL_FST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC tv o el 5 o CONJUNCTS o
    MATCH_MP CHART_FIBRE_REGPRO_RING o CONJUNCT1) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(modular_red_loc_hom (k0:B ring,k:A ring) v red N t =
      ring_0(x0_function_field k N))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC tv THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC wv THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; wv; tv]
    X0NQ_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC rw o check (fun th ->
    is_forall(concl th) && has "COND" th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Some place of the infinity side lies over b, when sp b is not affine.     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CUSP_INFTY_SIDE_OVER_PLACE_EXISTS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 u b.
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
        curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
                    b /\
        sp b = frob_on_places_geom_level k q N u
        ==> ?W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W /\
                {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                     hecke_alpha_bar k0 N q x IN W} = b /\
                prolong_tuple_is_infty_side k k0 hq N q v red W`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let tv = `t:((1->num)->B)#((1->num)->B)->bool` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ll = `modular_function_field_bar (k0:B ring) hq (N * q)` in
  let fb = `x0_function_field (k:A ring) N` in
  let fu = `frob_on_places_geom_level (k:A ring) q N u` in
  let rt = `modular_red_loc_hom (k0:B ring,k:A ring) v red N t` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> p) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "NONE" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  W(fun (asl,w) -> ABBREV_TAC(mk_eq(mk_var("gl",bool_ty),w))) THEN
  POP_ASSUM(K ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebraic_extension(rational_field,k0) (hq:real->B)` THEN
    REWRITE_TAC[algebraic_extension; field_extension; ring_monomorphism] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k:A ring,x0_function_field k N) (laurent_const k)
                (frob_on_places_geom_level k q N u)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `b:(((1->num)->B)#((1->num)->B)->bool)->bool`
     (CONJUNCT1(GEN_REWRITE_RULE I [place_specialization]
       (ASSUME `place_specialization (k:A ring) (k0:B ring) hq N q v m red
                  sp sppic`)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_CUSP_SLOT_OVER_PLACE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN tv STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; ll; `laurent_const (k0:B ring)`; `v:B->bool`; fb;
    `laurent_const (k:A ring) o (red:B->A)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `(iota:(((1->num)->C)#((1->num)->C)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)) o
     (r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))`; tv]
   CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_SIMP_TAC[o_THM; X0NQ_RESIDUE_FIELDS] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_CUSP_REGULAR_INFTY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC (mk_comb(mk_comb(`ring_inv:
    (((1->num)->B)#((1->num)->B)->bool)ring->
    (((1->num)->B)#((1->num)->B)->bool)->
    (((1->num)->B)#((1->num)->B)->bool)`,ll),tv))) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC wv THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC wv o check (fun th ->
      is_forall(concl th) && has "COND" th)) THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "NONE" (MP_TAC o SPEC wv) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; ll; `laurent_const (k0:B ring)`; wv; tv]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; fb; `laurent_const (k:A ring)`; fu;
                 mk_comb(mk_comb(`ring_inv:
    (((1->num)->A)#((1->num)->A)->bool)ring->
    (((1->num)->A)#((1->num)->A)->bool)->
    (((1->num)->A)#((1->num)->A)->bool)`,fb),rt)]
    CURVE_PLACE_ORD_NONNEG) THEN
  MP_TAC(ISPECL [`k:A ring`; fb; `laurent_const (k:A ring)`; fu; rt]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC(LAND_CONV INT_REDUCE_CONV) THEN REWRITE_TAC[]);;

the_interface := mg_x0model_cusplaw3_base_saved_interface;;
type_invention_error := mg_x0model_cusplaw3_base_saved_tie;;
