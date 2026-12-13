(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the second chart on    *)
(* the strict fibre over a place of the residue curve that is not fixed by   *)
(* the square of Frobenius, and the first divisor law of a prolongation      *)
(* tuple over a place specialization that reduces divisors.                  *)
(*                                                                           *)
(* The setting is that of FLT/mg_x0model_strict_base.ml. For a place u       *)
(* of the residue curve with F (F u) <> u the places W of level N q whose    *)
(* first reduction is F u fall into two classes: the second reduction is u   *)
(* (the strict second fibre over u) or it is F (F u) (the strict first fibre *)
(* over F u).                                                                *)
(*  - X0NQ_STRICT_REGULAR_WHOLE: a function of w2 that is regular at every   *)
(*    place with first reduction F u has a second residue regular at u (the  *)
(*    sum law and the unit pair of the base file);                           *)
(*  - X0NQ_STRICT_SEPARATOR: at a place W0 with first reduction F u and      *)
(*    second reduction F (F u) there is a function of w2, regular at every   *)
(*    place with first reduction F u, that vanishes at W0 and whose second   *)
(*    residue is a unit at u (x'(T^q) - c, x' a chart element that           *)
(*    separates u from F (F u), c its value at the second restriction of     *)
(*    W0);                                                                   *)
(*  - X0NQ_STRICT_SND_REGULAR: regularity on the strict second fibre over u  *)
(*    is enough (CHART_FIBRE_REGULAR_SIDE);                                  *)
(*  - X0NQ_STRICT_SND_SLOT: for a place W0 of the strict second fibre over u *)
(*    a function of w2 with second residue of order 1 at u, order 1 at W0    *)
(*    and order 0 at the other places of the fibre (the slot of level N at   *)
(*    the second restriction of W0 with T^q for T; the place map is          *)
(*    unramified and one to one there by its second law);                    *)
(*  - X0NQ_STRICT_SND_DEGREE: for every f in w2 with nonzero second residue  *)
(*    the orders of f on the strict second fibre over u add up to the order  *)
(*    at u of the second residue (CHART_FIBRE_DEGREE_INDUCT);                *)
(*  - X0NQ_DIVISOR_LAW_FST_OF_FIBREMODEL: the first divisor law, the sum law *)
(*    minus the degree law on the strict second fibre.                       *)
(* No chart of the model is built.                                           *)
(* ========================================================================= *)

let mg_x0model_strict_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_strict_base.ml";;
type_invention_error := false;;
type_invention_error := true;;

let mg_x0model_strict_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Regularity on all places with first reduction F u.                        *)
(* ------------------------------------------------------------------------- *)

(* If f in w2 is regular at every place of level N q whose first reduction   *)
(* is F u, u not fixed by F o F, then the second residue of f is regular at  *)
(* u: CHART_FIBRE_REGULAR_OF_SUM with the second prolongation in the first   *)
(* place, the sum law over these places and the unit pair.                   *)
let X0NQ_STRICT_REGULAR_WHOLE = prove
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
        curve_place (k,x0_function_field k N) (laurent_const k) u /\
        ~(frob_on_places_geom_level k q N
            (frob_on_places_geom_level k q N u) = u)
        ==> !f. f IN w2 /\
                (!W. curve_place
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W /\
                     place_spec_reduce_fst k0 hq N q sp W =
                     frob_on_places_geom_level k q N u
                     ==> f IN W)
                ==> iota(r2 f) IN u`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)` in
  let uv = `u:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  let ev = `e:((1->num)->B)#((1->num)->B)->bool`
  and ev' = `e':((1->num)->B)#((1->num)->B)->bool`
  and fv = `f:((1->num)->B)#((1->num)->B)->bool` in
  let ffl = `modular_function_field_bar (k0:B ring) hq (N * q)`
  and ffk = `x0_function_field (k:A ring) N` in
  let w1v = `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and w2v = `w2:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ior1 =
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)) o
    (r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`
  and ior2 =
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)) o
    (r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))` in
  let regargs =
   [`k0:B ring`; ffl; `laurent_const (k0:B ring)`; `v:B->bool`; ffk;
    `laurent_const (k:A ring) o (red:B->A)`] in
  let fu = `frob_on_places_geom_level (k:A ring) q N u` in
  let sdv = `sd:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool` in
  let sd0 =
   `{W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         place_spec_reduce_fst k0 hq N q
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
              ((((1->num)->A)#((1->num)->A)->bool)->bool)) W =
         frob_on_places_geom_level (k:A ring) q N u}` in
  let MAIN_TAC spp =
    let AT l th = INST ((spp,spv)::l) (SPEC_ALL th) in
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    MP_TAC(AT [] X0NQ_STRICT_UNIT_PAIR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN ev (X_CHOOSE_THEN ev' STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(AT [] X0NQ_SUM_LAW_ISUM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "SUM") THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `m:B->bool`]
      X0NQ_VALUATION_DIVIDES_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`] X0NQ_RESIDUE_FIELDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; uv]
      CURVE_PLACE_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC(mk_eq(sdv,vsubst [spp,spv] sd0)) THEN
    SUBGOAL_THEN
     `(!P. P IN sd
           ==> curve_place
                (k0:B ring,modular_function_field_bar k0 hq (N * q))
                (laurent_const k0) P) /\
      (!P. P IN sd ==> (e:((1->num)->B)#((1->num)->B)->bool) IN P) /\
      (!P. P IN sd ==> (e':((1->num)->B)#((1->num)->B)->bool) IN P)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "sd" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f. f IN w2 /\ f IN w1 /\
          ~(iota(r2 f) = ring_0(x0_function_field (k:A ring) N)) /\
          ~(iota(r1 f) = ring_0(x0_function_field k N))
          ==> isum {W | W IN sd /\
                        ~(curve_ord
                           (modular_function_field_bar (k0:B ring) hq (N * q))
                           W f = &0)}
                   (\W. curve_ord
                         (modular_function_field_bar k0 hq (N * q)) W f) =
              curve_ord (x0_function_field k N) u
                ((iota:(((1->num)->C)#((1->num)->C)->bool)->
                       (((1->num)->A)#((1->num)->A)->bool)) (r2 f)) +
              curve_ord (x0_function_field k N)
                (frob_on_places_geom_level k q N u) (iota(r1 f))`
    ASSUME_TAC THENL
     [X_GEN_TAC fv THEN STRIP_TAC THEN
      REMOVE_THEN "SUM" (MP_TAC o SPEC fv) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_ACCEPT_TAC INT_ADD_SYM;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f. f IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))
          /\ ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
          ==> ?n. ring_mul (modular_function_field_bar k0 hq (N * q))
                    (ring_pow (modular_function_field_bar k0 hq (N * q))
                       e n) f IN w1`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL (regargs @ [w1v; ior1])
        REGULAR_PROLONGATION_POW_ABSORB) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING o check (fun th ->
        can (find_term ((=) w2v)) (concl th))) THEN
      REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     (regargs @
      [w2v; ior2; w1v; ior1;
       `subring_generated (x0_function_field (k:A ring) N)
          (u:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
       uv; fu; sdv; ev; ev'])
     CHART_FIBRE_REGULAR_OF_SUM) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    EXPAND_TAC "sd" THEN REWRITE_TAC[IN_ELIM_THM] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAIN_TAC spv);;

(* ------------------------------------------------------------------------- *)
(* Regularity on the strict second fibre.                                    *)
(* ------------------------------------------------------------------------- *)

(* A function of level N that separates u from F (F u): x' in the localized  *)
(* modular ring whose reduction g' is regular at u, with different values at *)
(* F (F u) and at u, such that at every place U of level N whose image is of *)
(* the kind of u, x' is regular with value in v, and the value of g' at the  *)
(* image of U is the reduction of the value of x' at U (an element of the    *)
(* chart of the kind of u).                                                  *)
let X0NQ_STRICT_SEP_FUNCTION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    u.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        field k /\ ring_char k = q /\ algebraically_closed_field k /\
        ~(q divides N) /\
        place_specialization k k0 hq N q v m red sp sppic /\
        valuation_lies_over k0 (v,m) q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        curve_place (k,x0_function_field k N) (laurent_const k) u /\
        ~(frob_on_places_geom_level k q N
            (frob_on_places_geom_level k q N u) = u)
        ==> ?x'. x' IN ring_carrier(modular_function_field_bar k0 hq N) /\
                 x' IN modular_localized (k0,k) v red N /\
                 ~(curve_eval (k,x0_function_field k N) (laurent_const k)
                     (frob_on_places_geom_level k q N
                       (frob_on_places_geom_level k q N u))
                     (modular_red_loc_hom (k0,k) v red N x') =
                   curve_eval (k,x0_function_field k N) (laurent_const k) u
                     (modular_red_loc_hom (k0,k) v red N x')) /\
                 modular_red_loc_hom (k0,k) v red N x' IN u /\
                 (!U. curve_place (k0,modular_function_field_bar k0 hq N)
                                  (laurent_const k0) U /\
                      (modular_jq k IN sp U <=> modular_jq k IN u)
                      ==> x' IN U /\
                          curve_eval (k0,modular_function_field_bar k0 hq N)
                                     (laurent_const k0) U x' IN v /\
                          modular_red_loc_hom (k0,k) v red N x' IN sp U /\
                          curve_eval (k,x0_function_field k N)
                            (laurent_const k) (sp U)
                            (modular_red_loc_hom (k0,k) v red N x') =
                          red(curve_eval
                               (k0,modular_function_field_bar k0 hq N)
                               (laurent_const k0) U x'))`,
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)` in
  let uv = `u:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and y0v = `y0:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  let xv' = `x':((1->num)->B)#((1->num)->B)->bool` in
  let bsv = `bs:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and pbv =
   `pb:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)` in
  let uuv = `U:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let fu = `frob_on_places_geom_level (k:A ring) q N u` in
  let ffu = mk_comb(`frob_on_places_geom_level (k:A ring) q N`,fu) in
  let MAIN_TAC spp =
    let AT l th = INST ((spp,spv)::l) (SPEC_ALL th) in
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    MP_TAC(AT [uv,y0v] X0NQ_STRICT_CHART) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN bsv (X_CHOOSE_THEN pbv (fun th ->
      let l = CONJUNCTS th in
      LABEL_TAC "A" (el 0 l) THEN LABEL_TAC "B" (el 1 l) THEN
      LABEL_TAC "C" (el 2 l) THEN LABEL_TAC "D" (el 3 l)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; uv]
      CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; fu]
      CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; uv]
      X0_FROB_PLACE_JQ_MEM) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; fu]
      X0_FROB_PLACE_JQ_MEM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "D" (MP_TAC o SPECL [ffu; uv]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN xv' STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "A" (MP_TAC o SPEC xv') THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REMOVE_THEN "C" (MP_TAC o SPECL [uv; xv']) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN EXISTS_TAC xv' THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC uuv THEN STRIP_TAC THEN
    REMOVE_THEN "B" (MP_TAC o SPECL [uuv; xv']) THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAIN_TAC spv);;

(* THE SEPARATOR. Let W0 be a place of level N q with first reduction F u    *)
(* whose second reduction is not u (it is F (F u)). There is a function s of *)
(* w2, regular at every place with first reduction F u, that vanishes at W0  *)
(* and whose second residue is a unit at u: s = x'(T^q) - c with x' of the   *)
(* lemma above and c the value of x' at the second restriction of W0; the    *)
(* second residue is g' - red c, and red c is the value of g' at F (F u),    *)
(* which is not its value at u.                                              *)
let X0NQ_STRICT_SEPARATOR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 u W0.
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
        curve_place (k,x0_function_field k N) (laurent_const k) u /\
        ~(frob_on_places_geom_level k q N
            (frob_on_places_geom_level k q N u) = u) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W0 /\
        place_spec_reduce_fst k0 hq N q sp W0 =
        frob_on_places_geom_level k q N u /\
        ~(place_spec_reduce_snd k0 hq N q sp W0 = u)
        ==> ?s. s IN w2 /\
                ~(iota(r2 s) = ring_0(x0_function_field k N)) /\
                curve_ord (x0_function_field k N) u (iota(r2 s)) = &0 /\
                (!W. curve_place
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W /\
                     place_spec_reduce_fst k0 hq N q sp W =
                     frob_on_places_geom_level k q N u
                     ==> &0 <= curve_ord
                                (modular_function_field_bar k0 hq (N * q))
                                W s) /\
                &1 <= curve_ord (modular_function_field_bar k0 hq (N * q))
                                W0 s`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)` in
  let uv = `u:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  let xv' = `x':((1->num)->B)#((1->num)->B)->bool`
  and tv = `t:((1->num)->B)#((1->num)->B)->bool` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and w0v = `W0:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let cvv = `cv:B` in
  let ffl = `modular_function_field_bar (k0:B ring) hq (N * q)`
  and ffn = `modular_function_field_bar (k0:B ring) hq N`
  and ffk = `x0_function_field (k:A ring) N` in
  let w2v = `w2:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ior2 =
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)) o
    (r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))` in
  let regargs =
   [`k0:B ring`; ffl; `laurent_const (k0:B ring)`; `v:B->bool`; ffk;
    `laurent_const (k:A ring) o (red:B->A)`] in
  let fu = `frob_on_places_geom_level (k:A ring) q N u` in
  let ffu = mk_comb(`frob_on_places_geom_level (k:A ring) q N`,fu) in
  let r2w00 =
   `place_spec_reduce_snd (k0:B ring) hq N q
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (W0:(((1->num)->B)#((1->num)->B)->bool)->bool)` in
  let ub0 =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_beta_bar k0 N q x IN
         (W0:(((1->num)->B)#((1->num)->B)->bool)->bool)}`
  and ub =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_beta_bar k0 N q x IN
         (W:(((1->num)->B)#((1->num)->B)->bool)->bool)}` in
  let cvdef =
   `curve_eval (k0:B ring,modular_function_field_bar k0 hq N)
      (laurent_const k0)
      {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
           hecke_beta_bar k0 N q x IN
           (W0:(((1->num)->B)#((1->num)->B)->bool)->bool)}
      (x':((1->num)->B)#((1->num)->B)->bool)` in
  let constcv = `laurent_const (k0:B ring) cv` in
  let gx' = `modular_red_loc_hom (k0:B ring,k:A ring) v red N x'` in
  let qx' = `laurent_qexpand (k0:B ring) q x'` in
  let sv =
   `ring_sub (modular_function_field_bar (k0:B ring) hq (N * q))
      (laurent_qexpand k0 q x') (laurent_const k0 cv)` in
  let MAIN_TAC spp =
    let AT l th = INST ((spp,spv)::l) (SPEC_ALL th) in
    let r2w0 = vsubst [spp,spv] r2w00 in
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
      MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`] X0NQ_BAR_FIELD_OPS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; uv]
      CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; uv]
      X0_FROB_PLACE_JQ_MEM) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; fu]
      X0_FROB_PLACE_JQ_MEM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(AT [] X0NQ_STRICT_SEP_FUNCTION) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN xv' (fun th ->
      let cl = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 0 cl; el 1 cl; el 2 cl; el 3 cl] THEN
      LABEL_TAC "VAL" (el 4 cl))) THEN
    MP_TAC(AT [w0v,wv] X0NQ_REDUCE_PLACES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
    SUBGOAL_THEN (mk_eq(r2w0,ffu)) ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC w0v o el 6 o CONJUNCTS o
        GEN_REWRITE_RULE I [PLACE_SPECIALIZATION_ALT]) THEN
      ASM_REWRITE_TAC[GSYM place_spec_reduce_fst;
                      GSYM place_spec_reduce_snd] THEN
      STRIP_TAC THENL
       [UNDISCH_TAC(mk_neg(mk_eq(r2w0,uv))) THEN
        MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
        MATCH_MP_TAC FROB_ON_PLACES_GEOM_LEVEL_INJECTIVE THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `q:num`; `N:num`] THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; w0v]
      X0NQ_RESTRICT_SND_PLACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "VAL" (MP_TAC o SPEC ub0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM place_spec_reduce_snd]; ALL_TAC] THEN
    REWRITE_TAC[GSYM place_spec_reduce_snd] THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC(mk_eq(cvv,cvdef)) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(cv:B) IN ring_carrier k0 /\ (red:B->A) cv IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(v:B->bool) subring_of k0` THEN
        UNDISCH_TAC `(cv:B) IN v` THEN REWRITE_TAC[subring_of] THEN
        SET_TAC[];
        UNDISCH_TAC `IMAGE (red:B->A) v = ring_carrier k` THEN
        UNDISCH_TAC `(cv:B) IN v` THEN SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const (k0:B ring) cv IN
      ring_carrier(modular_function_field_bar k0 hq N) /\
      laurent_const k0 cv IN
      ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
      laurent_const (k:A ring) ((red:B->A) cv) IN u`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`k0:B ring`; ffn; `laurent_const (k0:B ring)`]
          RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
        MATCH_MP_TAC(ISPECL [`k0:B ring`; ffl; `laurent_const (k0:B ring)`]
          RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
        MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; uv]
          CURVE_PLACE_IMP) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MATCH_MP_TAC o el 6 o CONJUNCTS) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_neg(mk_eq(list_mk_comb(
        `curve_eval (k:A ring,x0_function_field k N) (laurent_const k)`,
        [uv; gx']),`(red:B->A) cv`)))
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && has "curve_eval" th)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL (regargs @ [w2v; ior2]) CHART_FIBRE_REGPRO_CONST) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    DISCH_THEN(MP_TAC o SPEC cvv o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(INST [xv',tv] (SPEC_ALL X0NQ_TUPLE_LEVEL_BOTH)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
    REWRITE_TAC[o_THM] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(el 6 (CONJUNCTS th)) THEN
      MP_TAC(SPECL [qx'; constcv] (el 10 (CONJUNCTS th)))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; ffk; `laurent_const (k:A ring)`; uv; gx';
      `laurent_const (k:A ring) ((red:B->A) cv)`]
     CURVE_ORD_SUB_EQ_0_OF_EVAL_NE) THEN
    ASM_SIMP_TAC[CURVE_EVAL_CONST] THEN STRIP_TAC THEN
    EXISTS_TAC sv THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC wv THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k0:B ring`; ffl; `laurent_const (k0:B ring)`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; wv]
        X0NQ_RESTRICT_SND_PLACE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(AT [] X0NQ_STRICT_KIND_REDUCE) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN REMOVE_THEN "VAL" (MP_TAC o SPEC ub) THEN
      ASM_REWRITE_TAC[GSYM place_spec_reduce_snd] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[IN_ELIM_THM; hecke_beta_bar] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
      MP_TAC(ISPECL [`k0:B ring`; ffl; `laurent_const (k0:B ring)`; wv]
        CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; ub0]
      MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; ffn; `laurent_const (k0:B ring)`; ub0; xv';
                   cvv] CURVE_HAS_VALUE_EVAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && has "ring_sub" th)) THEN
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && has "ring_sub" th &&
           has "modular_red_loc_hom" th && not(has "curve_ord" th)
        then REWRITE_TAC[SYM th] else failwith "not the residue") THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; RING_SUB_REFL];
      MP_TAC(ISPECL
       [`k0:B ring`; ffl; `laurent_const (k0:B ring)`; w0v; `k0:B ring`; ffn;
        `laurent_const (k0:B ring)`; `hecke_beta_bar (k0:B ring) N q`;
        `ring_sub (modular_function_field_bar (k0:B ring) hq N) x'
           (laurent_const k0 cv)`]
       CURVE_ORD_POS_OF_RESTRICT) THEN
      ASM_SIMP_TAC[RING_SUB] THEN
      MP_TAC(ISPECL [ffn; ffl; `hecke_beta_bar (k0:B ring) N q`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [xv'; constcv]) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_CONST] THEN
      INT_ARITH_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAIN_TAC spv);;

(* THE REGULARITY ON THE STRICT SECOND FIBRE. If f in w2 is regular at the   *)
(* places W of strict second type with second reduction u, u not fixed by    *)
(* F o F, then the second residue of f is regular at u.                      *)
(* CHART_FIBRE_REGULAR_SIDE on the places with first reduction F u: the      *)
(* regularity on all of them is the lemma above; a place among them that is  *)
(* not of strict second type over u has second reduction F (F u), and the    *)
(* separator is its factor.                                                  *)
let X0NQ_STRICT_SND_REGULAR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 u.
        (field k0 /\ algebraically_closed_field k0 /\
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
         place_spec_reduces_divisors k k0 hq N v red sp) /\
        curve_place (k,x0_function_field k N) (laurent_const k) u /\
        ~(frob_on_places_geom_level k q N
            (frob_on_places_geom_level k q N u) = u)
        ==> !f. f IN w2 /\
                (!W. curve_place
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W /\
                     place_spec_strict_snd k k0 hq N q sp W /\
                     place_spec_reduce_snd k0 hq N q sp W = u
                     ==> f IN W)
                ==> iota(r2 f) IN u`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)` in
  let uv = `u:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  let fv = `f:((1->num)->B)#((1->num)->B)->bool`
  and sv = `s:((1->num)->B)#((1->num)->B)->bool` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and w0v = `W0:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and p0 = `P0:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ffl = `modular_function_field_bar (k0:B ring) hq (N * q)`
  and ffk = `x0_function_field (k:A ring) N` in
  let w2v = `w2:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ior2 =
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)) o
    (r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))` in
  let regargs =
   [`k0:B ring`; ffl; `laurent_const (k0:B ring)`; `v:B->bool`; ffk;
    `laurent_const (k:A ring) o (red:B->A)`] in
  let sdv = `sd:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`
  and d1v = `d1:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool` in
  let sd0 =
   `{W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         place_spec_reduce_fst k0 hq N q
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
              ((((1->num)->A)#((1->num)->A)->bool)->bool)) W =
         frob_on_places_geom_level (k:A ring) q N u}`
  and d10 =
   `{W | place_spec_strict_snd (k:A ring) (k0:B ring) hq N q
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
              ((((1->num)->A)#((1->num)->A)->bool)->bool)) W /\
         place_spec_reduce_snd k0 hq N q sp W =
         (u:(((1->num)->A)#((1->num)->A)->bool)->bool)}`
  and r2p00 =
   `place_spec_reduce_snd (k0:B ring) hq N q
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (P0:(((1->num)->B)#((1->num)->B)->bool)->bool)` in
  let MAIN_TAC spp =
    let AT l th = INST ((spp,spv)::l) (SPEC_ALL th) in
    let r2p0 = vsubst [spp,spv] r2p00 in
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
    MP_TAC(AT [] X0NQ_STRICT_REGULAR_WHOLE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "RW") THEN
    MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; uv]
      CURVE_PLACE_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC(mk_eq(sdv,vsubst [spp,spv] sd0)) THEN
    ABBREV_TAC(mk_eq(d1v,vsubst [spp,spv] d10)) THEN
    MP_TAC(ISPECL
     (regargs @
      [w2v; ior2;
       `subring_generated (x0_function_field (k:A ring) N)
          (u:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
       uv; sdv; d1v])
     CHART_FIBRE_REGULAR_SIDE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        EXPAND_TAC "sd" THEN SIMP_TAC[IN_ELIM_THM];
        X_GEN_TAC fv THEN STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{P | curve_place
                (k0:B ring,modular_function_field_bar k0 hq (N * q))
                (laurent_const k0) P /\
               ~(curve_ord (modular_function_field_bar k0 hq (N * q)) P f =
                 &0)}` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_FINITE THEN
          MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
            MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
          ASM_REWRITE_TAC[MULT_EQ_0; curve_has_principal_divisors] THEN
          DISCH_THEN(MP_TAC o SPEC fv) THEN ASM_REWRITE_TAC[];
          EXPAND_TAC "sd" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
          SIMP_TAC[]];
        X_GEN_TAC fv THEN STRIP_TAC THEN USE_THEN "RW" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC wv THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "sd" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
        X_GEN_TAC p0 THEN EXPAND_TAC "sd" THEN EXPAND_TAC "d1" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        SUBGOAL_THEN (mk_neg(mk_eq(r2p0,uv))) ASSUME_TAC THENL
         [DISCH_TAC THEN
          FIRST_X_ASSUM(MP_TAC o check (fun th ->
            is_neg(concl th) && has "place_spec_strict_snd" th)) THEN
          ASM_REWRITE_TAC[place_spec_strict_snd];
          ALL_TAC] THEN
        MP_TAC(AT [p0,w0v] X0NQ_STRICT_SEPARATOR) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN sv STRIP_ASSUME_TAC) THEN
        EXISTS_TAC sv THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
      X_GEN_TAC fv THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "sd" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC wv THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAIN_TAC spv);;

(* ------------------------------------------------------------------------- *)
(* The slots and the degree law on the strict second fibre.                  *)
(* ------------------------------------------------------------------------- *)

(* THE SLOT. For a place W0 of strict second type with second reduction u    *)
(* there is a function e of w2 whose second residue has order 1 at u, with   *)
(* order 1 at W0 and order 0 at the other places of strict second type over  *)
(* u: e = t(T^q), t the slot of level N at the second restriction U0 of W0.  *)
(* By the second law of the place map a place W of the fibre is the one      *)
(* place over its second restriction U whose first reduction is F u, and the *)
(* order of t(T^q) at W is the order of t at U; so the order is 1 if U = U0, *)
(* that is W = W0, and 0 if not.                                             *)
let X0NQ_STRICT_SND_SLOT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 u W0.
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
        curve_place (k,x0_function_field k N) (laurent_const k) u /\
        ~(frob_on_places_geom_level k q N
            (frob_on_places_geom_level k q N u) = u) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W0 /\
        place_spec_strict_snd k k0 hq N q sp W0 /\
        place_spec_reduce_snd k0 hq N q sp W0 = u
        ==> ?e. e IN w2 /\
                ~(iota(r2 e) = ring_0(x0_function_field k N)) /\
                curve_ord (x0_function_field k N) u (iota(r2 e)) = &1 /\
                (!W. curve_place
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W /\
                     place_spec_strict_snd k k0 hq N q sp W /\
                     place_spec_reduce_snd k0 hq N q sp W = u
                     ==> curve_ord (modular_function_field_bar k0 hq (N * q))
                           W e =
                         if W = W0 then &1 else &0)`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)` in
  let tv = `t:((1->num)->B)#((1->num)->B)->bool` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and w0v = `W0:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and w1v = `W1:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ub0 =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_beta_bar k0 N q x IN
         (W0:(((1->num)->B)#((1->num)->B)->bool)->bool)}`
  and ub =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_beta_bar k0 N q x IN
         (W:(((1->num)->B)#((1->num)->B)->bool)->bool)}` in
  let STRICT_TAC =
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [place_spec_strict_snd] o
      check (has "place_spec_strict_snd")) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC in
  let MAIN_TAC spp =
    let AT l th = INST ((spp,spv)::l) (SPEC_ALL th) in
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    STRICT_TAC THEN
    MP_TAC(AT [] X0NQ_STRICT_HAS_COORDINATES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PLACE_SPECIALIZATION_ALT]) THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      ASSUME_TAC(el 0 l) THEN LABEL_TAC "d2" (el 7 l)) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; w0v]
      X0NQ_RESTRICT_SND_PLACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`;
      `red:B->A`; spp; ub0] X0NQ_COORDINATE_SLOT) THEN
    ASM_REWRITE_TAC[GSYM place_spec_reduce_snd] THEN
    DISCH_THEN(X_CHOOSE_THEN tv (fun th ->
      let l = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l] THEN
      LABEL_TAC "SL" (el 3 l))) THEN
    MP_TAC(SPEC_ALL X0NQ_TUPLE_LEVEL_BOTH) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `~(modular_red_loc_hom (k0:B ring,k:A ring) v red N t =
        ring_0(x0_function_field k N))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `laurent_qexpand (k0:B ring) q t` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC wv THEN STRIP_TAC THEN STRICT_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; wv]
      X0NQ_RESTRICT_SND_PLACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "d2" (MP_TAC o SPEC ub) THEN
    ASM_REWRITE_TAC[GSYM place_spec_reduce_fst;
                    GSYM place_spec_reduce_snd] THEN
    DISCH_THEN(X_CHOOSE_THEN w1v (fun th ->
      let l = CONJUNCTS th in
      LABEL_TAC "ORD" (el 3 l) THEN LABEL_TAC "UNIQ" (el 4 l))) THEN
    USE_THEN "UNIQ" (MP_TAC o SPEC wv) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST_ALL_TAC o SYM)] THEN
    SUBGOAL_THEN
     `laurent_qexpand (k0:B ring) q t = hecke_beta_bar k0 N q t`
    SUBST1_TAC THENL [REWRITE_TAC[hecke_beta_bar]; ALL_TAC] THEN
    REMOVE_THEN "ORD" (MP_TAC o SPEC tv) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "SL" (MP_TAC o SPEC ub) THEN
    ASM_REWRITE_TAC[GSYM place_spec_reduce_snd] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC
     `(W:(((1->num)->B)#((1->num)->B)->bool)->bool) = W0`
    THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN (mk_neg(mk_eq(ub,ub0))) (fun th -> REWRITE_TAC[th]) THEN
      DISCH_TAC THEN REMOVE_THEN "UNIQ" (MP_TAC o SPEC w0v) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAIN_TAC spv);;

(* THE DEGREE LAW ON THE STRICT SECOND FIBRE. For every f in w2 with nonzero *)
(* second residue the orders of f at the places of strict second type with   *)
(* second reduction u, u not fixed by F o F, add up to the order at u of the *)
(* second residue of f. CHART_FIBRE_DEGREE_INDUCT with the regularity and    *)
(* the slots above.                                                          *)
let X0NQ_STRICT_SND_DEGREE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 u.
        (field k0 /\ algebraically_closed_field k0 /\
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
         place_spec_reduces_divisors k k0 hq N v red sp) /\
        curve_place (k,x0_function_field k N) (laurent_const k) u /\
        ~(frob_on_places_geom_level k q N
            (frob_on_places_geom_level k q N u) = u)
        ==> !f. f IN w2 /\ ~(iota(r2 f) = ring_0(x0_function_field k N))
                ==> isum {W | (curve_place
                                (k0,modular_function_field_bar k0 hq (N * q))
                                (laurent_const k0) W /\
                               place_spec_strict_snd k k0 hq N q sp W /\
                               place_spec_reduce_snd k0 hq N q sp W = u) /\
                              ~(curve_ord
                                 (modular_function_field_bar k0 hq (N * q))
                                 W f = &0)}
                         (\W. curve_ord
                               (modular_function_field_bar k0 hq (N * q))
                               W f) =
                    curve_ord (x0_function_field k N) u (iota(r2 f))`,
  let head s th =
    try fst(dest_const(fst(strip_comb(concl th)))) = s
    with Failure _ -> false in
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)` in
  let uv = `u:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  let fv = `f:((1->num)->B)#((1->num)->B)->bool`
  and ev = `e:((1->num)->B)#((1->num)->B)->bool` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and w0v = `W0:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and p0 = `P0:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and pv = `P:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ffl = `modular_function_field_bar (k0:B ring) hq (N * q)`
  and ffk = `x0_function_field (k:A ring) N` in
  let w2v = `w2:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ior2 =
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)) o
    (r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))` in
  let regargs =
   [`k0:B ring`; ffl; `laurent_const (k0:B ring)`; `v:B->bool`; ffk;
    `laurent_const (k:A ring) o (red:B->A)`] in
  let dv = `d:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool` in
  let d0 =
   `{W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         place_spec_strict_snd (k:A ring) k0 hq N q
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
              ((((1->num)->A)#((1->num)->A)->bool)->bool)) W /\
         place_spec_reduce_snd k0 hq N q sp W =
         (u:(((1->num)->A)#((1->num)->A)->bool)->bool)}`
  and dfact0 =
   `!P. P IN (d:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool)
        ==> curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) P /\
            place_spec_strict_snd (k:A ring) k0 hq N q
             (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                 ((((1->num)->A)#((1->num)->A)->bool)->bool)) P /\
            place_spec_reduce_snd k0 hq N q sp P =
            (u:(((1->num)->A)#((1->num)->A)->bool)->bool)`
  and seteq0 =
   `{W | (curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W /\
          place_spec_strict_snd (k:A ring) k0 hq N q
           (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
               ((((1->num)->A)#((1->num)->A)->bool)->bool)) W /\
          place_spec_reduce_snd k0 hq N q sp W =
          (u:(((1->num)->A)#((1->num)->A)->bool)->bool)) /\
         ~(curve_ord (modular_function_field_bar k0 hq (N * q)) W
             (f:((1->num)->B)#((1->num)->B)->bool) = &0)} =
    {W | W IN (d:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool) /\
         ~(curve_ord (modular_function_field_bar k0 hq (N * q)) W f = &0)}` in
  let MAIN_TAC spp =
    let AT l th = INST ((spp,spv)::l) (SPEC_ALL th) in
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
    MP_TAC(AT [] X0NQ_STRICT_SND_REGULAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "RI") THEN
    MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; uv]
      CURVE_PLACE_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC(mk_eq(dv,vsubst [spp,spv] d0)) THEN
    SUBGOAL_THEN (vsubst [spp,spv] dfact0) (LABEL_TAC "D") THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL
     (regargs @
      [w2v; ior2;
       `subring_generated (x0_function_field (k:A ring) N)
          (u:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
       uv; dv])
     CHART_FIBRE_DEGREE_INDUCT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        GEN_TAC THEN DISCH_TAC THEN
        USE_THEN "D" (fun th -> ASM_SIMP_TAC[th]);
        X_GEN_TAC fv THEN STRIP_TAC THEN USE_THEN "RI" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC wv THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "d" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
        X_GEN_TAC p0 THEN DISCH_TAC THEN
        USE_THEN "D" (MP_TAC o SPEC p0) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
        MP_TAC(AT [p0,w0v] X0NQ_STRICT_SND_SLOT) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN ev STRIP_ASSUME_TAC) THEN
        EXISTS_TAC ev THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC pv THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        USE_THEN "D" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "DEG")] THEN
    X_GEN_TAC fv THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
    REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
      ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(f:((1->num)->B)#((1->num)->B)->bool) IN w2` THEN
        FIRST_X_ASSUM(MP_TAC o check (head "SUBSET")) THEN SET_TAC[];
        DISCH_THEN SUBST_ALL_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN (vsubst [spp,spv] seteq0) SUBST1_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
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
      FIRST_X_ASSUM(MP_TAC o SPEC fv o
        GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "D" (fun th -> ASM_SIMP_TAC[th])] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAIN_TAC spv);;

(* ------------------------------------------------------------------------- *)
(* The first divisor law.                                                    *)
(* ------------------------------------------------------------------------- *)

(* THE SPLIT. Let u be a place of the residue curve with F (F u) <> u. A     *)
(* place W of level N q has first reduction F u iff it is of strict first    *)
(* type with first reduction F u or of strict second type with second        *)
(* reduction u, and not both: the second reduction of W is F (F u) or u by   *)
(* the first law of the place map, F being one to one on places.             *)
let X0NQ_STRICT_FIBRE_SPLIT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) u.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ field k /\ ring_char k = q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k,x0_function_field k N) (laurent_const k) u /\
        ~(frob_on_places_geom_level k q N
            (frob_on_places_geom_level k q N u) = u)
        ==> !W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W
                ==> ((place_spec_strict_fst k k0 hq N q sp W /\
                      place_spec_reduce_fst k0 hq N q sp W =
                      frob_on_places_geom_level k q N u \/
                      place_spec_strict_snd k k0 hq N q sp W /\
                      place_spec_reduce_snd k0 hq N q sp W = u) <=>
                     place_spec_reduce_fst k0 hq N q sp W =
                     frob_on_places_geom_level k q N u) /\
                    ~((place_spec_strict_fst k k0 hq N q sp W /\
                       place_spec_reduce_fst k0 hq N q sp W =
                       frob_on_places_geom_level k q N u) /\
                      place_spec_strict_snd k k0 hq N q sp W /\
                      place_spec_reduce_snd k0 hq N q sp W = u)`,
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let uv = `u:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  let INJ_TAC =
    MATCH_MP_TAC FROB_ON_PLACES_GEOM_LEVEL_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `q:num`; `N:num`] THEN
    ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC wv THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_REDUCE_PLACES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; uv]
    CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                 `frob_on_places_geom_level (k:A ring) q N u`]
    CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(frob_on_places_geom_level (k:A ring) q N
       (frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N u)) =
      frob_on_places_geom_level k q N u)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(frob_on_places_geom_level (k:A ring) q N
         (frob_on_places_geom_level k q N u) = u)` THEN
    REWRITE_TAC[] THEN INJ_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC wv o el 6 o CONJUNCTS o
    GEN_REWRITE_RULE I [PLACE_SPECIALIZATION_ALT]) THEN
  ASM_REWRITE_TAC[GSYM place_spec_reduce_fst; GSYM place_spec_reduce_snd] THEN
  REWRITE_TAC[place_spec_strict_fst; place_spec_strict_snd] THEN
  ABBREV_TAC
   `a:(((1->num)->A)#((1->num)->A)->bool)->bool =
    place_spec_reduce_fst (k0:B ring) hq N q sp W` THEN
  ABBREV_TAC
   `b:(((1->num)->A)#((1->num)->A)->bool)->bool =
    place_spec_reduce_snd (k0:B ring) hq N q sp W` THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (SUBST_ALL_TAC o SYM)) THENL
   [SUBGOAL_THEN
     `(frob_on_places_geom_level (k:A ring) q N b =
       frob_on_places_geom_level k q N u <=> b = u)`
    SUBST1_TAC THENL
     [EQ_TAC THENL [DISCH_TAC THEN INJ_TAC; SIMP_TAC[]]; ALL_TAC] THEN
    ASM_CASES_TAC `b:(((1->num)->A)#((1->num)->A)->bool)->bool = u` THEN
    ASM_REWRITE_TAC[];
    ASM_CASES_TAC
     `a:(((1->num)->A)#((1->num)->A)->bool)->bool =
      frob_on_places_geom_level k q N u` THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1)
      (SUBST_ALL_TAC o SYM)) THEN
    ASM_MESON_TAC[]]);;

(* THE FIRST DIVISOR LAW of a prolongation tuple over a place specialization *)
(* that reduces divisors: the divisor of a common unit f, filtered to        *)
(* the places of strict first type and pushed forward by the first           *)
(* reduction, has at a place u1 not fixed by F o F the order of the first    *)
(* residue of f. For u1 = F u with u not fixed; the filtered image at F u is *)
(* the sum of the orders of f over the places of strict first type with      *)
(* first reduction F u (CURVE_FILTER_IMAGE_APPLY); by the split these and    *)
(* the strict second fibre over u make up the places with first reduction    *)
(* F u, on which the orders add up to the order of the first residue at F u  *)
(* plus the order of the second residue at u (the sum law), and the degree   *)
(* law above takes the second summand away.                                  *)
let X0NQ_DIVISOR_LAW_FST_OF_FIBREMODEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 .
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
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> prolong_tuple_divisor_law_fst k k0 hq q N sp kr
              (redbar,iota,(w1,r1),(w2,r2))`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)` in
  let uv = `u:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and u1v = `u1:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  let fv = `f:((1->num)->B)#((1->num)->B)->bool` in
  let dv = `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let plw =
   `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                (laurent_const k0)
                (W:(((1->num)->B)#((1->num)->B)->bool)->bool)` in
  let gf =
   `\W. curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) W
          (f:((1->num)->B)#((1->num)->B)->bool)` in
  let tset0 =
   `{W | W IN
         {W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                          (laurent_const k0) W /\
              place_spec_reduce_fst k0 hq N q
               (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                   ((((1->num)->A)#((1->num)->A)->bool)->bool)) W =
              frob_on_places_geom_level (k:A ring) q N u} /\
         ~(curve_ord (modular_function_field_bar k0 hq (N * q)) W
             (f:((1->num)->B)#((1->num)->B)->bool) = &0)}`
  and s1set0 =
   `{W | (curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W /\
          place_spec_strict_fst (k:A ring) k0 hq N q
           (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
               ((((1->num)->A)#((1->num)->A)->bool)->bool)) W /\
          place_spec_reduce_fst k0 hq N q sp W =
          frob_on_places_geom_level k q N u) /\
         ~(curve_ord (modular_function_field_bar k0 hq (N * q)) W
             (f:((1->num)->B)#((1->num)->B)->bool) = &0)}`
  and d2set0 =
   `{W | (curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W /\
          place_spec_strict_snd (k:A ring) k0 hq N q
           (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
               ((((1->num)->A)#((1->num)->A)->bool)->bool)) W /\
          place_spec_reduce_snd k0 hq N q sp W =
          (u:(((1->num)->A)#((1->num)->A)->bool)->bool)) /\
         ~(curve_ord (modular_function_field_bar k0 hq (N * q)) W
             (f:((1->num)->B)#((1->num)->B)->bool) = &0)}` in
  let isum_eq2 = prove
   (`!(s:K->bool) t f g.
        s = t /\ (!x. x IN t ==> f x = g x) ==> isum s f = isum t g`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ISUM_EQ THEN ASM_REWRITE_TAC[]) in
  let MAIN_TAC spp =
    let AT l th = INST ((spp,spv)::l) (SPEC_ALL th) in
    let tset = vsubst [spp,spv] tset0
    and s1set = vsubst [spp,spv] s1set0
    and d2set = vsubst [spp,spv] d2set0 in
    let SPLIT_TAC =
      X_GEN_TAC wv THEN ASM_CASES_TAC plw THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "SPLIT" (MP_TAC o SPEC wv) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONV_TAC TAUT in
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
    MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_ASSUM(fun th ->
      let cl = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
      ASSUME_TAC(el 5 (CONJUNCTS
        (MATCH_MP CHART_FIBRE_REGPRO_RING (el 4 cl)))) THEN
      ASSUME_TAC(el 5 (CONJUNCTS
        (MATCH_MP CHART_FIBRE_REGPRO_RING (el 5 cl))))) THEN
    REWRITE_TAC[PROLONG_TUPLE_DIVISOR_LAW_FST] THEN
    MAP_EVERY X_GEN_TAC [fv; dv; u1v] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(LABEL_TAC "DV" o check (fun th ->
      is_forall(concl th) && has "dest_frag" th)) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; u1v]
      FROB_ON_PLACES_GEOM_LEVEL_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN uv
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    SUBGOAL_THEN
     `~(frob_on_places_geom_level (k:A ring) q N
         (frob_on_places_geom_level k q N u) = u)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && has "frob_on_places_geom_level" th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((iota:(((1->num)->C)#((1->num)->C)->bool)->
              (((1->num)->A)#((1->num)->A)->bool))
          (r1 (f:((1->num)->B)#((1->num)->B)->bool)) =
        ring_0(x0_function_field (k:A ring) N)) /\
      ~(iota (r2 f) = ring_0(x0_function_field k N))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(AT [] X0NQ_SUM_LAW_ISUM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC fv) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(AT [] X0NQ_STRICT_SND_DEGREE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC fv) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(AT [] X0NQ_STRICT_FIBRE_SPLIT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "SPLIT") THEN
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
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC(list_mk_icomb "isum" [s1set; gf]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC isum_eq2 THEN CONJ_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; frag_support] THEN
        X_GEN_TAC wv THEN
        ASM_CASES_TAC
         `dest_frag (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) W =
          &0`
        THENL
         [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          USE_THEN "DV" (fun th -> MP_TAC(MATCH_MP th (ASSUME plw))) THEN
          ASM_REWRITE_TAC[];
          SUBGOAL_THEN plw ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          USE_THEN "DV" (fun th ->
            ASSUME_TAC(GSYM(MATCH_MP th (ASSUME plw)))) THEN
          ASM_REWRITE_TAC[]];
        REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "DV" (fun th -> ASM_SIMP_TAC[th])];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_eq(tset,list_mk_icomb "UNION" [s1set; d2set]))
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN SPLIT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (list_mk_icomb "DISJOINT" [s1set; d2set]) ASSUME_TAC THENL
     [REWRITE_TAC[DISJOINT] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN SPLIT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (list_mk_icomb "FINITE" [tset]) MP_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `frag_support
         (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag)` THEN
      REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
      GEN_TAC THEN STRIP_TAC THEN USE_THEN "DV" (fun th -> ASM_SIMP_TAC[th]);
      ASM_REWRITE_TAC[FINITE_UNION] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [gf; s1set; d2set] ISUM_UNION) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = tset)) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAIN_TAC spv);;

the_interface := mg_x0model_strict_saved_interface;;
type_invention_error := mg_x0model_strict_saved_tie;;
