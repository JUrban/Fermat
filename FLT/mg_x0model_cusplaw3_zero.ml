(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the zero side over a   *)
(* place of the residue curve that is not affine, and the ramification       *)
(* indices of the infinity side over a place of level N.                     *)
(*                                                                           *)
(* The setting is that of FLT/mg_x0model_cusplaw3_sum.ml: b a place of       *)
(* level N whose reduction y = sp b is not affine, u the place with          *)
(* Frobenius u = y, t the slot of level N at b.                              *)
(*  - X0NQ_CUSP_INDEX_SUM (of that file): the ramification indices of the    *)
(*    places of level N q over b add up to 1 + q;                            *)
(*  - X0NQ_CUSP_REGULAR_WHOLE_SND: a function of the second prolongation     *)
(*    that is regular at every place with first reduction y has a second     *)
(*    residue regular at u (the sum law and the units t - 1, t' - 1);        *)
(*  - X0NQ_CUSP_ZERO_BOUND: let sd be a set of places with first reduction y *)
(*    and second reduction u on which the second prolongation is regular.    *)
(*    Then q is at most the sum of the ramification indices of the places of *)
(*    sd on the zero side over b. Proof: on sd the second prolongation is    *)
(*    regular and semicontinuous on the zero side (CHART_FIBRE_SPLIT_SIDE):  *)
(*    at a place of the infinity side the factor is t' minus its value, with *)
(*    second residue 1; at a place P of the zero side it is c(T^q) - a, c a  *)
(*    coordinate of level N at u and a its value at the second restriction   *)
(*    of P, with second residue of order 1 at u. The second residue of the   *)
(*    slot t is its first residue with T^q for T, of order q at u, and the   *)
(*    order of t at a place of sd is its index over b or 0;                  *)
(*  - X0NQ_CUSP_INFTY_INDEX_OF_ZERO_BOUND: with that bound the indices of    *)
(*    the infinity side over b add up to 1: the two parts are disjoint, the  *)
(*    indices of all places over b add up to 1 + q, and some place of the    *)
(*    infinity side lies over b;                                             *)
(*  - X0NQ_CUSP_INFTY_INDEX_OF_REGULAR_SND: the two steps together;          *)
(*  - X0NQ_CUSP_INFTY_INDEX_FIXED: the case Frobenius (Frobenius u) = u,     *)
(*    with sd the set of all places with first reduction y.                  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_cusplaw3_zero_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_cusplaw3_sum.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_strict.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_cusplaw3_lib.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sides.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := true;;

let mg_x0model_cusplaw3_zero_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The regularity of the second prolongation over a place that is not        *)
(* affine.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* If f in w2 is regular at every place of level N q whose first reduction   *)
(* is y = Frobenius u, y not affine, then the second residue of f is regular *)
(* at u: CHART_FIBRE_REGULAR_OF_SUM with the second prolongation in the      *)
(* first place, the sum law over these places and the units t - 1 (a unit of *)
(* the second prolongation, in the maximal ideal of the first) and t' - 1.   *)
let X0NQ_CUSP_REGULAR_WHOLE_SND = prove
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
        ~is_affine_geom_place k N (frob_on_places_geom_level k q N u)
        ==> !f. f IN w2 /\
                (!W. curve_place
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W /\
                     place_spec_reduce_fst k0 hq N q sp W =
                     frob_on_places_geom_level k q N u
                     ==> f IN W)
                ==> iota(r2 f) IN u`,
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)`
  and sppicv =
   `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)` in
  let uv = `u:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  let fv = `f:((1->num)->B)#((1->num)->B)->bool` in
  let pv = `P:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ev = `e:((1->num)->B)#((1->num)->B)->bool`
  and ev' = `e':((1->num)->B)#((1->num)->B)->bool` in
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
  let tq =
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
      (r1 (prolong_tuple_t_zero (k0:B ring) hq N q))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_CUSP_UNITS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_RESIDUE_T) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_RESIDUE_J) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 4 o CONJUNCTS) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(SPEC_ALL X0NQ_SUM_LAW_ISUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "SUM") THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `m:B->bool`]
    X0NQ_VALUATION_DIVIDES_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0NQ_RESIDUE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; uv]
    CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~is_affine_geom_place (k:A ring) N u` ASSUME_TAC THENL
   [ASM_SMT_TAC[IS_AFFINE_GEOM_PLACE_FROB_ON_PLACES_GEOM_LEVEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q * q - 1 = 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `q:num`; `2`; `q:num`] LE_MULT2) THEN
    ASM_SIMP_TAC[PRIME_GE_2] THEN
    SPEC_TAC(`q * q`,`n:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; fu; tq; `q * q - 1`]
    X0NQ_PLACE_NOT_AFFINE_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; uv; tq; `q * q - 1`]
    X0NQ_PLACE_NOT_AFFINE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `v:B->bool`; `m:B->bool`; `red:B->A`; spv; sppicv]
    X0NQ_CUSP_FIBRE_SIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "SIDES") THEN
  MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; uv]
    CURVE_PLACE_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `e = ring_sub (modular_function_field_bar (k0:B ring) hq (N * q))
          (prolong_tuple_t_infty k0 hq N q)
          (ring_1(modular_function_field_bar k0 hq (N * q)))` THEN
  ABBREV_TAC
   `e' = ring_sub (modular_function_field_bar (k0:B ring) hq (N * q))
           (prolong_tuple_t_zero k0 hq N q)
           (ring_1(modular_function_field_bar k0 hq (N * q)))` THEN
  ABBREV_TAC
   `sd = {W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                          (laurent_const k0) W /\
              place_spec_reduce_fst k0 hq N q
               (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                   ((((1->num)->A)#((1->num)->A)->bool)->bool)) W =
              frob_on_places_geom_level (k:A ring) q N u}` THEN
  SUBGOAL_THEN
   `(!P. P IN sd
         ==> curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) P) /\
    (!P. P IN sd ==> (e:((1->num)->B)#((1->num)->B)->bool) IN P) /\
    (!P. P IN sd ==> (e':((1->num)->B)#((1->num)->B)->bool) IN P)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["sd"; "e"; "e'"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "SIDES" (MP_TAC o SPEC pv) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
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
  EXPAND_TAC "sd" THEN REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The zero side: the bound q for the indices.                               *)
(* ------------------------------------------------------------------------- *)

(* Let sd be a set of places of level N q with first reduction y = sp b =    *)
(* Frobenius u, y not affine, and second reduction u, such that a function   *)
(* of w2 that is regular on sd has a second residue regular at u. Then q is  *)
(* at most the sum of the ramification indices over b of the places of sd on *)
(* the zero side that restrict to b.                                         *)
let X0NQ_CUSP_ZERO_BOUND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 u b sd.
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
        sp b = frob_on_places_geom_level k q N u /\
        (!W. W IN sd
             ==> curve_place (k0,modular_function_field_bar k0 hq (N * q))
                             (laurent_const k0) W /\
                 place_spec_reduce_fst k0 hq N q sp W =
                 frob_on_places_geom_level k q N u /\
                 place_spec_reduce_snd k0 hq N q sp W = u) /\
        (!f. f IN w2 /\ (!W. W IN sd ==> f IN W) ==> iota(r2 f) IN u)
        ==> &q <= isum {W | W IN sd /\
                            prolong_tuple_is_zero_side k k0 hq N q v red W /\
                            {x | x IN ring_carrier
                                       (modular_function_field_bar k0 hq N) /\
                                 hecke_alpha_bar k0 N q x IN W} = b}
             (\W. &(ramification_index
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
                                        hq (N * q)) y IN W))}))`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let is_lt th =
    try fst(dest_const(fst(strip_comb(concl th)))) = "int_lt"
    with Failure _ -> false in
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)`
  and sppicv =
   `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)` in
  let uv = `u:(((1->num)->A)#((1->num)->A)->bool)->bool` in
  let fv = `f:((1->num)->B)#((1->num)->B)->bool` in
  let tv = `t:((1->num)->B)#((1->num)->B)->bool`
  and t2v = `t2:((1->num)->B)#((1->num)->B)->bool` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and pv = `P:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and p0 = `P0:(((1->num)->B)#((1->num)->B)->bool)->bool` in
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
  let sdv = `sd:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`
  and d1v = `d1:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool` in
  let rt = `modular_red_loc_hom (k0:B ring,k:A ring) v red N t`
  and g2 = `modular_red_loc_hom (k0:B ring,k:A ring) v red N t2` in
  let qt2 = `laurent_qexpand (k0:B ring) q t2`
  and tz = `prolong_tuple_t_zero (k0:B ring) hq N q` in
  let rsp =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_beta_bar k0 N q x IN
         (P:(((1->num)->B)#((1->num)->B)->bool)->bool)}` in
  let oq =
   `curve_ord (x0_function_field (k:A ring) N) u
      (laurent_qexpand k q (modular_red_loc_hom (k0:B ring,k) v red N t)) =
    &q` in
  let isum_eq = prove
   (`!(s:X->bool) s' f g.
        (!x. x IN s <=> x IN s') /\ (!x. x IN s' ==> f x = g x)
        ==> isum s f = isum s' g`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `s:X->bool = s'` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION];
      MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[]]) in
  let sub_add = RING_RULE
   `!r (x:Y) c.
        x IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_add r (ring_sub r x c) c = x` in
  let sub_qa =
   `ring_sub (modular_function_field_bar (k0:B ring) hq (N * q))
      (laurent_qexpand k0 q t2) (laurent_const k0 (a:B))`
  and ee =
   `ring_sub (modular_function_field_bar (k0:B ring) hq (N * q))
      (prolong_tuple_t_zero k0 hq N q)
      (laurent_const k0
        (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
           (laurent_const k0)
           (P0:(((1->num)->B)#((1->num)->B)->bool)->bool)
           (prolong_tuple_t_zero k0 hq N q)))` in
  let FACTOR_TAC =
    X_GEN_TAC p0 THEN DISCH_TAC THEN
    USE_THEN "SD" (MP_TAC o SPEC p0) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_CASES_TAC
     `(P0:(((1->num)->B)#((1->num)->B)->bool)->bool) IN d1` THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "QT" (MP_TAC o SPEC p0) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      USE_THEN "RC" (MP_TAC o SPEC `a:B`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [qt2; `laurent_const (k0:B ring) a`] o
        el 10 o CONJUNCTS o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
      EXISTS_TAC sub_qa THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [X_GEN_TAC pv THEN DISCH_TAC THEN
        MATCH_MP_TAC(ISPECL
         [`k0:B ring`; ffl; `laurent_const (k0:B ring)`]
         CURVE_PLACE_ORD_NONNEG) THEN
        USE_THEN "QT" (MP_TAC o SPEC pv) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
        USE_THEN "SD" (MP_TAC o SPEC pv) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
        MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[];
        FIRST_X_ASSUM(MP_TAC o check is_lt) THEN INT_ARITH_TAC];
      USE_THEN "SIDES" (MP_TAC o SPEC p0) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && free_in d1v (concl th))) THEN
      EXPAND_TAC "d1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`;
                     `q:num`; `v:B->bool`; `m:B->bool`; `red:B->A`; p0]
        X0NQ_INFTY_SIDE_T_ZERO_VALUE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL (regargs @ [w2v; ior2; sdv; tz; p0])
        CHART_FIBRE_FACTOR_AT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[o_THM]; REWRITE_TAC[o_THM] THEN STRIP_TAC] THEN
      EXISTS_TAC ee THEN ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let n = length ths in
    MAP_EVERY ASSUME_TAC (fst(chop_list (n - 2) ths)) THEN
    LABEL_TAC "SD" (el (n - 2) ths) THEN LABEL_TAC "RW" (el (n - 1) ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:B. a IN v ==> a IN ring_carrier k0` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) subring_of k0` THEN
    REWRITE_TAC[subring_of] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_CUSP_SLOT_OVER_PLACE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN tv (fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "SLOT" (last ths))) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_LEVEL_BOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
  SUBGOAL_THEN oq ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; uv; rt]
      CURVE_ORD_LAURENT_QEXPAND_EQ_MUL) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT; INT_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_qexpand k q
        (modular_red_loc_hom (k0:B ring,k:A ring) v red N t) =
      ring_0(x0_function_field k N))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC oq THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_RESIDUE_T) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 3 (CONJUNCTS th)) THEN ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2
    (GEN_REWRITE_RULE I [field_extension] th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0NQ_RESIDUE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; uv]
    CURVE_PLACE_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; uv]
    X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; uv]
    CURVE_ORD_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o check (fun th ->
    concl th = mk_comb(`field:(((1->num)->A)#((1->num)->A)->bool)ring->bool`,
                       ffk))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
    MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o check (fun th ->
      has "field_extension" th && has "x0_function_field" th)) THEN
  MP_TAC(ISPECL (regargs @ [w2v; ior2]) CHART_FIBRE_REGPRO_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "RC" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier k0
         ==> laurent_const (k0:B ring) a IN
             ring_carrier(modular_function_field_bar k0 hq (N * q))) /\
    (!a. a IN ring_carrier k0
         ==> laurent_const (k0:B ring) a IN
             ring_carrier(modular_function_field_bar k0 hq N)) /\
    (!d. d IN ring_carrier k
         ==> laurent_const (k:A ring) d IN
             ring_carrier(x0_function_field k N))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k0:B ring`; ffl; `laurent_const (k0:B ring)`]
        RING_HOMOMORPHISM_IN_CARRIER);
      MATCH_MP_TAC(ISPECL [`k0:B ring`; ffn; `laurent_const (k0:B ring)`]
        RING_HOMOMORPHISM_IN_CARRIER);
      MATCH_MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`]
        RING_HOMOMORPHISM_IN_CARRIER)] THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`v:B->bool`; `k:A ring`; `red:B->A`] X0NQ_RED_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o SPEC uv o
    GEN_REWRITE_RULE I [PLACE_SPEC_HAS_COORDINATES]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN t2v (fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "CO" (last ths))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  MP_TAC(INST [t2v,tv] (SPEC_ALL X0NQ_TUPLE_LEVEL_BOTH)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 3 (CONJUNCTS th)) THEN ASSUME_TAC(el 7 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; t2v]
    X0NQ_HECKE_BAR_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; tv]
    X0NQ_HECKE_BAR_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!d. d IN ring_carrier k /\
        &0 < curve_ord (x0_function_field (k:A ring) N) u
               (ring_sub (x0_function_field k N)
                  (modular_red_loc_hom (k0:B ring,k) v red N t2)
                  (laurent_const k d))
        ==> curve_eval (k,x0_function_field k N) (laurent_const k) u
              (modular_red_loc_hom (k0,k) v red N t2) = d`
  (LABEL_TAC "EV") THENL
   [X_GEN_TAC `d:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; uv; g2;
                   `d:A`] CURVE_EVAL_EQ_CONST) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check is_lt) THEN
      ASM_SIMP_TAC[RING_SUB_REFL; CURVE_ORD_0] THEN INT_ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "EV" (MP_TAC o SPEC `c:A`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV; DISCH_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub (x0_function_field (k:A ring) N)
        (modular_red_loc_hom (k0:B ring,k) v red N t2)
        (laurent_const k c) = ring_0(x0_function_field k N))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN sd
        ==> laurent_qexpand (k0:B ring) q t2 IN P /\
            ?a. a IN v /\ (red:B->A) a = c /\
                &0 < curve_ord (modular_function_field_bar k0 hq (N * q)) P
                       (ring_sub (modular_function_field_bar k0 hq (N * q))
                          (laurent_qexpand k0 q t2) (laurent_const k0 a))`
  (LABEL_TAC "QT") THENL
   [X_GEN_TAC pv THEN DISCH_TAC THEN
    USE_THEN "SD" (MP_TAC o SPEC pv) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; pv]
      X0NQ_RESTRICT_SND_PLACE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "CO" (MP_TAC o SPEC rsp) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM place_spec_reduce_snd]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier k0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(red:B->A) a = c` ASSUME_TAC THENL
     [USE_THEN "EV" (MP_TAC o SPEC `(red:B->A) a`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; ffl; `laurent_const (k0:B ring)`; pv; `k0:B ring`; ffn;
      `laurent_const (k0:B ring)`; `hecke_beta_bar (k0:B ring) N q`;
      `ring_sub (modular_function_field_bar (k0:B ring) hq N) t2
         (laurent_const k0 a)`]
     CURVE_ORD_POS_OF_RESTRICT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN
     `hecke_beta_bar (k0:B ring) N q
        (ring_sub (modular_function_field_bar k0 hq N) t2
           (laurent_const k0 a)) =
      ring_sub (modular_function_field_bar k0 hq (N * q))
        (laurent_qexpand k0 q t2) (laurent_const k0 a)`
    SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [t2v; `laurent_const (k0:B ring) a`] o
        MATCH_MP RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_CONST];
      DISCH_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [ffl; qt2; `laurent_const (k0:B ring) a`] sub_add) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check
       (fun th -> has "curve_place" th && free_in pv (concl th) &&
                  not(has "hecke_beta_bar" th))) THEN
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`k0:B ring`; ffl; `laurent_const (k0:B ring)`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_SUB; INT_LT_IMP_LE];
      EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN sd
        ==> curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) P /\
            curve_place_degree (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) P = 1`
  ASSUME_TAC THENL
   [X_GEN_TAC pv THEN DISCH_TAC THEN
    USE_THEN "SD" (MP_TAC o SPEC pv) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
    ASM_REWRITE_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `v:B->bool`; `m:B->bool`; `red:B->A`; spv; sppicv]
    X0NQ_CUSP_FIBRE_SIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "SIDES") THEN
  SUBGOAL_THEN
   `!P. P IN sd ==> prolong_tuple_t_zero (k0:B ring) hq N q IN P`
  ASSUME_TAC THENL
   [X_GEN_TAC pv THEN DISCH_TAC THEN
    USE_THEN "SD" (MP_TAC o SPEC pv) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "SIDES" (MP_TAC o SPEC pv) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `d1 = {W | prolong_tuple_is_zero_side (k:A ring) (k0:B ring) hq N q v red
              W}` THEN
  MP_TAC(ISPECL
   (regargs @
    [w2v; ior2;
     `subring_generated (x0_function_field (k:A ring) N)
        (u:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
     uv; sdv; d1v])
   CHART_FIBRE_SPLIT_SIDE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC fv THEN STRIP_TAC THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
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
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
        ASM_SIMP_TAC[]];
      X_GEN_TAC fv THEN STRIP_TAC THEN USE_THEN "RW" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      FACTOR_TAC];
    DISCH_THEN(MP_TAC o SPEC tv o CONJUNCT2)] THEN
  REWRITE_TAC[o_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_INTER] THEN X_GEN_TAC pv THEN STRIP_TAC THEN
    USE_THEN "SD" (MP_TAC o SPEC pv) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k0:B ring`; ffl; `laurent_const (k0:B ring)`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "SLOT" (MP_TAC o SPEC pv) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[INT_POS; INT_LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(INT_ARITH `a:int = b ==> x <= a ==> x <= b`) THEN
  MATCH_MP_TAC isum_eq THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN
  EXPAND_TAC "d1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC wv THENL
   [ASM_CASES_TAC
     `(W:(((1->num)->B)#((1->num)->B)->bool)->bool) IN sd` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "SD" (MP_TAC o SPEC wv) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "SLOT" (MP_TAC o SPEC wv) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; wv; tv]
      X0NQ_ORD_RESTRICT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    COND_CASES_TAC THEN REWRITE_TAC[INT_OF_NUM_EQ; LT_NZ] THEN SIMP_TAC[];
    STRIP_TAC THEN
    USE_THEN "SD" (MP_TAC o SPEC wv) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "SLOT" (MP_TAC o SPEC wv) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The infinity side: the indices over b add up to 1.                        *)
(* ------------------------------------------------------------------------- *)

(* If q is at most the sum of the indices of the places of a set sd on the   *)
(* zero side over b, the indices of the places of the infinity side over b   *)
(* add up to 1: the two parts are disjoint (a place of the zero side is not  *)
(* on the infinity side) and lie among the places over b, whose indices add  *)
(* up to 1 + q, and some place of the infinity side lies over b.             *)
let X0NQ_CUSP_INFTY_INDEX_OF_ZERO_BOUND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 u b sd.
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
        sp b = frob_on_places_geom_level k q N u /\
        (!W. W IN sd
             ==> curve_place (k0,modular_function_field_bar k0 hq (N * q))
                             (laurent_const k0) W) /\
        &q <= isum {W | W IN sd /\
                        prolong_tuple_is_zero_side k k0 hq N q v red W /\
                        {x | x IN ring_carrier
                                   (modular_function_field_bar k0 hq N) /\
                             hecke_alpha_bar k0 N q x IN W} = b}
             (\W. &(ramification_index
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
                                        hq (N * q)) y IN W))}))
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
                              (modular_function_field_bar k0 hq N) /\
                            hecke_alpha_bar k0 N q x IN W},
                      subring_generated
                       (modular_function_field_bar k0 hq (N * q)) W)
                     (hecke_alpha_bar k0 N q)
                     {y | y IN W /\
                          (y = ring_0(modular_function_field_bar k0
                                        hq (N * q)) \/
                           ~(ring_inv (modular_function_field_bar k0
                                        hq (N * q)) y IN W))})) =
            &1`,
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)`
  and sppicv =
   `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and w0 = `W0:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ffn = `modular_function_field_bar (k0:B ring) hq N` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let n = length ths in
    MAP_EVERY ASSUME_TAC (fst(chop_list (n - 2) ths)) THEN
    LABEL_TAC "SD" (el (n - 2) ths) THEN LABEL_TAC "ZB" (el (n - 1) ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL X0NQ_CUSP_INDEX_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "S")] THEN
  MP_TAC(SPEC_ALL X0NQ_CUSP_INFTY_SIDE_OVER_PLACE_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN w0 STRIP_ASSUME_TAC) THEN
  USE_THEN "S" (fun sth -> USE_THEN "ZB" (fun zth -> W(fun (asl,w) ->
    let ob = rand(rator(lhs(concl sth)))
    and zs = rand(rator(rand(concl zth)))
    and ia = rand(rator(lhs w)) and f = rand(lhs w) in
    MP_TAC(ISPECL [ob; ia; zs; f; `&q:int`] ISUM_DISJOINT_PARTS_EQ_1)))) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC wv THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "SD" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    X_GEN_TAC wv THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                   `v:B->bool`; `m:B->bool`; `red:B->A`; spv; sppicv; wv]
      X0NQ_NOT_INFTY_SIDE_OF_ZERO_SIDE) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC wv THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; wv;
                   mk_comb(`ring_0:(((1->num)->B)#((1->num)->B)->bool)ring->
                             ((1->num)->B)#((1->num)->B)->bool`,ffn)]
      X0NQ_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[RING_0; INT_OF_NUM_LE; ARITH_RULE `1 <= e <=> 0 < e`] THEN
    SIMP_TAC[];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN EXISTS_TAC w0 THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[INT_POS];
    USE_THEN "S" ACCEPT_TAC;
    USE_THEN "ZB" ACCEPT_TAC]);;

(* The two steps together: for a set sd of places with first reduction y and *)
(* second reduction u on which the second prolongation is regular, the       *)
(* indices of the infinity side over b add up to 1.                          *)
let X0NQ_CUSP_INFTY_INDEX_OF_REGULAR_SND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 u b sd.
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
        sp b = frob_on_places_geom_level k q N u /\
        (!W. W IN sd
             ==> curve_place (k0,modular_function_field_bar k0 hq (N * q))
                             (laurent_const k0) W /\
                 place_spec_reduce_fst k0 hq N q sp W =
                 frob_on_places_geom_level k q N u /\
                 place_spec_reduce_snd k0 hq N q sp W = u) /\
        (!f. f IN w2 /\ (!W. W IN sd ==> f IN W) ==> iota(r2 f) IN u)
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
                              (modular_function_field_bar k0 hq N) /\
                            hecke_alpha_bar k0 N q x IN W},
                      subring_generated
                       (modular_function_field_bar k0 hq (N * q)) W)
                     (hecke_alpha_bar k0 N q)
                     {y | y IN W /\
                          (y = ring_0(modular_function_field_bar k0
                                        hq (N * q)) \/
                           ~(ring_inv (modular_function_field_bar k0
                                        hq (N * q)) y IN W))})) =
            &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_CUSP_ZERO_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_CUSP_INFTY_INDEX_OF_ZERO_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The case of a place fixed by the square of Frobenius.                     *)
(* ------------------------------------------------------------------------- *)

(* If Frobenius (Frobenius u) = u, every place of level N q with first       *)
(* reduction y = Frobenius u has second reduction u (the first law of the    *)
(* place map and the injectivity of Frobenius), and the second prolongation  *)
(* is regular on the set of all these places.                                *)
let X0NQ_CUSP_INFTY_INDEX_FIXED = prove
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
        sp b = frob_on_places_geom_level k q N u /\
        frob_on_places_geom_level k q N (frob_on_places_geom_level k q N u) =
        u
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
                              (modular_function_field_bar k0 hq N) /\
                            hecke_alpha_bar k0 N q x IN W},
                      subring_generated
                       (modular_function_field_bar k0 hq (N * q)) W)
                     (hecke_alpha_bar k0 N q)
                     {y | y IN W /\
                          (y = ring_0(modular_function_field_bar k0
                                        hq (N * q)) \/
                           ~(ring_inv (modular_function_field_bar k0
                                        hq (N * q)) y IN W))})) =
            &1`,
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)`
  and sppicv =
   `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let sdv = `sd:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool` in
  let sd0 =
   `{W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         place_spec_reduce_fst k0 hq N q
          (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
              ((((1->num)->A)#((1->num)->A)->bool)->bool)) W =
         frob_on_places_geom_level (k:A ring) q N u}` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  MP_TAC(INST [sd0,sdv] (SPEC_ALL X0NQ_CUSP_INFTY_INDEX_OF_REGULAR_SND)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC wv THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                   `v:B->bool`; `m:B->bool`; `red:B->A`; spv; sppicv; wv]
      X0NQ_REDUCE_PLACES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2)] THEN
    FIRST_ASSUM(MP_TAC o SPEC wv o el 6 o CONJUNCTS o
      GEN_REWRITE_RULE I [PLACE_SPECIALIZATION_ALT]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM place_spec_reduce_fst; GSYM place_spec_reduce_snd] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [MATCH_MP_TAC FROB_ON_PLACES_GEOM_LEVEL_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `q:num`; `N:num`] THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    MP_TAC(SPEC_ALL X0NQ_CUSP_REGULAR_WHOLE_SND) THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_x0model_cusplaw3_zero_saved_interface;;
type_invention_error := mg_x0model_cusplaw3_zero_saved_tie;;
