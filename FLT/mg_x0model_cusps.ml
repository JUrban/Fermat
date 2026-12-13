(* ========================================================================= *)
(* The charts of X_0(N q) on all places: the degree laws over the cusps      *)
(* fixed by the square of Frobenius, and the statement.                      *)
(*                                                                           *)
(* In the setting of FLT/mg_x0model_explicit.ml, let y be a place of         *)
(* the residue curve X_0(N) over k that is not affine, fixed by the square   *)
(* of Frobenius and not supersingular. The first chart has the degree law on *)
(* the places of the infinity side over y (X0NQ_FULL_CHARTS_CUSP_FST_LAWS)   *)
(* and the second chart on the places of the zero side over y                *)
(* (X0NQ_FULL_CHARTS_CUSP_SND_LAWS). With the degree laws over the affine    *)
(* fixed places (FLT/mg_x0model_affine.ml) this gives the charts on all      *)
(* places with the domains written out (X0NQ_FULL_CHARTS_EXPLICIT).          *)
(*                                                                           *)
(* How the proofs go. The law of a chart at a cusp is known for the common   *)
(* units of the two charts (the cusp laws of a model); it extends to the     *)
(* whole chart as soon as one function with nonzero residue satisfies it and *)
(* its powers compensate for the other chart (X0NQ_FULL_CHARTS_CUSP_FST,     *)
(* _SND). For the first chart that function is the modular unit u: its law   *)
(* on the infinity side is the theorem on the divisor laws of the modular    *)
(* unit, read as a sum over the fibre (X0NQ_MODULAR_UNIT_CUSP_LAW_INFTY).    *)
(* For the second chart it is u' = q^12 / u: the Atkin-Lehner automorphism   *)
(* maps the zero side over y onto the infinity side over y and u' to u       *)
(* (X0NQ_MODULAR_UNIT_CUSP_LAW_ZERO). A place of each side over y exists by  *)
(* the theorem on the sides over a cusp.                                     *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_cusps_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_affine.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_onesided.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cuspfibre.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

let mg_x0model_cusps_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two elements of the free abelian group on s with the same coefficients on *)
(* s are equal.                                                              *)
(* ------------------------------------------------------------------------- *)

let FREE_ABELIAN_GROUP_EQ_ON = prove
 (`!(s:A->bool) c1 c2.
        c1 IN group_carrier(free_abelian_group s) /\
        c2 IN group_carrier(free_abelian_group s) /\
        (!x. x IN s ==> dest_frag c1 x = dest_frag c2 x)
        ==> c1 = c2`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support;
              FRAG_EQ; FUN_EQ_THM] THEN
  MESON_TAC[]);;

(* ========================================================================= *)
(* THE MODULAR UNIT AT THE CUSPS.                                            *)
(* ========================================================================= *)

(* The modular unit alone in the setting (X0NQ_MODULAR_UNIT_BASICS without   *)
(* its partner).                                                             *)
let X0NQ_MODULAR_UNIT_FST = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws u.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
        ==> u IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(u = ring_0(modular_function_field_bar k0 hq (N * q))) /\
            u IN w1 /\ ~(r1 u = ring_0(x0_function_field_full kr N)) /\
            u IN w2 /\ r2 u = ring_0(x0_function_field_full kr N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(x7c_spec_last
   `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
      (laurent_const k0 (hq(&q pow 12)))
      (ring_inv (modular_function_field_bar k0 hq (N * q)) u)`
   X0NQ_MODULAR_UNIT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* THE LAW OF THE MODULAR UNIT ON THE INFINITY SIDE, AS A SUM: for a place c *)
(* of the infinity side, the orders of u at the places of the infinity side  *)
(* with the first reduction of c add up to the order of the first residue of *)
(* u at that reduction. The divisor of the theorem on the divisor laws of    *)
(* the modular unit is the divisor of u (FREE_ABELIAN_GROUP_EQ_ON), and its  *)
(* image is a sum over the fibre (FRAG_OF_FUNCTION).                         *)
let X0NQ_MODULAR_UNIT_CUSP_LAW_INFTY = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws u c.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) c /\
        prolong_tuple_is_infty_side k k0 hq N q v red c
        ==> isum {W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                      prolong_tuple_is_infty_side k k0 hq N q v red W /\
                      place_spec_reduce_fst k0 hq N q sp W =
                      place_spec_reduce_fst k0 hq N q sp c /\
                      ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                  W u = &0)}
                 (\W. curve_ord (modular_function_field_bar k0 hq (N * q))
                                W u) =
            curve_ord (x0_function_field k N)
                      (place_spec_reduce_fst k0 hq N q sp c) (iota(r1 u))`,
  let pl =
   `{W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W}` in
  let vd' = mk_var("D'",type_of x7_D) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SET")
   (CONJUNCTS_THEN2 (LABEL_TAC "EU") STRIP_ASSUME_TAC)) THEN
  USE_THEN "SET" (fun s -> USE_THEN "EU" (fun eu ->
    STRIP_ASSUME_TAC(MATCH_MP X0NQ_MODULAR_UNIT_FST (CONJ s eu)) THEN
    MP_TAC(el 2 (CONJUNCTS(MATCH_MP X0NQ_FULL_CHARTS_BASICS s))))) THEN
  REMOVE_THEN "EU" (ASSUME_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o SPEC x7c_vu) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "SET" x7c_setting_tac THEN
  x7c_use (x7c_spec_last x7c_vu X0NQ_MODULAR_UNIT_DIVISOR_LAWS)
   (X_CHOOSE_THEN x7_D
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LAW" o CONJUNCT2)))) THEN
  MP_TAC(ISPECL
   [pl;
    `\W. curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) W u`]
   X0NQ_FRAG_OF_FUNCTION) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN vd' STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN (mk_eq(x7_D,vd')) SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_EQ_ON THEN EXISTS_TAC pl THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "LAW" (MP_TAC o SPEC (mk_var("c",type_of x7b_W))) THEN
  ASM_REWRITE_TAC[]);;

(* The first reduction of the image of a place W under the Atkin-Lehner      *)
(* automorphism is the second reduction of W, for any map sp: a function x   *)
(* of level N lies in the image of W iff x(T^q) lies in W, the automorphism  *)
(* being injective and mapping x(T^q) to x                                   *)
(* (X0NQ_ATKIN_LEHNER_BAR_HECKE_BETA_BAR); so the two restrictions of level  *)
(* N are the same set.                                                       *)
let X0NQ_REDUCE_FST_ATKIN_LEHNER_IMAGE = prove
 (`!(k0:B ring) (hq:real->B) N q
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> place_spec_reduce_fst k0 hq N q sp
              (IMAGE (atkin_lehner_bar k0 hq N q) W) =
            place_spec_reduce_snd k0 hq N q sp W`,
  let qx = `laurent_qexpand (k0:B ring) q x` in
  let vw = mk_var("w",x7b_sb_ty) in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[place_spec_reduce_fst; place_spec_reduce_snd] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; hecke_alpha_bar; hecke_beta_bar] THEN
  X_GEN_TAC x7b_vx THEN
  ASM_CASES_TAC
   `x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_vx]
    X0NQ_ATKIN_LEHNER_BAR_HECKE_BETA_BAR) THEN
  ASM_REWRITE_TAC[hecke_beta_bar] THEN DISCH_TAC THEN
  EQ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN vw
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    SUBGOAL_THEN (mk_eq(qx,vw)) (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
      X0NQ_ATKIN_LEHNER_BAR_RING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism] o el 2 o CONJUNCTS) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_vx]
      HECKE_BETA_BAR_IN) THEN
    FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o MATCH_MP CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; GSYM modular_function_field_bar;
                 hecke_beta_bar; SUBSET];
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC qx THEN
    ASM_REWRITE_TAC[]]);;

(* The Atkin-Lehner automorphism on a place W of level N q and on functions  *)
(* x of the field: the order of the image of x at the image of W is the      *)
(* order of x at W; the image of x lies in the image of W iff x lies in W;   *)
(* the automorphism commutes with subtracting a constant, and the image of x *)
(* is a constant iff x is that constant.                                     *)
let X0NQ_ATKIN_LEHNER_BAR_PLACE = prove
 (`!(k0:B ring) (hq:real->B) N q W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> (!x. x IN ring_carrier(modular_function_field_bar k0 hq (N * q))
                 ==> curve_ord (modular_function_field_bar k0 hq (N * q))
                       (IMAGE (atkin_lehner_bar k0 hq N q) W)
                       (atkin_lehner_bar k0 hq N q x) =
                     curve_ord (modular_function_field_bar k0 hq (N * q))
                               W x) /\
            (!x. x IN ring_carrier(modular_function_field_bar k0 hq (N * q))
                 ==> (atkin_lehner_bar k0 hq N q x IN
                      IMAGE (atkin_lehner_bar k0 hq N q) W <=>
                      x IN W)) /\
            (!x c. x IN ring_carrier
                         (modular_function_field_bar k0 hq (N * q)) /\
                   c IN ring_carrier k0
                   ==> ring_sub (modular_function_field_bar k0 hq (N * q))
                                x (laurent_const k0 c) IN
                       ring_carrier
                        (modular_function_field_bar k0 hq (N * q)) /\
                       ring_sub (modular_function_field_bar k0 hq (N * q))
                         (atkin_lehner_bar k0 hq N q x) (laurent_const k0 c) =
                       atkin_lehner_bar k0 hq N q
                        (ring_sub (modular_function_field_bar k0 hq (N * q))
                                  x (laurent_const k0 c))) /\
            (!x c. x IN ring_carrier
                         (modular_function_field_bar k0 hq (N * q)) /\
                   c IN ring_carrier k0
                   ==> (atkin_lehner_bar k0 hq N q x = laurent_const k0 c <=>
                        x = laurent_const k0 c))`,
  let lv = `modular_function_field_bar (k0:B ring) hq (N * q)`
  and al = `atkin_lehner_bar (k0:B ring) hq N q` in
  let vw = mk_var("w",x7b_sb_ty) in
  let c_in = `(c:B) IN ring_carrier k0` in
  let inj = USE_THEN "AM" (MATCH_MP_TAC o CONJUNCT2 o
              GEN_REWRITE_RULE I [ring_monomorphism]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS(GEN_REWRITE_RULE I [IN_GALOIS_GROUP]
                 (CONJUNCT1 th))))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "AH" (el 1 ths) THEN LABEL_TAC "AM" (el 2 ths) THEN
    LABEL_TAC "AC" (el 3 ths)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "HC" (CONJUNCT1(REWRITE_RULE
    [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
    (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)))) THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "WL" (REWRITE_RULE[SUBSET]
    (el 3 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th))))) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC x7b_vx THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`; al; x7b_W;
                   x7b_vx] CURVE_ORD_IMAGE) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC x7b_vx THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN vw
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
      SUBGOAL_THEN (mk_eq(x7b_vx,vw)) (fun th -> ASM_REWRITE_TAC[th]) THEN
      inj THEN ASM_REWRITE_TAC[] THEN USE_THEN "WL" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN EXISTS_TAC x7b_vx THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [x7b_vx; `c:B`] THEN STRIP_TAC THEN
    USE_THEN "HC" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME c_in))) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    USE_THEN "AH" (fun hom ->
      MP_TAC(SPECL [x7b_vx; `laurent_const (k0:B ring) c`]
        (MATCH_MP RING_HOMOMORPHISM_SUB hom))) THEN
    USE_THEN "AC" (fun th -> ASM_SIMP_TAC[th]);
    MAP_EVERY X_GEN_TAC [x7b_vx; `c:B`] THEN STRIP_TAC THEN
    USE_THEN "HC" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME c_in))) THEN
    EQ_TAC THENL
     [DISCH_TAC THEN inj THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "AC" (fun th -> ASM_SIMP_TAC[th]);
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "AC" (fun th -> ASM_SIMP_TAC[th])]]);;

(* The sides under the Atkin-Lehner automorphism: the image of a place W is  *)
(* on the infinity side iff W is on the zero side. It exchanges j and        *)
(* j(q^q), hence the parameters j / j(q^q)^q at zero and j(q^q) / j^q at     *)
(* infinity; it fixes the constants; orders and membership at the image of   *)
(* W are those at W (X0NQ_ATKIN_LEHNER_BAR_PLACE).                           *)
let X0NQ_INFTY_SIDE_ATKIN_LEHNER_IMAGE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N) /\ v SUBSET ring_carrier k0 /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> (prolong_tuple_is_infty_side k k0 hq N q v red
               (IMAGE (atkin_lehner_bar k0 hq N q) W) <=>
             prolong_tuple_is_zero_side k k0 hq N q v red W)`,
  let lv = `modular_function_field_bar (k0:B ring) hq (N * q)`
  and al = `atkin_lehner_bar (k0:B ring) hq N q`
  and j0 = `modular_jq (k0:B ring)` in
  let q0 = mk_comb(`laurent_qexpand (k0:B ring) q`,j0) in
  let tz =
   `ring_div (modular_function_field_bar (k0:B ring) hq (N * q))
      (modular_jq k0)
      (ring_pow (modular_function_field_bar k0 hq (N * q))
         (laurent_qexpand k0 q (modular_jq k0)) q)`
  and ti =
   `ring_div (modular_function_field_bar (k0:B ring) hq (N * q))
      (laurent_qexpand k0 q (modular_jq k0))
      (ring_pow (modular_function_field_bar k0 hq (N * q))
         (modular_jq k0) q)` in
  let in_k0 (s:string) =
    SUBGOAL_THEN (mk_icomb(mk_icomb(`(IN):Z->(Z->bool)->bool`,
                    mk_var(s,`:B`)),`ring_carrier (k0:B ring)`))
    ASSUME_TAC THENL
     [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier k0` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "AH" (el 1 ths)) THEN
  SUBGOAL_THEN
   `modular_jbar (k0:B ring) hq = modular_jq k0 /\
    modular_jnbar k0 hq q = laurent_qexpand k0 q (modular_jq k0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_JBAR; MODULAR_JNBAR] THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; MODULAR_JQ_COEFFMAP_QEXPAND;
                 FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k0:B ring) IN
    ring_carrier(modular_function_field_bar k0 hq N)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
      MODULAR_JBAR_IN_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[GSYM modular_function_field_bar];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; j0]
    X0NQ_ATKIN_LEHNER_BAR_HECKE_BETA_BAR) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; j0]
    X0NQ_ATKIN_LEHNER_BAR_LEVEL) THEN
  ASM_REWRITE_TAC[hecke_beta_bar] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   (mk_conj(mk_icomb(mk_icomb(`(IN):Z->(Z->bool)->bool`,j0),
              mk_comb(`ring_carrier:(((1->num)->B)#((1->num)->B)->bool)ring
                        ->(((1->num)->B)#((1->num)->B)->bool)->bool`,lv)),
            mk_icomb(mk_icomb(`(IN):Z->(Z->bool)->bool`,q0),
              mk_comb(`ring_carrier:(((1->num)->B)#((1->num)->B)->bool)ring
                        ->(((1->num)->B)#((1->num)->B)->bool)->bool`,lv))))
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; j0]
      HECKE_BETA_BAR_IN) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      MODULAR_JBAR_IN_BASE_CHANGE) THEN
    ASM_SIMP_TAC[GSYM modular_function_field_bar; hecke_beta_bar];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_conj(mk_icomb(mk_icomb(`(IN):Z->(Z->bool)->bool`,tz),
              mk_comb(`ring_carrier:(((1->num)->B)#((1->num)->B)->bool)ring
                        ->(((1->num)->B)#((1->num)->B)->bool)->bool`,lv)),
            mk_eq(mk_comb(al,tz),ti)))
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "TT")) THENL
   [ASM_SIMP_TAC[RING_DIV; RING_POW] THEN
    USE_THEN "AH" (fun hom ->
      MP_TAC(SPECL [q0; `q:num`] (MATCH_MP RING_HOMOMORPHISM_POW hom)) THEN
      MP_TAC(ISPECL [lv; lv; al] FIELD_HOMOMORPHISM_DIV)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [j0; mk_comb(mk_comb(mk_comb(
        `ring_pow:(((1->num)->B)#((1->num)->B)->bool)ring
           ->(((1->num)->B)#((1->num)->B)->bool)->num
           ->(((1->num)->B)#((1->num)->B)->bool)`,lv),q0),`q:num`)]) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_W]
    X0NQ_ATKIN_LEHNER_BAR_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun pl ->
    let t = CONJUNCTS pl in
    REWRITE_TAC[PROLONG_TUPLE_IS_INFTY_SIDE; PROLONG_TUPLE_IS_ZERO_SIDE;
                PROLONG_TUPLE_IS_CUSPIDAL; PROLONG_TUPLE_IS_CUSPIDAL_SND;
                PROLONG_TUPLE_T_INFTY; PROLONG_TUPLE_T_ZERO] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "TT" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(TAUT
     `(a <=> a') /\ (b <=> b') ==> (a /\ b <=> a' /\ b')`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[]
       `(!a:B. P a ==> (Q a <=> R a))
        ==> ((!a. P a ==> Q a) <=> (!a. P a ==> R a))`) THEN
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN in_k0 "a" THEN
      MP_TAC(SPECL [q0; `a:B`] (el 2 t)) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      ASM_SIMP_TAC[el 0 t];
      MATCH_MP_TAC(MESON[]
       `(!t:B. P t ==> (Q t <=> R t))
        ==> ((?t. P t /\ Q t) <=> (?t. P t /\ R t))`) THEN
      X_GEN_TAC `t0:B` THEN DISCH_TAC THEN in_k0 "t0" THEN
      MP_TAC(SPECL [tz; `t0:B`] (el 2 t)) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      ASM_SIMP_TAC[el 0 t; el 1 t; el 3 t]]));;

(* THE LAW OF THE PARTNER ON THE ZERO SIDE, AS A SUM: for a place c of the   *)
(* zero side, the orders of u' = q^12 / u at the places of the zero side     *)
(* with the second reduction of c add up to the order of the second residue  *)
(* of u' at that reduction. The Atkin-Lehner automorphism maps the places of *)
(* the zero side with second reduction y one to one onto the places of the   *)
(* infinity side with first reduction y (X0NQ_INFTY_SIDE_ATKIN_LEHNER_IMAGE  *)
(* and X0NQ_REDUCE_FST_ATKIN_LEHNER_IMAGE); it maps u' to u, so              *)
(* the order of u at the image of W is the order of u' at W; and the second  *)
(* residue of u' is the first residue of u: the law is the law of u on the   *)
(* infinity side.                                                            *)
let X0NQ_MODULAR_UNIT_CUSP_LAW_ZERO = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws u u' c.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        u' = ring_mul (modular_function_field_bar k0 hq (N * q))
              (laurent_const k0 (hq(&q pow 12)))
              (ring_inv (modular_function_field_bar k0 hq (N * q)) u) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) c /\
        prolong_tuple_is_zero_side k k0 hq N q v red c
        ==> isum {W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                      prolong_tuple_is_zero_side k k0 hq N q v red W /\
                      place_spec_reduce_snd k0 hq N q sp W =
                      place_spec_reduce_snd k0 hq N q sp c /\
                      ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                  W u' = &0)}
                 (\W. curve_ord (modular_function_field_bar k0 hq (N * q))
                                W u') =
            curve_ord (x0_function_field k N)
                      (place_spec_reduce_snd k0 hq N q sp c) (iota(r2 u'))`,
  let lv = `modular_function_field_bar (k0:B ring) hq (N * q)`
  and al = `atkin_lehner_bar (k0:B ring) hq N q` in
  let ial = mk_icomb(`inverse:(Z->Z)->(Z->Z)`,al) in
  let wty = type_of x7b_W in
  let im f s = mk_icomb(mk_icomb(`IMAGE:(Y->Z)->(Y->bool)->(Z->bool)`,f),s) in
  let vc = mk_var("c",wty) and vv = mk_var("V",wty)
  and vw0 = mk_var("W0",wty) in
  let s0 =
   `{W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         prolong_tuple_is_zero_side (k:A ring) k0 hq N q v red W /\
         place_spec_reduce_snd k0 hq N q sp W =
         (place_spec_reduce_snd k0 hq N q sp c:
          (((1->num)->A)#((1->num)->A)->bool)->bool) /\
         ~(curve_ord (modular_function_field_bar k0 hq (N * q)) W u' = &0)}`
  and s1 =
   `{W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W /\
         prolong_tuple_is_infty_side (k:A ring) k0 hq N q v red W /\
         place_spec_reduce_fst k0 hq N q sp W =
         (place_spec_reduce_snd k0 hq N q sp c:
          (((1->num)->A)#((1->num)->A)->bool)->bool) /\
         ~(curve_ord (modular_function_field_bar k0 hq (N * q)) W u = &0)}` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SET")
   (CONJUNCTS_THEN2 (LABEL_TAC "EU")
     (CONJUNCTS_THEN2 (LABEL_TAC "EV") STRIP_ASSUME_TAC))) THEN
  USE_THEN "SET" (fun s -> USE_THEN "EU" (fun eu -> USE_THEN "EV" (fun ev ->
    let b = CONJUNCTS(MATCH_MP X0NQ_MODULAR_UNIT_BASICS
              (CONJ s (CONJ eu ev))) in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i b) [0;2;4;11;12])))) THEN
  REMOVE_THEN "EU" (ASSUME_TAC o SYM) THEN REMOVE_THEN "EV" (K ALL_TAC) THEN
  USE_THEN "SET" x7c_setting_tac THEN
  x7c_use (ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS)
   (fun th -> let g = CONJUNCT1 th in
      let gi = MATCH_MP GALOIS_GROUP_INVERSE g in
      let c1 = CONJUNCTS(GEN_REWRITE_RULE I [IN_GALOIS_GROUP] g)
      and c2 = CONJUNCTS(GEN_REWRITE_RULE I [IN_GALOIS_GROUP] gi) in
      LABEL_TAC "PERM" (MATCH_MP PERMUTES_INVERSES (el 0 c1)) THEN
      LABEL_TAC "AUT" (el 1 c1) THEN LABEL_TAC "FIX" (el 2 c1) THEN
      LABEL_TAC "IAUT" (el 1 c2) THEN LABEL_TAC "IFIX" (el 2 c2)) THEN
  SUBGOAL_THEN
   (mk_conj(mk_forall(vv,mk_eq(im al (im ial vv),vv)),
            mk_forall(vv,mk_eq(im ial (im al vv),vv))))
  (CONJUNCTS_THEN2 (LABEL_TAC "II") (LABEL_TAC "II2")) THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    USE_THEN "PERM" (fun th -> REWRITE_TAC[th; IMAGE_ID]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_conj
     [mk_forall(x7b_W,mk_imp(
        `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W`,
        subst [im al x7b_W,x7b_W]
        `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W`));
      mk_forall(x7b_W,mk_imp(
        `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W`,
        subst [im ial x7b_W,x7b_W]
        `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W`))])
  (CONJUNCTS_THEN2 (LABEL_TAC "PI1") (LABEL_TAC "PI2")) THENL
   [CONJ_TAC THEN X_GEN_TAC x7b_W THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:B->B` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!W. curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W
         ==> (prolong_tuple_is_infty_side (k:A ring) k0 hq N q v red
               (IMAGE (atkin_lehner_bar k0 hq N q) W) <=>
              prolong_tuple_is_zero_side k k0 hq N q v red W)) /\
    (!W. curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W
         ==> place_spec_reduce_fst k0 hq N q sp
               (IMAGE (atkin_lehner_bar k0 hq N q) W) =
             (place_spec_reduce_snd k0 hq N q sp W:
              (((1->num)->A)#((1->num)->A)->bool)->bool)) /\
    (!W. curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                     (laurent_const k0) W
         ==> curve_ord (modular_function_field_bar k0 hq (N * q))
               (IMAGE (atkin_lehner_bar k0 hq N q) W) u =
             curve_ord (modular_function_field_bar k0 hq (N * q)) W u')`
  (CONJUNCTS_THEN2 (LABEL_TAC "F22")
    (CONJUNCTS_THEN2 (LABEL_TAC "F13") (LABEL_TAC "OT"))) THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC x7b_W THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                     `v:B->bool`; `red:B->A`; x7b_W]
        X0NQ_INFTY_SIDE_ATKIN_LEHNER_IMAGE) THEN
      ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET];
      MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_vsp;
                     x7b_W] X0NQ_REDUCE_FST_ATKIN_LEHNER_IMAGE) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`; al;
                     x7b_W; x7c_vu'] CURVE_ORD_IMAGE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_conj
     [subst [im al vc,x7b_W]
       `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W`;
      subst [im al vc,x7b_W]
       `prolong_tuple_is_infty_side (k:A ring) (k0:B ring) hq N q v red W`;
      subst [im al vc,x7b_W; vc,vv]
       `place_spec_reduce_fst (k0:B ring) hq N q sp W =
        (place_spec_reduce_snd k0 hq N q sp V:
         (((1->num)->A)#((1->num)->A)->bool)->bool)`])
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  x7c_use (x7c_spec_last (im al vc) X0NQ_MODULAR_UNIT_CUSP_LAW_INFTY)
    MP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN (mk_eq(s1,im (mk_icomb(`IMAGE:(Y->Z)->(Y->bool)->(Z->bool)`,al))
                            s0))
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC vv THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC (im ial vv) THEN
      ABBREV_TAC (mk_eq(vw0,im ial vv)) THEN
      SUBGOAL_THEN (mk_eq(im al vw0,vv)) ASSUME_TAC THENL
       [EXPAND_TAC "W0" THEN USE_THEN "II" (fun th -> REWRITE_TAC[th]);
        ALL_TAC] THEN
      SUBGOAL_THEN
       (subst [vw0,x7b_W]
         `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W`)
      ASSUME_TAC THENL
       [EXPAND_TAC "W0" THEN USE_THEN "PI2" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "F22" (MP_TAC o SPEC vw0) THEN
      REMOVE_THEN "F13" (MP_TAC o SPEC vw0) THEN
      REMOVE_THEN "OT" (MP_TAC o SPEC vw0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN x7b_W
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      USE_THEN "PI1" (fun p1 -> USE_THEN "F22" (fun f22 ->
        USE_THEN "F13" (fun f13 -> USE_THEN "OT" (fun ot ->
          ASM_SIMP_TAC[p1; f22; f13; ot]))))];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [mk_icomb(`IMAGE:(Y->Z)->(Y->bool)->(Z->bool)`,al);
    `\W. curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) W u`;
    s0] ISUM_IMAGE) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [x7b_W; vv] THEN
    DISCH_THEN(MP_TAC o
      AP_TERM (mk_icomb(`IMAGE:(Y->Z)->(Y->bool)->(Z->bool)`,ial)) o
      last o CONJUNCTS) THEN
    USE_THEN "II2" (fun th -> REWRITE_TAC[th]);
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  REPEAT STRIP_TAC THEN USE_THEN "OT" (fun ot -> ASM_SIMP_TAC[ot]));;

(* ========================================================================= *)
(* THE DEGREE LAWS OVER A CUSP FIXED BY THE SQUARE OF FROBENIUS.             *)
(* ========================================================================= *)

(* The facts on the modular unit u and its partner u' that the two theorems  *)
(* below share, as assumptions: u in w1 with residue not zero, u' in w2 with *)
(* second residue the first residue of u, the two compensations, the         *)
(* finiteness of zeros and poles; the names u, u' are introduced for the     *)
(* series and for q^12 / u.                                                  *)
let x7c_cusp_unit_tac : tactic =
  ABBREV_TAC
   `u = laurent_coeffmap (rational_field,k0:B ring) hq
          (modular_unit_series q)` THEN
  ABBREV_TAC
   `u' = ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
           (laurent_const k0 (hq(&q pow 12)))
           (ring_inv (modular_function_field_bar k0 hq (N * q)) u)` THEN
  x7c_find_abbrev x7c_vu (fun eu -> x7c_find_abbrev x7c_vu' (fun ev ->
    USE_THEN "SET" (fun set ->
      let hyp = CONJ set (CONJ (SYM eu) (SYM ev)) in
      let b = CONJUNCTS(MATCH_MP X0NQ_MODULAR_UNIT_BASICS hyp)
      and c = CONJUNCTS(REWRITE_RULE[o_THM]
                (MATCH_MP X0NQ_MODULAR_UNIT_COMPENSATION hyp))
      and kk = CONJUNCTS(REWRITE_RULE[o_THM]
                (MATCH_MP X0NQ_FULL_CHARTS_IOTA_KERNEL set))
      and bb = CONJUNCTS(MATCH_MP X0NQ_FULL_CHARTS_BASICS set) in
      MAP_EVERY ASSUME_TAC (map (fun i -> el i b) [5;6;11;12]) THEN
      MAP_EVERY ASSUME_TAC c THEN ASSUME_TAC(el 2 bb) THEN
      LABEL_TAC "K1" (el 0 kk)))) THEN
  USE_THEN "SET" x7c_setting_tac THEN
  SUBGOAL_THEN
   (mk_neg(mk_eq(mk_comb(x7b_viota,mk_comb(x7b_vr1,x7c_vu)),
                 `ring_0(x0_function_field (k:A ring) N)`)))
  ASSUME_TAC THENL
   [REMOVE_THEN "K1" (MP_TAC o SPEC x7c_vu) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* THE WITNESSES OF X0NQ_FULL_CHARTS_CUSP_FST: at a place y of the residue   *)
(* curve that is not affine, fixed by the square of Frobenius and not in Ws, *)
(* a place c of the infinity side over y (the theorem on the sides over a    *)
(* cusp) and the modular unit u, with its law on the infinity side.          *)
let X0NQ_FULL_CHARTS_CUSP_FST_WITNESSES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws y.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N y) = y /\
        ~(is_affine_geom_place k N y) /\ ~(y IN Ws)
        ==> ?c u.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
             ==> FINITE {W | curve_place
                               (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) W /\
                             ~(curve_ord
                                (modular_function_field_bar k0 hq (N * q))
                                W f = &0)}) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N y) = y /\
        ~(is_affine_geom_place k N y) /\ ~(y IN Ws) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) c /\
        prolong_tuple_is_infty_side k k0 hq N q v red c /\
        place_spec_reduce_fst k0 hq N q sp c = y /\
        u IN w1 /\ ~((iota o r1) u = ring_0(x0_function_field k N)) /\
        isum {W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                      prolong_tuple_is_infty_side k k0 hq N q v red W /\
                      place_spec_reduce_fst k0 hq N q sp W = y /\
                      ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                  W u = &0)}
             (\W. curve_ord (modular_function_field_bar k0 hq (N * q))
                            W u) =
        curve_ord (x0_function_field k N) y ((iota o r1) u) /\
        (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
             ==> ?n j.
                  ~(n = 0) /\
                  ring_mul (modular_function_field_bar k0 hq (N * q))
                   (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                   (group_zpow
                     (unit_group(modular_function_field_bar k0 hq (N * q)))
                     u j) IN w2 /\
                  ~((iota o r2)
                     (ring_mul (modular_function_field_bar k0 hq (N * q))
                      (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                      (group_zpow
                        (unit_group(modular_function_field_bar k0 hq (N * q)))
                        u j)) =
                    ring_0(x0_function_field k N)))`,
  let vc = mk_var("c",type_of x7b_W) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SET") STRIP_ASSUME_TAC) THEN
  x7c_cusp_unit_tac THEN
  x7c_use (x7c_spec_last x7b_vy X0NQ_SIDES_OVER_A_CUSP)
   (X_CHOOSE_THEN vc STRIP_ASSUME_TAC o CONJUNCT1) THEN
  x7c_use (SPEC_ALL X0NQ_MODULAR_UNIT_CUSP_LAW_INFTY) MP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [vc; x7c_vu] THEN
  REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[]);;

(* THE DEGREE LAW OF THE FIRST CHART OVER A CUSP y FIXED BY THE SQUARE OF    *)
(* FROBENIUS AND NOT IN Ws, on the new fibre over y.                         *)
let X0NQ_FULL_CHARTS_CUSP_FST_LAWS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws y.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N y) = y /\
        ~(is_affine_geom_place k N y) /\ ~(y IN Ws)
        ==> !f. f IN w1 /\ ~((iota o r1) f = ring_0(x0_function_field k N))
                ==> isum
                     {W | W IN x0nq_fixed_dom_fst k k0 hq N q v red sp
                                Ws /\
                          place_spec_reduce_fst k0 hq N q sp W = y /\
                          ~(curve_ord
                             (modular_function_field_bar k0 hq (N * q))
                             W f = &0)}
                     (\W. curve_ord
                           (modular_function_field_bar k0 hq (N * q))
                           W f) =
                    curve_ord (x0_function_field k N) y ((iota o r1) f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP X0NQ_FULL_CHARTS_CUSP_FST_WITNESSES) THEN
  DISCH_THEN(X_CHOOSE_THEN (mk_var("c",type_of x7b_W))
   (X_CHOOSE_THEN x7c_vu
     (ACCEPT_TAC o MATCH_MP X0NQ_FULL_CHARTS_CUSP_FST))));;

(* THE WITNESSES OF X0NQ_FULL_CHARTS_CUSP_SND: a place c of the zero side    *)
(* over y and the partner u' = q^12 / u of the modular unit, with its law on *)
(* the zero side.                                                            *)
let X0NQ_FULL_CHARTS_CUSP_SND_WITNESSES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws y.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N y) = y /\
        ~(is_affine_geom_place k N y) /\ ~(y IN Ws)
        ==> ?c u.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
             ==> FINITE {W | curve_place
                               (k0,modular_function_field_bar k0 hq (N * q))
                               (laurent_const k0) W /\
                             ~(curve_ord
                                (modular_function_field_bar k0 hq (N * q))
                                W f = &0)}) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N y) = y /\
        ~(is_affine_geom_place k N y) /\ ~(y IN Ws) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) c /\
        prolong_tuple_is_zero_side k k0 hq N q v red c /\
        place_spec_reduce_snd k0 hq N q sp c = y /\
        u IN w2 /\ ~((iota o r2) u = ring_0(x0_function_field k N)) /\
        isum {W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
                      prolong_tuple_is_zero_side k k0 hq N q v red W /\
                      place_spec_reduce_snd k0 hq N q sp W = y /\
                      ~(curve_ord (modular_function_field_bar k0 hq (N * q))
                                  W u = &0)}
             (\W. curve_ord (modular_function_field_bar k0 hq (N * q))
                            W u) =
        curve_ord (x0_function_field k N) y ((iota o r2) u) /\
        (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
             ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
             ==> ?n j.
                  ~(n = 0) /\
                  ring_mul (modular_function_field_bar k0 hq (N * q))
                   (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                   (group_zpow
                     (unit_group(modular_function_field_bar k0 hq (N * q)))
                     u j) IN w1 /\
                  ~((iota o r1)
                     (ring_mul (modular_function_field_bar k0 hq (N * q))
                      (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                      (group_zpow
                        (unit_group(modular_function_field_bar k0 hq (N * q)))
                        u j)) =
                    ring_0(x0_function_field k N)))`,
  let vc = mk_var("c",type_of x7b_W) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SET") STRIP_ASSUME_TAC) THEN
  x7c_cusp_unit_tac THEN
  x7c_use (x7c_spec_last x7b_vy X0NQ_SIDES_OVER_A_CUSP)
   (X_CHOOSE_THEN vc STRIP_ASSUME_TAC o CONJUNCT2) THEN
  x7c_use (SPEC_ALL X0NQ_MODULAR_UNIT_CUSP_LAW_ZERO) MP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [vc; x7c_vu'] THEN
  REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[]);;

(* THE DEGREE LAW OF THE SECOND CHART OVER A CUSP y FIXED BY THE SQUARE OF   *)
(* FROBENIUS AND NOT IN Ws, on the new fibre over y.                         *)
let X0NQ_FULL_CHARTS_CUSP_SND_LAWS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws y.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N y) = y /\
        ~(is_affine_geom_place k N y) /\ ~(y IN Ws)
        ==> !f. f IN w2 /\ ~((iota o r2) f = ring_0(x0_function_field k N))
                ==> isum
                     {W | W IN x0nq_fixed_dom_snd k k0 hq N q v red sp
                                Ws /\
                          place_spec_reduce_snd k0 hq N q sp W = y /\
                          ~(curve_ord
                             (modular_function_field_bar k0 hq (N * q))
                             W f = &0)}
                     (\W. curve_ord
                           (modular_function_field_bar k0 hq (N * q))
                           W f) =
                    curve_ord (x0_function_field k N) y ((iota o r2) f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP X0NQ_FULL_CHARTS_CUSP_SND_WITNESSES) THEN
  DISCH_THEN(X_CHOOSE_THEN (mk_var("c",type_of x7b_W))
   (X_CHOOSE_THEN x7c_vu
     (ACCEPT_TAC o MATCH_MP X0NQ_FULL_CHARTS_CUSP_SND))));;

(* ========================================================================= *)
(* THE CHARTS OF X_0(N q) ON ALL PLACES.                                     *)
(* ========================================================================= *)

(* THE FULL CHARTS WITH THE DOMAINS WRITTEN OUT: in the setting (a prime q   *)
(* not dividing N, a valuation ring v over q, a prolongation tuple that is a *)
(* model with its laws) the two charts have the supersingular places Ws as   *)
(* their only nodes; their domains are the places of strict kind with the    *)
(* places over the points fixed by the square of Frobenius, divided between  *)
(* the two charts by the value of the modular unit (over an affine point) or *)
(* by the side (over a cusp); every place of the residue curve outside Ws    *)
(* has a disc in each chart; every place of level N q lies in exactly one    *)
(* domain or reduces into Ws. From the degree laws over the single fixed     *)
(* places (X0NQ_FULL_CHARTS_AFFINE_LAWS, X0NQ_FULL_CHARTS_CUSP_FST_LAWS,     *)
(* X0NQ_FULL_CHARTS_CUSP_SND_LAWS) by                                        *)
(* X0NQ_FULL_CHARTS_EXPLICIT_OF_FIBRE_LAWS.                                  *)
let X0NQ_FULL_CHARTS_EXPLICIT = prove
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
        hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
        N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
        /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
        ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
        k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
        red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        algebraically_closed_field k /\ ~(q divides N) /\ IMAGE red v =
        ring_carrier k /\
    FINITE Ws /\ (!w. w IN Ws <=> w IN ss_places q N k) /\
        prolong_tuple_is_model k k0 hq q N v red sp kr
        (redbar,iota,(w1,r1),(w2,r2)) /\ prolong_tuple_regularity_law k k0
        hq q N sp kr (redbar,iota,(w1,r1),(w2,r2)) Ws /\
        prolong_tuple_node_value_law k k0 hq q N sp kr
        (redbar,iota,(w1,r1),(w2,r2)) Ws /\ prolong_tuple_order_law_fixed k
        k0 hq q N sp kr (redbar,iota,(w1,r1),(w2,r2))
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
  GEN_REWRITE_TAC LAND_CONV [GSYM x0nq_full_charts_setting] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_FULL_CHARTS_EXPLICIT_OF_FIBRE_LAWS) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC x7b_vy THEN
  STRIP_TAC THENL
   [MP_TAC(SPEC_ALL X0NQ_FULL_CHARTS_AFFINE_LAWS);
    MP_TAC(SPEC_ALL X0NQ_FULL_CHARTS_CUSP_FST_LAWS);
    MP_TAC(SPEC_ALL X0NQ_FULL_CHARTS_CUSP_SND_LAWS)] THEN
  ASM_REWRITE_TAC[]);;


type_invention_error := mg_x0model_cusps_saved_tie;;
the_interface := mg_x0model_cusps_saved_interface;;
