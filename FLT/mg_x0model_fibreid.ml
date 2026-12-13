(* ========================================================================= *)
(* The fibre identity of a place map of X_0(N) that reduces divisors, at     *)
(* the places of X_0(N q), for a prime q not dividing N.                     *)
(*                                                                           *)
(* Notation of FLT/mg_x0model_fibrepoly.ml: LN, L the function fields of     *)
(* X_0(N), X_0(N q) over k0, FB that of X_0(N) over the residue field k of   *)
(* characteristic q; alpha the inclusion of LN in L, beta the substitution   *)
(* of T^q; sp a map of the places of LN to the places of FB that reduces     *)
(* divisors; F the Frobenius map on the places of FB. The finite chart is    *)
(* the set of the functions of LN that are integral over v[j], the chart at  *)
(* infinity the set of those integral over v[1/j]; both lie in the Gauss     *)
(* ring, and its reduction map takes them into FB.                           *)
(*                                                                           *)
(* For a place u of LN, a place u2 of FB with F u2 = sp u, a chart function  *)
(* b of the kind of u with image p in FB, and g in k:                        *)
(*                                                                           *)
(*   the product over the places W of L over u along beta of                 *)
(*     (g - p(sp (W restricted along alpha)))^(ramification index of W)      *)
(*   = (g - p(u2))^q (g - p(F (sp u))),                                      *)
(*                                                                           *)
(* and p lies in u2, in F (sp u) and in all the sp (W restricted along       *)
(* alpha). X0NQ_FIBRE_POLY_IDENTITY_FIN is this for the finite chart at a    *)
(* place where j has a value in the valuation ring v, _INF for the chart at  *)
(* infinity at the other places, _CHART both in one statement.               *)
(*                                                                           *)
(* The proof: X0NQ_FIBRE_REDUCED_NORM at the function c - b, c a constant    *)
(* of v with residue g. Its left side is the value at sp u of                *)
(* (g^q - Fr p) (g - p(T^q)), Fr the q-th power on coefficients; at g = 0    *)
(* and g = 1 this shows that Fr p and p(T^q) lie in sp u (a valuation ring   *)
(* that holds x y and (1 - x) (1 - y) holds x and y), so p lies in u2 and    *)
(* in F (sp u), and the values of Fr p and p(T^q) at sp u are p(u2)^q and    *)
(* p(F (sp u)). The kind of a place (j has a value in v, or not) is read     *)
(* off its image under sp (X0NQ_SPPLACE_KIND) and is the same for the two    *)
(* restrictions of a place of L (X0NQ_FIBRE_KIND).                           *)
(* ========================================================================= *)

let mg_x0model_fibreid_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_fibrepoly.ml";;
prioritize_num();;
prioritize_int();;
prioritize_real();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_x0model_d2base.ml";;
type_invention_error := false;;
needs "FLT/mg_x0n_reduction.ml";;
type_invention_error := true;;

let mg_x0model_fibreid_saved_interface = !the_interface;;
prioritize_num();;

(* The two charts with the reduction map of the Gauss ring, the variables of *)
(* the statements, and the types of the places.                              *)
let x0nqd_charts =
  [`x0n_chart_fin (k0:B ring) (hq:real->B) N v`;
   `x0n_chart_inf (k0:B ring) (hq:real->B) N v`];;
let x0nqd_red = `modular_red_loc_hom (k0:B ring,k:A ring) v red N`;;
let x0nqd_spp =
 `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool)`;;
let x0nqd_ctx_vars =
  [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
   `red:B->A`; x0nqd_spp];;

(* The clauses of the charts of the Gauss ring (X0N_GAUSS_CHARTS) as a list, *)
(* in a goal that has the hypotheses of the statements below and the facts   *)
(* of X0NQ_RESIDUE_FACTS among its assumptions (the maximal ideal is the set *)
(* of the nonunits of v).                                                    *)
let X0NQD_GAUSS_CHARTS_THEN (ttac:thm list->tactic) =
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `{x:B | x IN v /\ (x = ring_0 k0 \/ ~(ring_inv k0 x IN v))}`;
    `red:B->A`; x0nqd_spp] X0N_GAUSS_CHARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ttac o CONJUNCTS);;

(* ------------------------------------------------------------------------- *)
(* The kind of a place U of LN is read off its image: j has a value in v at  *)
(* U exactly when j lies in sp U.                                            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SPPLACE_KIND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp U.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\
        ~(q divides N) /\
        ~(N = 0) /\ valuation_subring k0 v /\ prime q /\ field k /\
        ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        IMAGE red v = ring_carrier k /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) U
        ==> ((?a. a IN v /\
                  &0 < curve_ord (modular_function_field_bar k0 hq N) U
                         (ring_sub (modular_function_field_bar k0 hq N)
                            (modular_jbar k0 hq) (laurent_const k0 a))) <=>
             modular_jq k IN sp U)`,
  let uv = `U:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `v:B->bool`; `q:num`; `red:B->A`]
    X0NQ_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X0NQD_GAUSS_CHARTS_THEN(fun l -> MP_TAC(SPEC uv (el 8 l))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* For a place W of L over a place U of LN along beta, with sp U = sp u:     *)
(* the restriction of W along alpha is a place of LN of the kind of u.       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIBRE_KIND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp u U W.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\
        ~(q divides N) /\
        ~(N = 0) /\ valuation_subring k0 v /\ prime q /\ field k /\
        ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        IMAGE red v = ring_carrier k /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) u /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) U /\
        sp U = sp u /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
             hecke_beta_bar k0 N q x IN W} = U
        ==> curve_place (k0,modular_function_field_bar k0 hq N)
                        (laurent_const k0)
              {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                   hecke_alpha_bar k0 N q x IN W} /\
            ((?a. a IN v /\
                  &0 < curve_ord (modular_function_field_bar k0 hq N)
                         {x | x IN ring_carrier
                                    (modular_function_field_bar k0 hq N) /\
                              hecke_alpha_bar k0 N q x IN W}
                         (ring_sub (modular_function_field_bar k0 hq N)
                            (modular_jbar k0 hq) (laurent_const k0 a))) <=>
             (?a. a IN v /\
                  &0 < curve_ord (modular_function_field_bar k0 hq N) u
                         (ring_sub (modular_function_field_bar k0 hq N)
                            (modular_jbar k0 hq) (laurent_const k0 a))))`,
  let uv = `u:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and uv' = `U:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; wv]
      X0NQ_RESTRICT_PLACES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `v:B->bool`; `red:B->A`; wv]
    KRONECKER_COORDINATEWISE_DICHOTOMY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (TAUT `(p <=> q) ==> (~p <=> ~q)`)) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; INT_NOT_LE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL (x0nqd_ctx_vars @ [uv']) X0NQ_SPPLACE_KIND) THEN
  MP_TAC(ISPECL (x0nqd_ctx_vars @ [uv]) X0NQ_SPPLACE_KIND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The reduced norm at the function c0 - b, c0 a constant of v: for a        *)
(* function b of the localized modular ring that lies in the places W of L   *)
(* over the places with the specialization of u, with values in v that       *)
(* reduce to the values of its reduction p at the places sp (W restricted    *)
(* along alpha): the series (g^q - Fr p) (g - p(T^q)), g the residue of c0,  *)
(* lies in sp u and its value there is the product over the places W over u  *)
(* of the (g - p(sp (W restricted along alpha)))^e(W).                       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIBRE_NORM_AT_CONST = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp u b c0. field k0
    /\ algebraically_closed_field k0 /\ algebraic_extension(rational_field,k0)
    hq /\ ~(q divides N) /\ ~(N = 0) /\ valuation_subring k0 v /\ prime q /\
    field k /\ ring_char k = q /\ ring_homomorphism(subring_generated k0 v,k)
    red /\ (!w. curve_place (k0,modular_function_field_bar k0 hq N)
    (laurent_const k0) w ==> curve_place (k,x0_function_field k N)
    (laurent_const k) (sp w)) /\ place_spec_reduces_divisors k k0 hq N v red
    sp /\ IMAGE red v = ring_carrier k /\ curve_place
    (k0,modular_function_field_bar k0 hq N) (laurent_const k0) u /\ b IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ b IN modular_localized
    (k0,k) v red N /\ (!U W. curve_place (k0,modular_function_field_bar k0 hq
    N) (laurent_const k0) U /\ sp U = sp u /\ curve_place
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W /\ {x |
    x IN ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0
    N q x IN W} = U ==> b IN W /\ curve_eval (k0,modular_function_field_bar k0
    hq (N * q)) (laurent_const k0) W b IN v /\ red (curve_eval
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W b) =
    curve_eval (k,x0_function_field k N) (laurent_const k) (sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W}) (modular_red_loc_hom (k0,k) v red N b)) /\ c0 IN v ==> (ring_mul
    (laurent_field k) (ring_sub (laurent_field k) (laurent_const k (ring_pow k
    (red c0) q)) (laurent_coeffmap (k,k) (\a. ring_pow k a q)
    (modular_red_loc_hom (k0,k) v red N b))) (ring_sub (laurent_field k)
    (laurent_const k (red c0)) (laurent_qexpand k q (modular_red_loc_hom
    (k0,k) v red N b)))) IN sp u /\ curve_eval (k,x0_function_field k N)
    (laurent_const k) (sp u) ((ring_mul (laurent_field k) (ring_sub
    (laurent_field k) (laurent_const k (ring_pow k (red c0) q))
    (laurent_coeffmap (k,k) (\a. ring_pow k a q) (modular_red_loc_hom (k0,k) v
    red N b))) (ring_sub (laurent_field k) (laurent_const k (red c0))
    (laurent_qexpand k q (modular_red_loc_hom (k0,k) v red N b))))) =
    ring_product k {W | curve_place (k0,modular_function_field_bar k0 hq (N *
    q)) (laurent_const k0) W /\ {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0 N q
    x IN W} = u} (\W. ring_pow k (ring_sub k (red c0) (curve_eval
    (k,x0_function_field k N) (laurent_const k) (sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W}) (modular_red_loc_hom (k0,k) v red N b))) (ramification_index
    (subring_generated (modular_function_field_bar k0 hq N)
    u,subring_generated (modular_function_field_bar k0 hq (N * q)) W)
    (hecke_beta_bar k0 N q) {x | x IN W /\ (x =
    ring_0(modular_function_field_bar k0 hq (N * q)) \/ ~(ring_inv
    (modular_function_field_bar k0 hq (N * q)) x IN W))}))
 `,
  let uv = `u:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and uv' = `U:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and bv = `b:((1->num)->B)#((1->num)->B)->bool`
  and yv = `yy:((1->num)->B)#((1->num)->B)->bool`
  and r0v = `r0:(((1->num)->B)#((1->num)->B)->bool)->
                (((1->num)->A)#((1->num)->A)->bool)`
  and lt = `L:(((1->num)->B)#((1->num)->B)->bool)ring` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "VAL" (el 1 (rev(CONJUNCTS th)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(c0:B) IN ring_carrier k0 /\ (red:B->A) c0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET];
      FIRST_ASSUM(MP_TAC o MATCH_MP X0NQ_RED_IMAGE) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `LN = modular_function_field_bar (k0:B ring) hq N` THEN
  ABBREV_TAC `L = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC `FB = x0_function_field (k:A ring) N` THEN
  ABBREV_TAC `r0 = modular_red_loc_hom (k0:B ring,k:A ring) v red N` THEN
  SUBGOAL_THEN
   `field_extension (k0,LN) (laurent_const (k0:B ring)) /\
    field_extension (k0,L) (laurent_const (k0:B ring))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["LN"; "L"] THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `k:A ring`; `red:B->A`]
   MODULAR_RED_LOC_HOM_AFFINEBASE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "RH")
    (LABEL_TAC "RC" o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `k:A ring`; `red:B->A`]
   MODULAR_AFFINEBASE_SUBSET_MODULAR_LOCALIZED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `modular_localized (k0:B ring,k:A ring) v red N subring_of
    laurent_field k0`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_LOCALIZED] THEN
    MATCH_MP_TAC LAURENT_LOCALIZED_AT_KER_SUBRING THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
      MATCH_MP_TAC MODULAR_RING_SUBSET_INTEGRAL_COEFFS THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k0 (c0:B) IN modular_localized (k0,k:A ring) v red N /\
    laurent_const k0 c0 IN ring_carrier LN`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      REWRITE_TAC[MODULAR_RING] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[LAURENT_CONST; IN_UNION] THEN DISJ1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    SUBSET; FUN_IN_IMAGE]];
    ALL_TAC] THEN
  ABBREV_TAC
   `yy:((1->num)->B)#((1->num)->B)->bool =
    ring_sub LN (laurent_const k0 c0) b` THEN
  SUBGOAL_THEN
   `
    (yy:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier LN /\ ring_sub
    (laurent_field k0) (laurent_const k0 c0) b = yy`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "yy" THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "yy" THEN EXPAND_TAC "LN" THEN
      REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                  RING_SUB_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `
    (yy:((1->num)->B)#((1->num)->B)->bool) IN modular_localized (k0,k:A ring)
    v red N /\
    (r0:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->A)#((1->num)->A)->bool))
    yy = ring_sub (laurent_field k) (laurent_const k (red c0)) (r0 b)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "yy" THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "RC" (MP_TAC o SPEC `c0:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "RH" (MP_TAC o SPECL [`laurent_const (k0:B ring) c0`; bv] o
      MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_SUB_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `
    !W. curve_place (k0,L) (laurent_const (k0:B ring)) W /\
    (b:((1->num)->B)#((1->num)->B)->bool) IN W ==>
    (yy:((1->num)->B)#((1->num)->B)->bool) IN W /\ curve_eval (k0,L)
    (laurent_const k0) W yy = ring_sub k0 c0 (curve_eval (k0,L) (laurent_const
    k0) W b)`
  (LABEL_TAC "EV") THENL
   [X_GEN_TAC wv THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; lt; `laurent_const (k0:B ring)`; wv]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `
            laurent_const k0 (c0:B) IN
            (W:(((1->num)->B)#((1->num)->B)->bool)->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `
            (yy:((1->num)->B)#((1->num)->B)->bool) = ring_sub L (laurent_const
            k0 c0) (b:((1->num)->B)#((1->num)->B)->bool)` SUBST1_TAC
    THENL
     [EXPAND_TAC "yy" THEN MAP_EVERY EXPAND_TAC ["L"; "LN"] THEN
      REWRITE_TAC[MODULAR_FUNCTION_FIELD_BAR_RING_OPS];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; lt; `laurent_const (k0:B ring)`; wv]
      CURVE_EVAL_RING_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "L" THEN
      MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
      ASM_REWRITE_TAC[MULT_EQ_0];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`laurent_const (k0:B ring) c0`; bv] o
      MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_SUB_SUBRING_GENERATED; CURVE_EVAL_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL (x0nqd_ctx_vars @ [uv; yv])
    X0NQ_FIBRE_REDUCED_NORM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [uv'; wv] THEN STRIP_TAC THEN
      USE_THEN "VAL" (MP_TAC o SPECL [uv'; wv]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "EV" (MP_TAC o SPEC wv) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC wv THEN STRIP_TAC THEN
      USE_THEN "VAL" (MP_TAC o SPECL [uv; wv]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "EV" (MP_TAC o SPEC wv) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,k) (\a:A. ring_pow k a q)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `
    laurent_const k ((red:B->A) c0) IN ring_carrier(laurent_field k) /\
    (r0:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->A)#((1->num)->A)->bool))
    (b:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_CONST];
      MP_TAC(ISPECL
       [`subring_generated (laurent_field k0)
          (modular_localized (k0:B ring,k:A ring) v red N)`;
        `laurent_field (k:A ring)`; r0v; bv]
       RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `
    laurent_coeffmap (k,k) (\a:A. ring_pow k a q) (ring_sub (laurent_field k)
    (laurent_const k ((red:B->A) c0))
    ((r0:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->A)#((1->num)->A)->bool))
    (b:((1->num)->B)#((1->num)->B)->bool))) = ring_sub (laurent_field k)
    (laurent_const k (ring_pow k (red c0) q)) (laurent_coeffmap (k,k) (\a.
    ring_pow k a q) (r0 b)) /\ laurent_qexpand k q (ring_sub (laurent_field k)
    (laurent_const k (red c0)) (r0 b)) = ring_sub (laurent_field k)
    (laurent_const k (red c0)) (laurent_qexpand k q (r0 b))`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\a:A. ring_pow k a q`]
        RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`laurent_const k ((red:B->A) c0)`; mk_comb(r0v,bv)] o
       MATCH_MP RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
      MP_TAC(ISPECL [`k:A ring`; `q:num`]
        RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`laurent_const k ((red:B->A) c0)`; mk_comb(r0v,bv)] o
       MATCH_MP RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC wv THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "VAL" (MP_TAC o SPECL [uv; wv]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "EV" (MP_TAC o SPEC wv) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`; `red:B->A`]
    RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`c0:B`; `
            curve_eval (k0,(L:(((1->num)->B)#((1->num)->B)->bool)ring))
            (laurent_const (k0:B ring))
            (W:(((1->num)->B)#((1->num)->B)->bool)->bool)
            (b:((1->num)->B)#((1->num)->B)->bool)`]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_SUB_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The fibre identity for a function b of the localized modular ring with    *)
(* reduction p, on the value hypothesis of the lemma above; u2 is a place    *)
(* of FB with F u2 = sp u.                                                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIBRE_POLY_IDENTITY_GEN = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp u u2 b g. field
    k0 /\ algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) hq /\ ~(q divides N) /\ ~(N = 0) /\
    valuation_subring k0 v /\ prime q /\ field k /\ ring_char k = q /\
    ring_homomorphism(subring_generated k0 v,k) red /\ (!w. curve_place
    (k0,modular_function_field_bar k0 hq N) (laurent_const k0) w ==>
    curve_place (k,x0_function_field k N) (laurent_const k) (sp w)) /\
    place_spec_reduces_divisors k k0 hq N v red sp /\ IMAGE red v =
    ring_carrier k /\ curve_place (k0,modular_function_field_bar k0 hq N)
    (laurent_const k0) u /\ curve_place (k,x0_function_field k N)
    (laurent_const k) u2 /\ frob_on_places_geom_level k q N u2 = sp u /\ b IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ b IN modular_localized
    (k0,k) v red N /\ (!U W. curve_place (k0,modular_function_field_bar k0 hq
    N) (laurent_const k0) U /\ sp U = sp u /\ curve_place
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W /\ {x |
    x IN ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0
    N q x IN W} = U ==> b IN W /\ curve_eval (k0,modular_function_field_bar k0
    hq (N * q)) (laurent_const k0) W b IN v /\ red (curve_eval
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W b) =
    curve_eval (k,x0_function_field k N) (laurent_const k) (sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W}) (modular_red_loc_hom (k0,k) v red N b)) /\ g IN ring_carrier k
    ==> modular_red_loc_hom (k0,k) v red N b IN u2 /\ modular_red_loc_hom
    (k0,k) v red N b IN frob_on_places_geom_level k q N (sp u) /\ ring_product
    k {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
    (laurent_const k0) W /\ {x | x IN ring_carrier(modular_function_field_bar
    k0 hq N) /\ hecke_beta_bar k0 N q x IN W} = u} (\W. ring_pow k (ring_sub k
    g (curve_eval (k,x0_function_field k N) (laurent_const k) (sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W}) (modular_red_loc_hom (k0,k) v red N b))) (ramification_index
    (subring_generated (modular_function_field_bar k0 hq N)
    u,subring_generated (modular_function_field_bar k0 hq (N * q)) W)
    (hecke_beta_bar k0 N q) {x | x IN W /\ (x =
    ring_0(modular_function_field_bar k0 hq (N * q)) \/ ~(ring_inv
    (modular_function_field_bar k0 hq (N * q)) x IN W))})) = ring_mul k
    (ring_pow k (ring_sub k g (curve_eval (k,x0_function_field k N)
    (laurent_const k) u2 (modular_red_loc_hom (k0,k) v red N b))) q) (ring_sub
    k g (curve_eval (k,x0_function_field k N) (laurent_const k)
    (frob_on_places_geom_level k q N (sp u)) (modular_red_loc_hom (k0,k) v red
    N b)))
 `,
  let uv = `u:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and u2v = `u2:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and bv = `b:((1->num)->B)#((1->num)->B)->bool`
  and pv = `p:((1->num)->A)#((1->num)->A)->bool`
  and fpv = `frp:((1->num)->A)#((1->num)->A)->bool`
  and vpv = `vp:((1->num)->A)#((1->num)->A)->bool`
  and fbt = `FB:(((1->num)->A)#((1->num)->A)->bool)ring`
  and spv = `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                ((((1->num)->A)#((1->num)->A)->bool)->bool)` in
  let spu = mk_comb(spv,uv) in
  let atc c0 =
    ISPECL (x0nqd_ctx_vars @ [uv; bv; c0])
      X0NQ_FIBRE_NORM_AT_CONST in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `v:B->bool`; `q:num`; `red:B->A`]
    X0NQ_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:A` o CONJUNCT2 o MATCH_MP X0NQ_RED_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(red:B->A) (ring_0 k0) = ring_0 k /\ red (ring_1 k0) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`;
                   `red:B->A`] RING_HOMOMORPHISM_0) THEN
    MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`;
                   `red:B->A`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(atc `ring_1 (k0:B ring)`) THEN MP_TAC(atc `ring_0 (k0:B ring)`) THEN
  MP_TAC(atc `c0:B`) THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; RING_POW_ZERO; RING_POW_ONE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ZG") (LABEL_TAC "EG")) THEN
  DISCH_THEN(LABEL_TAC "A0" o CONJUNCT1) THEN
  DISCH_THEN(LABEL_TAC "A1" o CONJUNCT1) THEN
  ABBREV_TAC `LN = modular_function_field_bar (k0:B ring) hq N` THEN
  ABBREV_TAC `L = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC `FB = x0_function_field (k:A ring) N` THEN
  SUBGOAL_THEN
   `
    modular_red_loc_hom (k0:B ring,k:A ring) v red N
    (b:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier FB`
  ASSUME_TAC THENL
   [EXPAND_TAC "FB" THEN MATCH_MP_TAC MODULAR_RED_LOC_HOM_MEM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `
            p = modular_red_loc_hom (k0:B ring,k:A ring) v red N
            (b:((1->num)->B)#((1->num)->B)->bool)` THEN
  SUBGOAL_THEN
   `
    laurent_coeffmap (k,k) (\a:A. ring_pow k a q)
    (p:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier FB /\
    laurent_qexpand k q p IN ring_carrier FB`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "FB" THEN CONJ_TAC THENL
     [MATCH_MP_TAC X0_FUNCTION_FIELD_COEFFMAP_FROBENIUS_IN;
      MATCH_MP_TAC X0_FUNCTION_FIELD_QEXPAND_CHAR] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `
            frp = laurent_coeffmap (k,k) (\a:A. ring_pow k a q)
            (p:((1->num)->A)#((1->num)->A)->bool)` THEN
  ABBREV_TAC `
            vp = laurent_qexpand (k:A ring) q
            (p:((1->num)->A)#((1->num)->A)->bool)` THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (k:A ring)) = ring_mul FB /\
    ring_sub (laurent_field (k:A ring)) = ring_sub FB`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "FB" THEN REWRITE_TAC[X0_FUNCTION_FIELD_RING_OPS];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,FB) (laurent_const (k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "FB" THEN MATCH_MP_TAC X0_FUNCTION_FIELD_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k (ring_0 k) = ring_0 FB /\
    laurent_const k (ring_1 (k:A ring)) = ring_1 FB`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    MESON_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `
            curve_place (k,FB) (laurent_const (k:A ring))
            ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool) ->
                ((((1->num)->A)#((1->num)->A)->bool)->bool))
            (u:(((1->num)->B)#((1->num)->B)->bool)->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; fbt; `laurent_const (k:A ring)`; spu]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `
            (frp:((1->num)->A)#((1->num)->A)->bool) IN
            ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool) ->
                ((((1->num)->A)#((1->num)->A)->bool)->bool))
            (u:(((1->num)->B)#((1->num)->B)->bool)->bool)) /\
            (vp:((1->num)->A)#((1->num)->A)->bool) IN (sp u)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [fbt; spu; fpv; vpv]
      VALUATION_SUBRING_MEM_OF_MUL_COMPLEMENTS) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REMOVE_THEN "A0" MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r (ring_sub r (ring_0 r) x) (ring_sub r (ring_0 r) y) =
            ring_mul r (x:C) y`) THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "A1" MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `
            (p:((1->num)->A)#((1->num)->A)->bool) IN frob_on_places_geom_level
            k q N
            ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool) ->
                ((((1->num)->A)#((1->num)->A)->bool)->bool))
            (u:(((1->num)->B)#((1->num)->B)->bool)->bool))` ASSUME_TAC THENL
   [REWRITE_TAC[frob_on_places_geom_level; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; u2v; pv]
    X0_FROB_PLACE_EVAL_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `
    curve_place (k,FB) (laurent_const (k:A ring)) (frob_on_places_geom_level k
    q N
    ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool) ->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (u:(((1->num)->B)#((1->num)->B)->bool)->bool)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "FB" THEN
    MATCH_MP_TAC CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; spu; pv]
    X0_FROB_PLACE_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "EG" (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; fbt; `laurent_const (k:A ring)`; spu]
    CURVE_EVAL_RING_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "FB" THEN
    MATCH_MP_TAC X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "EVH")] THEN
  SUBGOAL_THEN `
            ring_carrier(subring_generated FB
            ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool) ->
                ((((1->num)->A)#((1->num)->A)->bool)->bool))
            (u:(((1->num)->B)#((1->num)->B)->bool)->bool))) = (sp u)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (g:A) q IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ y IN ring_carrier k
            ==> ring_pow k (ring_sub k x y) q =
                ring_sub k (ring_pow k x q) (ring_pow k y q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `
    ring_sub FB (laurent_const k (ring_pow k g q))
    (frp:((1->num)->A)#((1->num)->A)->bool) IN
    ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool) ->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (u:(((1->num)->B)#((1->num)->B)->bool)->bool)) /\ ring_sub FB
    (laurent_const k (g:A)) (vp:((1->num)->A)#((1->num)->A)->bool) IN (sp u)
    /\ curve_eval (k,FB) (laurent_const k) (sp u) (ring_sub FB (laurent_const
    k (ring_pow k g q)) frp) = ring_pow k (ring_sub k g (curve_eval (k,FB)
    (laurent_const k) (u2:(((1->num)->A)#((1->num)->A)->bool)->bool)
    (p:((1->num)->A)#((1->num)->A)->bool))) q /\ curve_eval (k,FB)
    (laurent_const k) (sp u) (ring_sub FB (laurent_const k g) vp) = ring_sub k
    g (curve_eval (k,FB) (laurent_const k) (frob_on_places_geom_level k q N
    (sp u)) p)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[];
      USE_THEN "EVH" (MP_TAC o SPECL
       [`laurent_const k (ring_pow k (g:A) q)`; fpv] o
       MATCH_MP RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[RING_SUB_SUBRING_GENERATED; CURVE_EVAL_CONST;
                   CURVE_EVAL_IN_CARRIER];
      USE_THEN "EVH" (MP_TAC o SPECL [`laurent_const k (g:A)`; vpv] o
       MATCH_MP RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[RING_SUB_SUBRING_GENERATED; CURVE_EVAL_CONST]];
    ALL_TAC] THEN
  USE_THEN "EVH" (MP_TAC o SPECL
   [`
     ring_sub (FB:(((1->num)->A)#((1->num)->A)->bool)ring) (laurent_const k
     (ring_pow k (g:A) q)) (frp:((1->num)->A)#((1->num)->A)->bool)`;
    `
     ring_sub (FB:(((1->num)->A)#((1->num)->A)->bool)ring) (laurent_const k
     (g:A)) (vp:((1->num)->A)#((1->num)->A)->bool)`] o
   MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The two charts. A chart function b of the kind of u lies in the           *)
(* localized modular ring with reduction pi b, and at the restriction along  *)
(* alpha of a place W over a place with the specialization of u it has a     *)
(* value in v that reduces to the value of pi b at the specialization.       *)
(* ------------------------------------------------------------------------- *)

let x0nqd_vals =
 `
    !U W. curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const
    (k0:B ring)) U /\ sp U = sp u /\ curve_place
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W /\ {x |
    x IN ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0
    N q x IN W} = U ==> b IN W /\ curve_eval (k0,modular_function_field_bar k0
    hq (N * q)) (laurent_const k0) W b IN v /\ modular_red_loc_hom (k0,k) v
    red N b IN sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N)
    /\ hecke_alpha_bar k0 N q x IN W} /\ (red:B->A) (curve_eval
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W b) =
    curve_eval (k,x0_function_field k N) (laurent_const k) (sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W}) (modular_red_loc_hom (k0,k) v red N b)
 `;;

let x0nqd_identity_tac fin =
  let uv = `u:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and uv' = `U:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and u2v = `u2:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and bv = `b:((1->num)->B)#((1->num)->B)->bool`
  and ra =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_alpha_bar k0 N q x IN
         (W:(((1->num)->B)#((1->num)->B)->bool)->bool)}`
  and ku =
   `?a. a IN v /\
        &0 < curve_ord (modular_function_field_bar (k0:B ring) hq N) u
               (ring_sub (modular_function_field_bar k0 hq N)
                  (modular_jbar k0 hq) (laurent_const k0 a))`
  and neg_rule =
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`; INT_NOT_LT]
  and ch = el (if fin then 0 else 1) x0nqd_charts
  and def = if fin then x0n_chart_fin else x0n_chart_inf in
  (* b lies in the chart; j lies in the image of the restriction along alpha *)
  let bin =
    vsubst [ch,`s:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     `(b:((1->num)->B)#((1->num)->B)->bool) IN s`
  and jin =
    vsubst [mk_comb(x0nqd_spp,ra),
            `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     `modular_jq (k:A ring) IN y` in
  let KIND_TAC =
    USE_THEN "kd" (MP_TAC o SPEC ra) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `v:B->bool`; `q:num`; `red:B->A`]
    X0NQ_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X0NQD_GAUSS_CHARTS_THEN(fun l ->
    LABEL_TAC "loc" (el 0 l) THEN LABEL_TAC "kd" (el 8 l) THEN
    LABEL_TAC "val" (el 9 l)) THEN
  SUBGOAL_THEN
   `(b:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(modular_function_field_bar k0 hq N) /\
    b IN modular_localized (k0,k:A ring) v red N`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC bin THEN REWRITE_TAC[def; IN_ELIM_THM] THEN SIMP_TAC[];
      REMOVE_THEN "loc" (MP_TAC o SPEC bv) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  (if fin then
     SUBGOAL_THEN ku ASSUME_TAC THENL
      [EXISTS_TAC `a0:B` THEN ASM_REWRITE_TAC[]; ALL_TAC]
   else
     SUBGOAL_THEN (mk_neg ku) ASSUME_TAC THENL
      [REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`;
                   INT_NOT_LT] THEN
       FIRST_ASSUM ACCEPT_TAC;
       ALL_TAC]) THEN
  SUBGOAL_THEN x0nqd_vals (LABEL_TAC "VALS") THENL
   [MAP_EVERY X_GEN_TAC [uv'; wv] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (x0nqd_ctx_vars @ [uv; uv'; wv]) X0NQ_FIBRE_KIND) THEN
    ASM_REWRITE_TAC[] THEN
    (if fin then
       DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `a1:B` STRIP_ASSUME_TAC)) THEN
       SUBGOAL_THEN jin ASSUME_TAC THENL
        [KIND_TAC THEN EXISTS_TAC `a1:B` THEN ASM_REWRITE_TAC[]; ALL_TAC]
     else
       DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o neg_rule)) THEN
       SUBGOAL_THEN (mk_neg jin) ASSUME_TAC THENL
        [KIND_TAC THEN
         REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`;
                     INT_NOT_LT] THEN
         FIRST_ASSUM ACCEPT_TAC;
         ALL_TAC]) THEN
    REMOVE_THEN "val" (MP_TAC o SPECL [ra; bv]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM; hecke_alpha_bar])
     STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; wv; bv]
      X0NQ_EVAL_ALPHA_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (x0nqd_ctx_vars @ [uv; u2v; bv; `g:A`])
    X0NQ_FIBRE_POLY_IDENTITY_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [uv'; wv] THEN DISCH_TAC THEN
    USE_THEN "VALS" (MP_TAC o SPECL [uv'; wv]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC wv THEN STRIP_TAC THEN
  USE_THEN "VALS" (MP_TAC o SPECL [uv; wv]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* The fibre identity at a place where j has a value in v: the finite        *)
(* chart.                                                                    *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIBRE_POLY_IDENTITY_FIN = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp u u2 a0 b g.
    field k0 /\ algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) hq /\ ~(q divides N) /\ ~(N = 0) /\
    valuation_subring k0 v /\ prime q /\ field k /\ ring_char k = q /\
    ring_homomorphism(subring_generated k0 v,k) red /\ (!w. curve_place
    (k0,modular_function_field_bar k0 hq N) (laurent_const k0) w ==>
    curve_place (k,x0_function_field k N) (laurent_const k) (sp w)) /\
    place_spec_reduces_divisors k k0 hq N v red sp /\ hecke_alpha_bar_integral
    k0 hq N q /\ hecke_beta_bar_integral k0 hq N q /\ IMAGE red v =
    ring_carrier k /\ curve_place (k0,modular_function_field_bar k0 hq N)
    (laurent_const k0) u /\ curve_place (k,x0_function_field k N)
    (laurent_const k) u2 /\ frob_on_places_geom_level k q N u2 = sp u /\ a0 IN
    v /\ &0 < curve_ord (modular_function_field_bar k0 hq N) u (ring_sub
    (modular_function_field_bar k0 hq N) (modular_jbar k0 hq) (laurent_const
    k0 a0)) /\ b IN x0n_chart_fin k0 hq N v /\ g IN ring_carrier k ==>
    modular_red_loc_hom (k0,k) v red N b IN u2 /\ modular_red_loc_hom (k0,k) v
    red N b IN frob_on_places_geom_level k q N (sp u) /\ (!W. curve_place
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W /\ {x |
    x IN ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0
    N q x IN W} = u ==> modular_red_loc_hom (k0,k) v red N b IN sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W}) /\ ring_product k {W | curve_place (k0,modular_function_field_bar
    k0 hq (N * q)) (laurent_const k0) W /\ {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0 N q
    x IN W} = u} (\W. ring_pow k (ring_sub k g (curve_eval
    (k,x0_function_field k N) (laurent_const k) (sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W}) (modular_red_loc_hom (k0,k) v red N b))) (ramification_index
    (subring_generated (modular_function_field_bar k0 hq N)
    u,subring_generated (modular_function_field_bar k0 hq (N * q)) W)
    (hecke_beta_bar k0 N q) {x | x IN W /\ (x =
    ring_0(modular_function_field_bar k0 hq (N * q)) \/ ~(ring_inv
    (modular_function_field_bar k0 hq (N * q)) x IN W))})) = ring_mul k
    (ring_pow k (ring_sub k g (curve_eval (k,x0_function_field k N)
    (laurent_const k) u2 (modular_red_loc_hom (k0,k) v red N b))) q) (ring_sub
    k g (curve_eval (k,x0_function_field k N) (laurent_const k)
    (frob_on_places_geom_level k q N (sp u)) (modular_red_loc_hom (k0,k) v red
    N b)))
 `,
  x0nqd_identity_tac true);;

(* ------------------------------------------------------------------------- *)
(* The fibre identity at a place where j has no value in v: the chart at     *)
(* infinity.                                                                 *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIBRE_POLY_IDENTITY_INF = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp u u2 b g. field
    k0 /\ algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) hq /\ ~(q divides N) /\ ~(N = 0) /\
    valuation_subring k0 v /\ prime q /\ field k /\ ring_char k = q /\
    ring_homomorphism(subring_generated k0 v,k) red /\ (!w. curve_place
    (k0,modular_function_field_bar k0 hq N) (laurent_const k0) w ==>
    curve_place (k,x0_function_field k N) (laurent_const k) (sp w)) /\
    place_spec_reduces_divisors k k0 hq N v red sp /\ hecke_alpha_bar_integral
    k0 hq N q /\ hecke_beta_bar_integral k0 hq N q /\ IMAGE red v =
    ring_carrier k /\ curve_place (k0,modular_function_field_bar k0 hq N)
    (laurent_const k0) u /\ curve_place (k,x0_function_field k N)
    (laurent_const k) u2 /\ frob_on_places_geom_level k q N u2 = sp u /\ (!a.
    a IN v ==> curve_ord (modular_function_field_bar k0 hq N) u (ring_sub
    (modular_function_field_bar k0 hq N) (modular_jbar k0 hq) (laurent_const
    k0 a)) <= &0) /\ b IN x0n_chart_inf k0 hq N v /\ g IN ring_carrier k ==>
    modular_red_loc_hom (k0,k) v red N b IN u2 /\ modular_red_loc_hom (k0,k) v
    red N b IN frob_on_places_geom_level k q N (sp u) /\ (!W. curve_place
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W /\ {x |
    x IN ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0
    N q x IN W} = u ==> modular_red_loc_hom (k0,k) v red N b IN sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W}) /\ ring_product k {W | curve_place (k0,modular_function_field_bar
    k0 hq (N * q)) (laurent_const k0) W /\ {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0 N q
    x IN W} = u} (\W. ring_pow k (ring_sub k g (curve_eval
    (k,x0_function_field k N) (laurent_const k) (sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W}) (modular_red_loc_hom (k0,k) v red N b))) (ramification_index
    (subring_generated (modular_function_field_bar k0 hq N)
    u,subring_generated (modular_function_field_bar k0 hq (N * q)) W)
    (hecke_beta_bar k0 N q) {x | x IN W /\ (x =
    ring_0(modular_function_field_bar k0 hq (N * q)) \/ ~(ring_inv
    (modular_function_field_bar k0 hq (N * q)) x IN W))})) = ring_mul k
    (ring_pow k (ring_sub k g (curve_eval (k,x0_function_field k N)
    (laurent_const k) u2 (modular_red_loc_hom (k0,k) v red N b))) q) (ring_sub
    k g (curve_eval (k,x0_function_field k N) (laurent_const k)
    (frob_on_places_geom_level k q N (sp u)) (modular_red_loc_hom (k0,k) v red
    N b)))
 `,
  x0nqd_identity_tac false);;

(* ------------------------------------------------------------------------- *)
(* Both in one statement: (B0,pi0) is the chart of the kind of u.            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIBRE_POLY_IDENTITY_CHART = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp u u2 B0 pi0 b g.
    field k0 /\ algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) hq /\ ~(q divides N) /\ ~(N = 0) /\
    valuation_subring k0 v /\ prime q /\ field k /\ ring_char k = q /\
    ring_homomorphism(subring_generated k0 v,k) red /\ (!w. curve_place
    (k0,modular_function_field_bar k0 hq N) (laurent_const k0) w ==>
    curve_place (k,x0_function_field k N) (laurent_const k) (sp w)) /\
    place_spec_reduces_divisors k k0 hq N v red sp /\ hecke_alpha_bar_integral
    k0 hq N q /\ hecke_beta_bar_integral k0 hq N q /\ IMAGE red v =
    ring_carrier k /\ curve_place (k0,modular_function_field_bar k0 hq N)
    (laurent_const k0) u /\ curve_place (k,x0_function_field k N)
    (laurent_const k) u2 /\ frob_on_places_geom_level k q N u2 = sp u /\ (B0 =
    x0n_chart_fin k0 hq N v /\ pi0 = modular_red_loc_hom (k0,k) v red N /\
    (?a. a IN v /\ &0 < curve_ord (modular_function_field_bar k0 hq N) u
    (ring_sub (modular_function_field_bar k0 hq N) (modular_jbar k0 hq)
    (laurent_const k0 a))) \/ B0 = x0n_chart_inf k0 hq N v /\ pi0 =
    modular_red_loc_hom (k0,k) v red N /\ (!a. a IN v ==> curve_ord
    (modular_function_field_bar k0 hq N) u (ring_sub
    (modular_function_field_bar k0 hq N) (modular_jbar k0 hq) (laurent_const
    k0 a)) <= &0)) /\ b IN B0 /\ g IN ring_carrier k ==> pi0 b IN u2 /\ pi0 b
    IN frob_on_places_geom_level k q N (sp u) /\ (!W. curve_place
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W /\ {x |
    x IN ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0
    N q x IN W} = u ==> pi0 b IN sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W}) /\ ring_product k {W | curve_place (k0,modular_function_field_bar
    k0 hq (N * q)) (laurent_const k0) W /\ {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_beta_bar k0 N q
    x IN W} = u} (\W. ring_pow k (ring_sub k g (curve_eval
    (k,x0_function_field k N) (laurent_const k) (sp {x | x IN
    ring_carrier(modular_function_field_bar k0 hq N) /\ hecke_alpha_bar k0 N q
    x IN W}) (pi0 b))) (ramification_index (subring_generated
    (modular_function_field_bar k0 hq N) u,subring_generated
    (modular_function_field_bar k0 hq (N * q)) W) (hecke_beta_bar k0 N q) {x |
    x IN W /\ (x = ring_0(modular_function_field_bar k0 hq (N * q)) \/
    ~(ring_inv (modular_function_field_bar k0 hq (N * q)) x IN W))})) =
    ring_mul k (ring_pow k (ring_sub k g (curve_eval (k,x0_function_field k N)
    (laurent_const k) u2 (pi0 b))) q) (ring_sub k g (curve_eval
    (k,x0_function_field k N) (laurent_const k) (frob_on_places_geom_level k q
    N (sp u)) (pi0 b)))
 `,
  let uv = `u:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and u2v = `u2:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and bv = `b:((1->num)->B)#((1->num)->B)->bool`
  and b0v = `B0:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and pi0v = `pi0:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->A)#((1->num)->A)->bool)`
  in
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [UNDISCH_THEN (mk_eq(b0v,el 0 x0nqd_charts)) SUBST_ALL_TAC THEN
    UNDISCH_THEN (mk_eq(pi0v,x0nqd_red)) SUBST_ALL_TAC THEN
    MATCH_MP_TAC(ISPECL (x0nqd_ctx_vars @ [uv; u2v; `a:B`; bv; `g:A`])
      X0NQ_FIBRE_POLY_IDENTITY_FIN) THEN
    ASM_REWRITE_TAC[];
    UNDISCH_THEN (mk_eq(b0v,el 1 x0nqd_charts)) SUBST_ALL_TAC THEN
    UNDISCH_THEN (mk_eq(pi0v,x0nqd_red)) SUBST_ALL_TAC THEN
    MATCH_MP_TAC(ISPECL (x0nqd_ctx_vars @ [uv; u2v; bv; `g:A`])
      X0NQ_FIBRE_POLY_IDENTITY_INF) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Facts on a chart (B0,pi0) of the Gauss ring: B0 is closed under addition  *)
(* and pi0 is additive, with values in FB (the charts are subrings and the   *)
(* reduction map is a ring homomorphism on each); and two places of FB at    *)
(* which all the pi0 x have equal values are equal (the charts separate      *)
(* the places that hold j, respectively 1/j).                                *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CHART_FACTS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp B0 pi0.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\
        ~(q divides N) /\
        ~(N = 0) /\ valuation_subring k0 v /\ prime q /\ field k /\
        ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        IMAGE red v = ring_carrier k /\
        (B0 = x0n_chart_fin k0 hq N v /\
         pi0 = modular_red_loc_hom (k0,k) v red N \/
         B0 = x0n_chart_inf k0 hq N v /\
         pi0 = modular_red_loc_hom (k0,k) v red N)
        ==> (!x y. x IN B0 /\ y IN B0
                   ==> ring_add (laurent_field k0) x y IN B0 /\
                       pi0 (ring_add (laurent_field k0) x y) =
                       ring_add (x0_function_field k N) (pi0 x) (pi0 y)) /\
            (!x. x IN B0 ==> pi0 x IN ring_carrier(x0_function_field k N)) /\
            (!v1 v2.
                curve_place (k,x0_function_field k N) (laurent_const k) v1 /\
                curve_place (k,x0_function_field k N) (laurent_const k) v2 /\
                (!x. x IN B0
                     ==> pi0 x IN v1 /\ pi0 x IN v2 /\
                         curve_eval (k,x0_function_field k N)
                           (laurent_const k) v1 (pi0 x) =
                         curve_eval (k,x0_function_field k N)
                           (laurent_const k) v2 (pi0 x))
                ==> v1 = v2)`,
  let v1v = `v1:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and v2v = `v2:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and xv = `x:((1->num)->B)#((1->num)->B)->bool`
  and yv = `y:((1->num)->B)#((1->num)->B)->bool`
  and b0v = `B0:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and pi0v = `pi0:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->A)#((1->num)->A)->bool)`
  and fb = `x0_function_field (k:A ring) N` in
  (* the chart number i, its clause of separation, and its generator (j or *)
  (* 1/j: a function of the chart whose image lies in the two places)      *)
  let chart_tac i sep gen =
    let bset = el i x0nqd_charts in
    UNDISCH_THEN (mk_eq(b0v,bset)) SUBST_ALL_TAC THEN
    UNDISCH_THEN (mk_eq(pi0v,x0nqd_red)) SUBST_ALL_TAC THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [xv; yv] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [mk_comb(`subring_generated (laurent_field (k0:B ring))`,bset);
          fb; x0nqd_red] RING_HOMOMORPHISM_ADD) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [xv; yv]) THEN
        ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
      X_GEN_TAC xv THEN DISCH_TAC THEN
      REMOVE_THEN "loc" (MP_TAC o SPEC xv) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [v1v; v2v] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EQ"))) THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      USE_THEN "EQ" (MP_TAC o SPEC gen) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REMOVE_THEN sep (MP_TAC o SPECL [v1v; v2v]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN xv (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      REWRITE_TAC[] THEN
      USE_THEN "EQ" (MP_TAC o SPEC xv) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast l) THEN LABEL_TAC "CH" (last l)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `v:B->bool`; `q:num`; `red:B->A`]
    X0NQ_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `k:A ring`; `red:B->A`]
   MODULAR_RED_LOC_HOM_AFFINEBASE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in ASSUME_TAC(el 2 l) THEN ASSUME_TAC(el 4 l)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `{x:B | x IN v /\ (x = ring_0 k0 \/ ~(ring_inv k0 x IN v))}`;
    `red:B->A`] X0N_CHART_RINGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x0n_chart_fin k0 hq N v subring_of laurent_field (k0:B ring) /\
    x0n_chart_inf k0 hq N v subring_of laurent_field k0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `x0n_chart_inf k0 hq N v subring_of
      modular_function_field_bar (k0:B ring) hq N` THEN
    UNDISCH_TAC
     `x0n_chart_fin k0 hq N v subring_of
      modular_function_field_bar (k0:B ring) hq N` THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                SUBRING_OF_SUBFIELD_GENERATED_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (laurent_field (k0:B ring))
      (x0n_chart_fin k0 hq N v)) = x0n_chart_fin k0 hq N v /\
    ring_carrier(subring_generated (laurent_field k0)
      (x0n_chart_inf k0 hq N v)) = x0n_chart_inf k0 hq N v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X0NQD_GAUSS_CHARTS_THEN(fun l ->
    LABEL_TAC "loc" (el 0 l) THEN ASSUME_TAC(el 1 l) THEN
    ASSUME_TAC(el 3 l) THEN LABEL_TAC "sepf" (el 10 l) THEN
    LABEL_TAC "sepi" (el 11 l)) THEN
  REMOVE_THEN "CH" STRIP_ASSUME_TAC THENL
   [chart_tac 0 "sepf" `modular_jbar (k0:B ring) hq`;
    chart_tac 1 "sepi"
     `ring_inv (laurent_field k0) (modular_jbar (k0:B ring) hq)`]);;

the_interface := mg_x0model_fibreid_saved_interface;;
type_invention_error := mg_x0model_fibreid_saved_tie;;
