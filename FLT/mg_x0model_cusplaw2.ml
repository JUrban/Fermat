(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the regularity of the  *)
(* first prolongation on the infinity side over a place of the residue curve *)
(* that is not affine.                                                       *)
(*                                                                           *)
(* The setting is that of FLT/mg_x0model_cusplaw.ml: k0 an algebraic         *)
(* closure of the rationals, v a valuation ring of k0 over q with residue    *)
(* map red onto an algebraically closed field k of characteristic q,         *)
(* (redbar,iota,(w1,r1),(w2,r2)) a prolongation tuple, sp a place map from   *)
(* the places of level N to the places of the residue curve. A place W of    *)
(* level N q has the restriction U to the functions of level N and the       *)
(* first reduction sp U. That file proves: if f in w1 is regular at EVERY    *)
(* place over a place y that is not affine, its first residue is regular at  *)
(* y. Here the statement is brought to the places of the infinity side       *)
(* alone:                                                                    *)
(*  - X0NQ_TUPLE_LEVEL_FST: a function of level N in the localized modular   *)
(*    ring of level N lies in w1, and its first residue is its reduction;    *)
(*  - X0NQ_COORDINATE_SLOT: if sp has coordinates and carries divisors to    *)
(*    divisors, then for a place U0 of level N there is a function of the    *)
(*    localized modular ring with a simple zero at U0, neither zero nor      *)
(*    pole at the other places over sp U0, and a reduction of order 1 at     *)
(*    sp U0 (a coordinate minus its value at U0; the image of its divisor    *)
(*    has coefficient 1 at sp U0);                                           *)
(*  - X0NQ_CUSP_INFTY_SLOT: that function at the restriction of a place W0   *)
(*    of level N q has at W0 the ramification index as its order and order   *)
(*    0 at the places over the same y that restrict to another place;        *)
(*  - X0NQ_CUSP_REGULAR_INFTY: regularity on the infinity side over y gives  *)
(*    a regular first residue (CHART_FIBRE_SPLIT_SIDE; the factor at a       *)
(*    place P0 of the zero side is t - t(P0), t = j(q^q)/j^q).               *)
(* The degree law on the infinity side and the cusp law at infinity follow   *)
(* in FLT/mg_x0model_cusplaw3.ml. The proof does not build a chart at        *)
(* a cusp.                                                                   *)
(* ========================================================================= *)

let mg_x0model_cusplaw2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_cusplaw.ml";;
type_invention_error := false;;
needs "FLT/modcurve_affinebaseinfcoeffs_state.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_cosetslice.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvedivisorfilter.ml";;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_charpredval.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fmbasics.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fibremodelpiinf_state.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_normred.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
type_invention_error := true;;

let mg_x0model_cusplaw2_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* A sum that is not zero has finite support.                                *)
let ISUM_NONZERO_FINITE_SUPPORT = prove
 (`!(f:K->int) s.
        ~(isum s f = &0) ==> FINITE {x | x IN s /\ ~(f x = &0)}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[isum; iterate; support; NEUTRAL_INT_ADD] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* A sum of integers that are at least 1 is 1 only over a singleton.         *)
let ISUM_GE1_EQ_1_SING = prove
 (`!(t:K->bool) f.
        (!x. x IN t ==> &1 <= f x) /\ isum t f = &1
        ==> ?a. t = {a} /\ f a = &1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CHART_FIBRE_ISUM_GE1 THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:K->int`; `t:K->bool`] ISUM_NONZERO_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:K` THEN
  ASM_CASES_TAC `(x:K) IN t` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:K`) THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* If the image of a divisor d under r has coefficient 1 at y, d is          *)
(* effective over y and its coefficient at a point a over y is at least 1,   *)
(* then that coefficient is 1 and d vanishes at the other points over y.     *)
let FRAG_IMAGE_COEFF_ONE = prove
 (`!(r:A->B) d y a.
        dest_frag (frag_extend (frag_of o r) d) y = &1 /\
        (!x. r x = y ==> &0 <= dest_frag d x) /\
        r a = y /\ &1 <= dest_frag d a
        ==> dest_frag d a = &1 /\
            (!x. r x = y /\ ~(x = a) ==> dest_frag d x = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{x:A | x IN frag_support d /\ (r:A->B) x = y}`; `dest_frag (d:A frag)`]
   CHART_FIBRE_ISUM_GE1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `frag_support (d:A frag)` THEN
      REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN SET_TAC[];
      REWRITE_TAC[IN_ELIM_THM; frag_support] THEN X_GEN_TAC `x:A` THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(dest_frag (d:A frag) x = &0)` THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:A) IN {x | x IN frag_support d /\ (r:A->B) x = y}`
  MP_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; frag_support] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&1 <= dest_frag (d:A frag) a` THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST_ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN {x | x IN frag_support d /\ (r:A->B) x = y}`
  MP_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; frag_support] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN_SING]]);;

(* Cancelling a unit on the right.                                           *)
let RING_MUL_DIV_LEMMA = RING_RULE
 `!r (x:A) y iy.
      x IN ring_carrier r /\ y IN ring_carrier r /\ iy IN ring_carrier r /\
      ring_mul r y iy = ring_1 r
      ==> ring_mul r (ring_mul r x y) iy = x`;;

(* Two small facts on integers.                                              *)
let INT_MUL_POS_LE_0 = prove
 (`!e (x:int) y. 0 < e ==> y = &e * x ==> y <= &0 ==> x <= &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`x:int`; `&0:int`; `&e:int`] INT_LE_LMUL_EQ) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_MUL_RZERO] THEN SIMP_TAC[]);;

let INT_EXISTS_NUM_GE = prove
 (`!x:int. ?n. x <= &n`,
  GEN_TAC THEN EXISTS_TAC `num_of_int(abs x)` THEN
  MP_TAC(SPEC `abs x:int` INT_OF_NUM_OF_INT) THEN
  REWRITE_TAC[INT_ABS_POS] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* The first prolongation of a tuple on the functions of level N.            *)
(* ------------------------------------------------------------------------- *)

(* An integral series of level N q lies in w1, and its first residue, read   *)
(* in the function field over k, is its reduction coefficient by             *)
(* coefficient.                                                              *)
let X0NQ_TUPLE_INTEGRAL_FST = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 y.
        field k0 /\ field k /\ field kr /\ v subring_of k0 /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        y IN laurent_integral_coeffs k0 v /\
        y IN ring_carrier(modular_function_field_bar k0 hq (N * q))
        ==> y IN w1 /\ iota(r1 y) = laurent_coeffmap (k0,k) red y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let cl = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    STRIP_ASSUME_TAC(CONJ (el 0 cl) (el 1 cl)) THEN
    ASSUME_TAC(el 3 cl) THEN
    ASSUME_TAC(el 5 (CONJUNCTS
      (MATCH_MP CHART_FIBRE_REGPRO_RING (el 4 cl)))) THEN
    MP_TAC(SPEC `y:((1->num)->B)#((1->num)->B)->bool` (el 6 cl))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k0:B ring,kr:C ring) res y IN
    ring_carrier(x0_function_field_full kr N)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `laurent_coeffmap (k0:B ring,kr:C ring) res y`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_COMPOSE THEN
  EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]);;

(* A function t of level N in the localized modular ring of level N (a       *)
(* quotient r / s of two elements of the ring generated by the constants of  *)
(* v, j and j(q^N), the reduction of s not zero) lies in w1, and its first   *)
(* residue, read in the function field over k, is its reduction: r and s     *)
(* are integral series of level N q, and s is a unit of w1.                  *)
let X0NQ_TUPLE_LEVEL_FST = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 t.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ v subring_of k0 /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        field kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\
        IMAGE res v = ring_carrier kr /\ IMAGE red v = ring_carrier k /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        t IN ring_carrier(modular_function_field_bar k0 hq N) /\
        t IN modular_localized (k0,k) v red N
        ==> t IN w1 /\
            iota(r1 t) = modular_red_loc_hom (k0,k) v red N t`,
  let yv = `y:((1->num)->B)#((1->num)->B)->bool` in
  let fmul = `ring_mul (x0_function_field (k:A ring) N)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  UNDISCH_THEN
   `(t:((1->num)->B)#((1->num)->B)->bool) IN
    modular_localized (k0,k) v (red:B->A) N`
   (fun th -> ASSUME_TAC(REWRITE_RULE[MODULAR_LOCALIZED] th) THEN
              STRIP_ASSUME_TAC(REWRITE_RULE
               [MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM]
               th)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `red:B->A`;
    `r:((1->num)->B)#((1->num)->B)->bool`] X0NQ_MODULAR_RING_ELEMENT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `red:B->A`;
    `s:((1->num)->B)#((1->num)->B)->bool`] X0NQ_MODULAR_RING_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `r:((1->num)->B)#((1->num)->B)->bool`] X0NQ_HECKE_BAR_IN) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `s:((1->num)->B)#((1->num)->B)->bool`] X0NQ_HECKE_BAR_IN) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `t:((1->num)->B)#((1->num)->B)->bool`] X0NQ_HECKE_BAR_IN) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(INST [`r:((1->num)->B)#((1->num)->B)->bool`,yv]
    (SPEC_ALL X0NQ_TUPLE_INTEGRAL_FST)) THEN
  MP_TAC(INST [`s:((1->num)->B)#((1->num)->B)->bool`,yv]
    (SPEC_ALL X0NQ_TUPLE_INTEGRAL_FST)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0NQ_RESIDUE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) t s = r`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[X0NQ_BAR_FIELD_OPS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field (k:A ring) N`;
    `laurent_const (k:A ring) o (red:B->A)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `(iota:(((1->num)->C)#((1->num)->C)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)) o
     (r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))`;
    `s:((1->num)->B)#((1->num)->B)->bool`] CHART_FIBRE_REGPRO_UNIT) THEN
  ASM_REWRITE_TAC[o_THM; x0_function_field; CONJUNCT2 SUBFIELD_GENERATED] THEN
  REWRITE_TAC[GSYM x0_function_field] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:((1->num)->B)#((1->num)->B)->bool) IN w1` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `t = ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) r
            (ring_inv (modular_function_field_bar k0 hq (N * q)) s)`
    SUBST1_TAC THENL
     [UNDISCH_THEN
       `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) t s = r`
       (SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_DIV_LEMMA THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`t:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`] o check (fun th ->
      can (find_term ((=) fmul)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN
  ASM_REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
    `modular_ring (k0:B ring) v N`;
    `t:((1->num)->B)#((1->num)->B)->bool`;
    `r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`] LAURENT_RED_LOC_SPEC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
      MATCH_MP_TAC MODULAR_RING_SUBSET_INTEGRAL_COEFFS THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[GSYM MODULAR_RED_LOC_HOM] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`;
    `t:((1->num)->B)#((1->num)->B)->bool`] MODULAR_RED_LOC_HOM_MEM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MODULAR_LOCALIZED]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field (k:A ring) N)
        ==> x IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET; x0_function_field;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_field (k:A ring)`;
    `laurent_coeffmap (k0:B ring,k:A ring) red s`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The restriction of a place of level N q to the functions of level N.      *)
(* ------------------------------------------------------------------------- *)

(* The restriction U of a place W of level N q is a place of level N; the    *)
(* ramification index e of W over U is positive, and ord_W z = e ord_U z     *)
(* for a function z of level N (CURVE_ORD_RESTRICT at the first map of       *)
(* level N, which is the inclusion).                                         *)
let X0NQ_ORD_RESTRICT = prove
 (`!(k0:B ring) (hq:real->B) N q W z.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
     ~(N = 0) /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0) W /\
     z IN ring_carrier(modular_function_field_bar k0 hq N)
     ==> curve_place (k0,modular_function_field_bar k0 hq N)
           (laurent_const k0)
           {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                hecke_alpha_bar k0 N q x IN W} /\
         0 < ramification_index
              (subring_generated (modular_function_field_bar k0 hq N)
                {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                     hecke_alpha_bar k0 N q x IN W},
               subring_generated
                (modular_function_field_bar k0 hq (N * q)) W)
              (hecke_alpha_bar k0 N q)
              {y | y IN W /\
                   (y = ring_0(modular_function_field_bar k0 hq (N * q)) \/
                    ~(ring_inv (modular_function_field_bar k0 hq (N * q)) y
                      IN W))} /\
         curve_ord (modular_function_field_bar k0 hq (N * q)) W z =
         &(ramification_index
              (subring_generated (modular_function_field_bar k0 hq N)
                {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                     hecke_alpha_bar k0 N q x IN W},
               subring_generated
                (modular_function_field_bar k0 hq (N * q)) W)
              (hecke_alpha_bar k0 N q)
              {y | y IN W /\
                   (y = ring_0(modular_function_field_bar k0 hq (N * q)) \/
                    ~(ring_inv (modular_function_field_bar k0 hq (N * q)) y
                      IN W))}) *
         curve_ord (modular_function_field_bar k0 hq N)
           {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                hecke_alpha_bar k0 N q x IN W} z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_HECKE_ALPHA_BAR_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `hecke_alpha_bar (k0:B ring) N q`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`] CURVE_PLACE_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)
        ==> (hecke_alpha_bar k0 N q y IN W <=>
             y IN {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                       hecke_alpha_bar k0 N q x IN W})`
  ASSUME_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (modular_function_field_bar (k0:B ring) hq (N * q)) W z =
    curve_ord (modular_function_field_bar k0 hq (N * q)) W
      (hecke_alpha_bar k0 N q z)`
  SUBST1_TAC THENL [REWRITE_TAC[hecke_alpha_bar]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`] CURVE_RAMIFICATION_INDEX_POS);
    MATCH_MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`] CURVE_ORD_RESTRICT)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The slot of level N at a place of level N.                                *)
(* ------------------------------------------------------------------------- *)

(* Let the place map sp have coordinates and carry divisors to divisors.     *)
(* For a place U0 of level N there is a function t of the localized modular  *)
(* ring of level N whose reduction has order 1 at sp U0 and which has a      *)
(* simple zero at U0 and neither zero nor pole at the other places over      *)
(* sp U0: a coordinate at sp U0 minus its value at U0; its divisor is        *)
(* effective over sp U0 and its image has coefficient 1 there.               *)
let X0NQ_COORDINATE_SLOT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) U0.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        valuation_subring k0 v /\ field k /\ algebraically_closed_field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!U. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) U
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp U)) /\
        place_spec_has_coordinates k k0 hq N v red sp /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) U0
        ==> ?t. t IN ring_carrier(modular_function_field_bar k0 hq N) /\
                t IN modular_localized (k0,k) v red N /\
                curve_ord (x0_function_field k N) (sp U0)
                  (modular_red_loc_hom (k0,k) v red N t) = &1 /\
                (!U. curve_place (k0,modular_function_field_bar k0 hq N)
                                 (laurent_const k0) U /\
                     sp U = sp U0
                     ==> curve_ord (modular_function_field_bar k0 hq N) U t =
                         if U = U0 then &1 else &0)`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let is_lt th =
    try fst(dest_const(fst(strip_comb(concl th)))) = "int_lt"
    with Failure _ -> false in
  let u0 = `U0:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let spu = mk_comb(
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`,u0) in
  let ffk = `x0_function_field (k:A ring) N` in
  let ffl = `modular_function_field_bar (k0:B ring) hq N` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP th (ASSUME
   `curve_place (k0:B ring,modular_function_field_bar k0 hq N)
                (laurent_const k0) U0`))) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; spu]
    X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC spu o
    GEN_REWRITE_RULE I [PLACE_SPEC_HAS_COORDINATES]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((1->num)->B)#((1->num)->B)->bool`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  FIRST_ASSUM(MP_TAC o SPEC u0 o check (fun th ->
    is_forall(concl th) && can (find_term is_exists) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    SUBRING_HOMOMORPHISM_LAWS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN `!a:B. a IN v ==> a IN ring_carrier k0` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) subring_of k0` THEN
    REWRITE_TAC[subring_of] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a0:B) IN ring_carrier k0 /\ (red:B->A) a0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN ring_carrier k
        ==> laurent_const (k:A ring) d IN ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `g = modular_red_loc_hom (k0:B ring,k:A ring) v red N t` THEN
  SUBGOAL_THEN `(red:B->A) a0 = c` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `~(g = laurent_const (k:A ring) c) /\
      ~(g = laurent_const k ((red:B->A) a0))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_eq(concl th) && rand(concl th) = `&1:int`));
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_lt th && has "x0_function_field" th))] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; CURVE_ORD_0] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; spu;
                   `g:((1->num)->A)#((1->num)->A)->bool`; `c:A`]
      CURVE_EVAL_EQ_CONST) THEN
    MP_TAC(ISPECL [`k:A ring`; ffk; `laurent_const (k:A ring)`; spu;
                   `g:((1->num)->A)#((1->num)->A)->bool`; `(red:B->A) a0`]
      CURVE_EVAL_EQ_CONST) THEN
    ASM_SIMP_TAC[INT_OF_NUM_LT; ARITH] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `k:A ring`;
                 `red:B->A`] MODULAR_AFFINEBASE_SUBSET_MODULAR_LOCALIZED) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `k:A ring`;
                 `red:B->A`] MODULAR_RED_LOC_HOM_AFFINEBASE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
    `modular_ring (k0:B ring) v N`] LAURENT_LOCALIZED_AT_KER_SUBRING) THEN
  ASM_SIMP_TAC[GSYM MODULAR_LOCALIZED;
               MODULAR_RING_SUBSET_INTEGRAL_COEFFS] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `laurent_const (k0:B ring) a0 IN modular_localized (k0,k:A ring) v red N`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `modular_ring (k0:B ring) v N SUBSET
      modular_localized (k0,k:A ring) v red N` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[MODULAR_RING] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const (k0:B ring) a0 IN
    ring_carrier(modular_function_field_bar k0 hq N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k0:B ring`; ffl; `laurent_const (k0:B ring)`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC
   `t0 = ring_sub (modular_function_field_bar (k0:B ring) hq N) t
                  (laurent_const k0 a0)` THEN
  SUBGOAL_THEN
   `(t0:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(modular_function_field_bar k0 hq N)`
  ASSUME_TAC THENL [EXPAND_TAC "t0" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t0:((1->num)->B)#((1->num)->B)->bool) IN
    modular_localized (k0,k:A ring) v red N`
  ASSUME_TAC THENL
   [EXPAND_TAC "t0" THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                RING_SUB_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_red_loc_hom (k0:B ring,k:A ring) v red N t0 =
    ring_sub (x0_function_field k N) g (laurent_const k c)`
  ASSUME_TAC THENL
   [EXPAND_TAC "t0" THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                x0_function_field; RING_SUB_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL
     [`subring_generated (laurent_field (k0:B ring))
         (modular_localized (k0,k:A ring) v red N)`;
      `laurent_field (k:A ring)`;
      `modular_red_loc_hom (k0:B ring,k:A ring) v red N`]
     RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`t:((1->num)->B)#((1->num)->B)->bool`;
      `laurent_const (k0:B ring) a0`]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_SUB_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!U. curve_place (k0:B ring,modular_function_field_bar k0 hq N)
                    (laurent_const k0) U /\
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->A)#((1->num)->A)->bool)->bool)) U = sp U0
        ==> (t0:((1->num)->B)#((1->num)->B)->bool) IN U`
  ASSUME_TAC THENL
   [X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` o check (fun th ->
        is_forall(concl th) && can (find_term is_exists) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k0:B ring`; ffl; `laurent_const (k0:B ring)`;
                   `U:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_const (k0:B ring) a IN U /\ laurent_const k0 a0 IN U /\
      laurent_const k0 a IN ring_carrier(modular_function_field_bar k0 hq N)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`k0:B ring`; ffl; `laurent_const (k0:B ring)`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub (modular_function_field_bar (k0:B ring) hq N) t
               (laurent_const k0 a) IN U`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k0:B ring`; ffl; `laurent_const (k0:B ring)`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_SUB; INT_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:((1->num)->B)#((1->num)->B)->bool) IN U` ASSUME_TAC
    THENL
     [SUBGOAL_THEN
       `t = ring_add (modular_function_field_bar (k0:B ring) hq N)
              (ring_sub (modular_function_field_bar k0 hq N) t
                        (laurent_const k0 a))
              (laurent_const k0 a)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE
         `ring_add (r:X ring) (ring_sub r x y) y = x`];
        MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EXPAND_TAC "t0" THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(t0 = ring_0(modular_function_field_bar (k0:B ring) hq N)) /\
    ring_sub (x0_function_field k N) g (laurent_const (k:A ring) c) IN
    ring_carrier(x0_function_field k N) /\
    ~(ring_sub (x0_function_field k N) g (laurent_const (k:A ring) c) =
      ring_0(x0_function_field k N))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN CONJ_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_lt th && has "modular_function_field_bar" th)) THEN
      ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ASM_REWRITE_TAC[curve_has_principal_divisors] THEN
  DISCH_THEN(MP_TAC o SPEC `t0:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`t0:((1->num)->B)#((1->num)->B)->bool`;
           `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`; spu] o
    GEN_REWRITE_RULE I [PLACE_SPEC_REDUCES_DIVISORS]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. ~(dest_frag
           (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) x = &0)
        ==> curve_place (k0:B ring,modular_function_field_bar k0 hq N)
                        (laurent_const k0) x`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (has "free_abelian_group")) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`; spu; u0]
   FRAG_IMAGE_COEFF_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
      DISCH_TAC THEN
      ASM_CASES_TAC
       `dest_frag (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) x =
        &0`
      THENL [ASM_REWRITE_TAC[INT_LE_REFL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `curve_place (k0:B ring,modular_function_field_bar k0 hq N)
                    (laurent_const k0) x`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`k0:B ring`; ffl; `laurent_const (k0:B ring)`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_lt th && has "modular_function_field_bar" th)) THEN
      INT_ARITH_TAC];
    STRIP_TAC] THEN
  EXISTS_TAC `t0:((1->num)->B)#((1->num)->B)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP th (ASSUME
   `curve_place (k0:B ring,modular_function_field_bar k0 hq N)
                (laurent_const k0) U`))]) THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The slot function at a place of level N q.                                *)
(* ------------------------------------------------------------------------- *)

(* For a place W0 of level N q with first reduction y there is a function e  *)
(* of w1 (the slot of level N at the restriction U0 of W0) whose first       *)
(* residue has order 1 at y, which is regular at every place over y, has     *)
(* at W0 the ramification index of W0 over U0 as its order, and order 0 at   *)
(* the places over y that do not restrict to U0.                             *)
let X0NQ_CUSP_INFTY_SLOT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 W0.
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
     curve_place (k0,modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0) W0
     ==> ?e. e IN w1 /\
             ~(iota(r1 e) = ring_0(x0_function_field k N)) /\
             curve_ord (x0_function_field k N)
               (place_spec_reduce_fst k0 hq N q sp W0) (iota(r1 e)) = &1 /\
             (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                              (laurent_const k0) W /\
                  place_spec_reduce_fst k0 hq N q sp W =
                  place_spec_reduce_fst k0 hq N q sp W0
                  ==> &0 <= curve_ord
                             (modular_function_field_bar k0 hq (N * q)) W e) /\
             &1 <= curve_ord (modular_function_field_bar k0 hq (N * q)) W0 e /\
             (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                              (laurent_const k0) W /\
                  place_spec_reduce_fst k0 hq N q sp W =
                  place_spec_reduce_fst k0 hq N q sp W0 /\
                  ~({x | x IN ring_carrier
                               (modular_function_field_bar k0 hq N) /\
                         hecke_alpha_bar k0 N q x IN W} =
                    {x | x IN ring_carrier
                               (modular_function_field_bar k0 hq N) /\
                         hecke_alpha_bar k0 N q x IN W0})
                  ==> curve_ord
                       (modular_function_field_bar k0 hq (N * q)) W e = &0) /\
             curve_ord (modular_function_field_bar k0 hq (N * q)) W0 e =
             &(ramification_index
                (subring_generated (modular_function_field_bar k0 hq N)
                  {x | x IN ring_carrier
                              (modular_function_field_bar k0 hq N) /\
                       hecke_alpha_bar k0 N q x IN W0},
                 subring_generated
                  (modular_function_field_bar k0 hq (N * q)) W0)
                (hecke_alpha_bar k0 N q)
                {y | y IN W0 /\
                     (y = ring_0(modular_function_field_bar k0 hq (N * q)) \/
                      ~(ring_inv (modular_function_field_bar k0 hq (N * q)) y
                        IN W0))})`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let tv = `t:((1->num)->B)#((1->num)->B)->bool` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let w0 = `W0:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let u0 = `U0:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let rw =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_alpha_bar k0 N q x IN
         (W:(((1->num)->B)#((1->num)->B)->bool)->bool)}` in
  let SLOT_TAC w r =
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; w; tv]
      X0NQ_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC r o check (fun th ->
      is_forall(concl th) && has "COND" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRY COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_RZERO; INT_OF_NUM_LE; INT_POS;
                    INT_LE_REFL; LE_0; ARITH_RULE `1 <= e <=> 0 < e`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[place_spec_reduce_fst] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [place_specialization]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; w0;
                 `ring_0(modular_function_field_bar (k0:B ring) hq N)`]
    X0NQ_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `U0 = {x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
              hecke_alpha_bar k0 N q x IN W0}` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `red:B->A`;
    `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`; u0]
   X0NQ_COORDINATE_SLOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN tv STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_LEVEL_FST) THEN ASM_REWRITE_TAC[] THEN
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
  EXISTS_TAC tv THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC wv THEN STRIP_TAC THEN SLOT_TAC wv rw;
    SLOT_TAC w0 u0;
    X_GEN_TAC wv THEN STRIP_TAC THEN SLOT_TAC wv rw;
    SLOT_TAC w0 u0]);;

(* ------------------------------------------------------------------------- *)
(* The regularity on the infinity side over a place that is not affine.      *)
(* ------------------------------------------------------------------------- *)

(* If f in w1 is regular at the places of the infinity side whose first      *)
(* reduction is y = Frobenius u, y not affine, then the first residue of f   *)
(* is regular at y. CHART_FIBRE_SPLIT_SIDE with the regularity on all        *)
(* places over y (X0NQ_CUSP_REGULAR_WHOLE) and the factors: at a place of    *)
(* the infinity side the slot function; at a place P0 of the zero side       *)
(* t - t(P0), t = j(q^q)/j^q, whose value at P0 lies in the maximal ideal    *)
(* of v.                                                                     *)
let X0NQ_CUSP_REGULAR_INFTY = prove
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
        ~is_affine_geom_place k N (frob_on_places_geom_level k q N u)
        ==> !f. f IN w1 /\
                (!W. curve_place
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W /\
                     place_spec_reduce_fst k0 hq N q sp W =
                     frob_on_places_geom_level k q N u /\
                     prolong_tuple_is_infty_side k k0 hq N q v red W
                     ==> f IN W)
                ==> iota(r1 f) IN frob_on_places_geom_level k q N u`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let p0 = `P0:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let ffl = `modular_function_field_bar (k0:B ring) hq (N * q)` in
  let ffk = `x0_function_field (k:A ring) N` in
  let tt = `prolong_tuple_t_infty (k0:B ring) hq N q` in
  let ee =
   `ring_sub (modular_function_field_bar (k0:B ring) hq (N * q))
      (prolong_tuple_t_infty k0 hq N q)
      (laurent_const k0
        (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
           (laurent_const k0)
           (P0:(((1->num)->B)#((1->num)->B)->bool)->bool)
           (prolong_tuple_t_infty k0 hq N q)))` in
  let ior =
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)) o
    (r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))` in
  let FACTOR_TAC =
    X_GEN_TAC p0 THEN DISCH_TAC THEN
    USE_THEN "SD" (MP_TAC o SPEC p0) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_CASES_TAC
     `(P0:(((1->num)->B)#((1->num)->B)->bool)->bool) IN d1` THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(INST [p0,`W0:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        (SPEC_ALL X0NQ_CUSP_INFTY_SLOT)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:((1->num)->B)#((1->num)->B)->bool`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `e:((1->num)->B)#((1->num)->B)->bool` THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      USE_THEN "SD" (fun th -> ASM_SIMP_TAC[th]);
      UNDISCH_TAC
       `~((P0:(((1->num)->B)#((1->num)->B)->bool)->bool) IN d1)` THEN
      EXPAND_TAC "d1" THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "SIDES" (MP_TAC o SPEC p0) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k0:B ring`; ffl; `laurent_const (k0:B ring)`; `v:B->bool`; ffk;
        `laurent_const (k:A ring) o (red:B->A)`;
        `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`; ior;
        `sd:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`; tt; p0]
       CHART_FIBRE_FACTOR_AT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THEN GEN_TAC THEN
        DISCH_TAC THEN USE_THEN "SD" (fun th -> ASM_SIMP_TAC[th]);
        REWRITE_TAC[o_THM] THEN STRIP_TAC] THEN
      EXISTS_TAC ee THEN ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_CUSP_REGULAR_WHOLE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "RW") THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_RESIDUE_T) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
                       ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0NQ_RESIDUE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o check (fun th ->
    concl th = mk_comb(`field:(((1->num)->A)#((1->num)->A)->bool)ring->bool`,
                       ffk))) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
    MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                 `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ORD_1 o check
    (has "frob_on_places_geom_level")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_SELF o check (fun th ->
    has "frob_on_places_geom_level" th && has "curve_place" th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `v:B->bool`; `m:B->bool`; `red:B->A`;
                 `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                     ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                 `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag
                         ->bool)->
                        (((((1->num)->A)#((1->num)->A)->bool)->bool)frag
                         ->bool)`] X0NQ_CUSP_FIBRE_SIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "SIDES") THEN
  ABBREV_TAC `y = frob_on_places_geom_level (k:A ring) q N u` THEN
  ABBREV_TAC
   `sd = {W | curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                          (laurent_const k0) W /\
              place_spec_reduce_fst k0 hq N q
               (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                   ((((1->num)->A)#((1->num)->A)->bool)->bool)) W = y}` THEN
  ABBREV_TAC
   `d1 = {W | prolong_tuple_is_infty_side (k:A ring) (k0:B ring) hq N q v
              red W}` THEN
  SUBGOAL_THEN
   `!P. P IN sd
        ==> curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) P /\
            curve_place_degree (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) P = 1 /\
            place_spec_reduce_fst k0 hq N q
             (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                 ((((1->num)->A)#((1->num)->A)->bool)->bool)) P = y /\
            prolong_tuple_t_infty k0 hq N q IN P`
  (LABEL_TAC "SD") THENL
   [EXPAND_TAC "sd" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
      ASM_REWRITE_TAC[MULT_EQ_0];
      USE_THEN "SIDES" (MP_TAC o
        SPEC `P:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; ffl; `laurent_const (k0:B ring)`; `v:B->bool`; ffk;
    `laurent_const (k:A ring) o (red:B->A)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`; ior;
    `subring_generated (x0_function_field (k:A ring) N)
       (y:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `sd:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`;
    `d1:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`]
   CHART_FIBRE_SPLIT_SIDE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "SD" (fun th ->
        ASM_SIMP_TAC[th]);
      X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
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
        DISCH_THEN(MP_TAC o
          SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "SD" (fun th -> ASM_SIMP_TAC[th])];
      X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
      USE_THEN "RW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXPAND_TAC "sd" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      FACTOR_TAC];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MAP_EVERY EXPAND_TAC ["sd"; "d1"] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; o_THM; GSYM CONJ_ASSOC]]);;

the_interface := mg_x0model_cusplaw2_saved_interface;;
type_invention_error := mg_x0model_cusplaw2_saved_tie;;
