(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the ramification       *)
(* indices of all places of level N q over a place b of level N add up to    *)
(* 1 + q.                                                                    *)
(*                                                                           *)
(* X0NQ_CUSP_INDEX_SUM: for the slot t of level N at b                       *)
(* (X0NQ_CUSP_SLOT_OVER_PLACE) the order at a place W over y = sp b is the   *)
(* ramification index of W if W restricts to b and 0 otherwise; t lies in    *)
(* both valuation rings of the tuple, its first residue has order 1 at y     *)
(* and its second residue, the q-expansion T -> T^q of the first, has order  *)
(* q at the place u with Frobenius u = y; the sum law of the two charts on   *)
(* the places over y gives the sum 1 + q. The membership in the second       *)
(* valuation ring and the second residue of a function of level N are        *)
(* X0NQ_TUPLE_LEVEL_BOTH (FLT/mg_x0model_strict_base.ml).                    *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_cusplaw3_sum_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_cusplaw3_base.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_strict_base.ml";;
type_invention_error := true;;

let mg_x0model_cusplaw3_sum_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The indices over b add up to 1 + q.                                       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CUSP_INDEX_SUM = prove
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
         ==> isum {W | curve_place
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) W /\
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
                                             hq (N * q)) y IN W))})) =
             &1 + &q`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  let tv = `t:((1->num)->B)#((1->num)->B)->bool` in
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool` in
  let rt = `modular_red_loc_hom (k0:B ring,k:A ring) v red N t` in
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
  let FACTS_TAC =
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; wv; tv]
      X0NQ_ORD_RESTRICT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC wv o check (fun th ->
      is_forall(concl th) && has "COND" th)) in
  MP_TAC X0NQ_TUPLE_LEVEL_BOTH THEN
  DISCH_THEN(LABEL_TAC "LB") THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebraic_extension(rational_field,k0) (hq:real->B)` THEN
    REWRITE_TAC[algebraic_extension; field_extension; ring_monomorphism] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_CUSP_SLOT_OVER_PLACE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN tv STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "LB" (MP_TAC o SPEC_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
  SUBGOAL_THEN oq ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `q:num`; `N:num`;
      `u:(((1->num)->A)#((1->num)->A)->bool)->bool`; rt]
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
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_SUM_LAW_ISUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC tv) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC isum_eq THEN REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC wv THENL
   [EQ_TAC THEN STRIP_TAC THENL
     [FACTS_TAC THEN REWRITE_TAC[place_spec_reduce_fst] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_OF_NUM_EQ; LT_NZ];
      FACTS_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN FACTS_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

the_interface := mg_x0model_cusplaw3_sum_saved_interface;;
type_invention_error := mg_x0model_cusplaw3_sum_saved_tie;;
