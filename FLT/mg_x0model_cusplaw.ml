(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the cusp law at        *)
(* infinity of a prolongation tuple over the place map of a fibre model with *)
(* cusp chart.                                                               *)
(*                                                                           *)
(* k0 is an algebraic closure of the rationals, v a valuation ring of k0     *)
(* over q with residue map red onto an algebraically closed field k of       *)
(* characteristic q, (redbar,iota,(w1,r1),(w2,r2)) a prolongation tuple      *)
(* (FLT/modcurve_prolongtuple.ml) and sp the place map of the fibre model.   *)
(* A place W of level N q has the first reduction R1 W, a place of the       *)
(* residue curve; over a place y that is not affine every W is cuspidal, on  *)
(* the infinity side (t = j(q^q)/j^q has a value that reduces to 1) or on    *)
(* the zero side (the same for t' = j/j(q^q)^q). The cusp law at infinity    *)
(* says: for f in w1 and w2 with nonzero residues, the orders of f at the    *)
(* places of the infinity side over y add up to the order at y of the first  *)
(* residue of f.                                                             *)
(*                                                                           *)
(* The proof runs as follows.                                                *)
(*  - t and t' are quotients of series with coefficients in v; the           *)
(*    Atkin-Lehner involution exchanges them; their first residues are 1 and *)
(*    j^(1-q^2), their second residues j^(1-q^2) and 1.                      *)
(*  - On the zero side over y the value of t lies in the maximal ideal of v  *)
(*    (CURVE_PLACE_SMALL_VALUE), so t minus that value is a function of w1   *)
(*    with first residue 1 that vanishes at the place.                       *)
(*  - E = t' - 1 is a unit at y for the first prolongation and lies in the   *)
(*    maximal ideal of the second; t - 1 is the mirror. For f in w1 regular  *)
(*    at every place over y, some E^n f lies in w2                           *)
(*    (REGULAR_PROLONGATION_POW_ABSORB), E^(n+1) f + (t - 1) is a unit of    *)
(*    both prolongations, and the sum law (X0NQ_REDUCE_FST_DIVISOR) gives    *)
(*    that the first residue of f is regular at y                            *)
(*    (CHART_FIBRE_REGULAR_OF_SUM).                                          *)
(*  - With the factors t - a on the zero side and the pullbacks of the       *)
(*    coordinates of level N on the infinity side, CHART_FIBRE_SPLIT_SIDE    *)
(*    gives the regularity for functions regular on the infinity side alone, *)
(*    and CHART_FIBRE_DEGREE_INDUCT the degree law there, for every f in w1  *)
(*    with nonzero first residue.                                            *)
(* ========================================================================= *)

let mg_x0model_cusplaw_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvemultidegree.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/atkinlehnerunitseries.ml";;
type_invention_error := false;;
needs "FLT/heckefibregeompic0.ml";;
type_invention_error := false;;
needs "FLT/modcurve_coeffsmul.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placewidth.ml";;
type_invention_error := false;;
needs "FLT/modcurve_residuejfun.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_fibres.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/nodecoeffdvr.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/curveannulus.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveattached.ml";;
type_invention_error := false;;
needs "FLT/modcurve_nodeordgen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobaffine.ml";;
type_invention_error := false;;
needs "FLT/modcurve_affineorjneg.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/valuation_dim.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_normred.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_localized.ml";;
type_invention_error := false;;
prioritize_num();;
needs "FLT/mg_x0model_chartbase.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
(* Priorities and flag as mg_fibremodel_pifin_coeffred.ml set them here. *)
let mg_x0model_cusplaw_saved_tie_1 = !type_invention_error;;
type_invention_error := false;;
needs "FLT/fibremodelpifin_state.ml";;
(* Priorities and flag as mg_fibremodel_pifin_coeffred.ml set them here. *)
type_invention_error := mg_x0model_cusplaw_saved_tie_1;;
needs "FLT/modcurve_cosetslice.ml";;
needs "FLT/modcurve_gaussvaluation.ml";;
needs "FLT/modcurve_affinebaseinfcoeffs_state.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_real();;
needs "FLT/fibremodelpiinf_state.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sides.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_frame.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_kronecker.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_cuspsides.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sumlaw.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_absorb_base.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
type_invention_error := true;;

let mg_x0model_cusplaw_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* A regular prolongation stays one when its residue field is replaced by an *)
(* isomorphic field; the new residue map of the constants need only agree    *)
(* with the composite on v.                                                  *)
let REGULAR_PROLONGATION_COMPOSE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r (fb':D ring) (i:C->D) s'.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        field fb /\ field fb' /\ ring_homomorphism (fb,fb') i /\
        IMAGE i (ring_carrier fb) = ring_carrier fb' /\
        (!a. a IN v ==> s' a = i(s a))
        ==> regular_prolongation (k,l) h v (fb',s') (w,i o r) /\
            (!x. x IN ring_carrier fb
                 ==> (i x = ring_0 fb' <=> x = ring_0 fb))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism (fb,fb') (i:C->D)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`fb:C ring`; `fb':D ring`; `i:C->D`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 fb:C`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier fb ==> ((i:C->D) x = ring_0 fb' <=> x = ring_0 fb)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN w ==> (r:B->C) x IN ring_carrier fb` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (r:B->C) w = ring_carrier fb` THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[o_THM; IMAGE_o] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `fb:C ring` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[]]);;

(* Two regular prolongations with a common set sd of places on which the SUM *)
(* of the two degree laws holds. If e is a unit at y1 for the first and lies *)
(* in the maximal ideal of the second, e' the other way round, both regular  *)
(* on sd, and powers of e bring every function into w2, then a function of   *)
(* w1 that is regular on sd has a residue that is regular at y1.             *)
let CHART_FIBRE_REGULAR_OF_SUM = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 w2 r2 (kb:C ring) y1 y2 sd e e'.
        regular_prolongation (k,l) h v (fb,s) (w1,r1) /\
        regular_prolongation (k,l) h v (fb,s) (w2,r2) /\
        curve_place (kb,fb) I y1 /\
        (!P. P IN sd ==> curve_place (k,l) h P) /\
        (!f. f IN w1 /\ f IN w2 /\
             ~(r1 f = ring_0 fb) /\ ~(r2 f = ring_0 fb)
             ==> isum {P | P IN sd /\ ~(curve_ord l P f = &0)}
                      (\P. curve_ord l P f) =
                 curve_ord fb y1 (r1 f) + curve_ord fb y2 (r2 f)) /\
        e IN w1 /\ e IN w2 /\ ~(r1 e = ring_0 fb) /\ r2 e = ring_0 fb /\
        curve_ord fb y1 (r1 e) = &0 /\ (!P. P IN sd ==> e IN P) /\
        e' IN w1 /\ e' IN w2 /\ r1 e' = ring_0 fb /\ ~(r2 e' = ring_0 fb) /\
        curve_ord fb y2 (r2 e') = &0 /\ (!P. P IN sd ==> e' IN P) /\
        (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
             ==> ?n. ring_mul l (ring_pow l e n) f IN w2)
        ==> !f. f IN w1 /\ (!P. P IN sd ==> f IN P) ==> r1 f IN y1`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`] CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y1:C->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ASM_CASES_TAC `(r1:B->C) f = ring_0 fb` THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l /\ ~(f = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:B` o check (has "?")) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN
   `(r1:B->C) e IN ring_carrier fb /\ r1(f:B) IN ring_carrier fb /\
    ring_pow fb (r1 e) n IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul fb ((r1:B->C) e)
               (ring_mul fb (ring_pow fb (r1 e) n) (r1 f)) = ring_0 fb) /\
    curve_ord fb y1
      (ring_mul fb ((r1:B->C) e)
                   (ring_mul fb (ring_pow fb (r1 e) n) (r1 f))) =
    curve_ord fb y1 (r1(f:B)) /\
    ring_mul fb ((r1:B->C) e)
                (ring_mul fb (ring_pow fb (r1 e) n) (r1 f)) IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`kb:C ring`; `fb:C ring`; `I:C->C`; `y1:C->bool`; `(r1:B->C) e`;
      `ring_mul fb (ring_pow fb ((r1:B->C) e) n) (r1 f)`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL
     [`kb:C ring`; `fb:C ring`; `I:C->C`; `y1:C->bool`;
      `ring_pow fb ((r1:B->C) e) n`; `(r1:B->C) f`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL
     [`kb:C ring`; `fb:C ring`; `I:C->C`; `y1:C->bool`; `(r1:B->C) e`;
      `n:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (e:B) n) f IN w1 /\
    (r1:B->C)(ring_mul l (ring_pow l e n) f) =
    ring_mul fb (ring_pow fb (r1 e) n) (r1 f)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN sd ==> ring_mul l (ring_pow l e n) f IN P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(P:B->bool) subring_of l` ASSUME_TAC THENL
     [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ALL_TAC] THEN
  ABBREV_TAC `g0:B = ring_mul l (ring_pow l e n) f` THEN
  ABBREV_TAC
   `pr:C = ring_mul fb (r1(e:B)) (ring_mul fb (ring_pow fb (r1 e) n) (r1 f))`
  THEN
  SUBGOAL_THEN
   `?g:B. g IN w1 /\ g IN w2 /\ (r1:B->C) g = pr /\ (r2:B->C) g = r2 e' /\
          (!P. P IN sd ==> g IN P)`
  (X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_add l (ring_mul l (e:B) g0) e'` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_ADD_RZERO];
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO];
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(e:B) IN P /\ g0 IN P /\ e' IN P /\ P subring_of l`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
      ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:B` o check (has "isum")) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two prolongations of a tuple with the function field of the residue   *)
(* curve over k as residue field.                                            *)
(* ------------------------------------------------------------------------- *)

(* The map iota of a tuple is onto the function field of level N over k,     *)
(* when the residue maps of v are onto kr and onto k.                        *)
let X0NQ_TUPLE_IOTA_ONTO = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
        field k /\ field kr /\ ~(N = 0) /\
        IMAGE res v = ring_carrier kr /\ IMAGE red v = ring_carrier k /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2))
        ==> IMAGE iota (ring_carrier(x0_function_field_full kr N)) =
            ring_carrier(x0_function_field k N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROLONGATION_TUPLE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(laurent_field (kr:C ring)) /\ field(laurent_field (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`kr:C ring`; `k:A ring`; `redbar:C->A`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism (laurent_field kr,laurent_field k)
      (laurent_coeffmap (kr:C ring,k:A ring) redbar)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (kr:C ring)`; `laurent_field (k:A ring)`;
                   `laurent_coeffmap (kr:C ring,k:A ring) redbar`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (laurent_field (kr:C ring))`) THEN
    REWRITE_TAC[RING_1] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `ring_carrier(x0_function_field_full (k:A ring) N)` THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_SUBSET_FULL] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `IMAGE (laurent_coeffmap (kr:C ring,k:A ring) redbar)
          (ring_carrier(x0_function_field_full kr N))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN ASM_SMT_TAC[]] THEN
  REWRITE_TAC[x0_function_field_full] THEN
  MP_TAC(ISPECL
   [`laurent_field (kr:C ring)`; `laurent_field (k:A ring)`;
    `laurent_coeffmap (kr:C ring,k:A ring) redbar`;
    `IMAGE (laurent_const (kr:C ring)) (ring_carrier kr) UNION
     {x | ?d. ~(d = 0) /\ d divides N /\
              x = laurent_qexpand kr d (modular_jq kr)}`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[MC_X0_FULL_GENS; FIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:A`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `?a:B. a IN v /\ (red:B->A) a = c` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (red:B->A) v = ring_carrier k` THEN
      UNDISCH_TAC `(c:A) IN ring_carrier k` THEN SET_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `laurent_const (kr:C ring) ((res:B->C) a)` THEN
    SUBGOAL_THEN `(res:B->C) a IN ring_carrier kr` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (res:B->C) v = ring_carrier kr` THEN
      UNDISCH_TAC `(a:B) IN v` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `laurent_qexpand (kr:C ring) d (modular_jq kr)` THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP_QEXPAND] THEN ASM_SMT_TAC[]]);;

(* The function fields of the residue curve are fields.                      *)
let X0NQ_RESIDUE_FIELDS = prove
 (`!(k:A ring) N.
        field k
        ==> field(x0_function_field k N) /\
            field(x0_function_field_full k N) /\
            (!c. c IN ring_carrier k
                 ==> laurent_const k c IN
                     ring_carrier(x0_function_field_full k N))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[x0_function_field; x0_function_field_full] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
  ASM_SIMP_TAC[MC_X0_FULL_GENS] THEN REWRITE_TAC[IN_UNION] THEN
  DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

(* Both prolongations of a tuple are regular prolongations with residue      *)
(* field the function field of level N over k and residue maps iota o r1,    *)
(* iota o r2; iota is injective.                                             *)
let X0NQ_TUPLE_REGPRO = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
        field k /\ field kr /\ ~(N = 0) /\
        IMAGE res v = ring_carrier kr /\ IMAGE red v = ring_carrier k /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2))
        ==> regular_prolongation
             (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) v
             (x0_function_field k N,laurent_const k o red) (w1,iota o r1) /\
            regular_prolongation
             (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) v
             (x0_function_field k N,laurent_const k o red) (w2,iota o r2) /\
            (!x. x IN ring_carrier(x0_function_field_full kr N)
                 ==> (iota x = ring_0(x0_function_field k N) <=>
                      x = ring_0(x0_function_field_full kr N)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_IOTA_ONTO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0NQ_RESIDUE_FIELDS) THEN
  MP_TAC(ISPECL [`kr:C ring`; `N:num`] X0NQ_RESIDUE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a:B. a IN v
          ==> (laurent_const (k:A ring) o (red:B->A)) a =
              iota((laurent_const (kr:C ring) o (res:B->C)) a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(res:B->C) a IN ring_carrier kr` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (res:B->C) v = ring_carrier kr` THEN
      UNDISCH_TAC `(a:B) IN v` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field_full (kr:C ring) N`;
    `laurent_const (kr:C ring) o (res:B->C)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`;
    `x0_function_field (k:A ring) N`;
    `iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`;
    `laurent_const (k:A ring) o (red:B->A)`]
   REGULAR_PROLONGATION_COMPOSE) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field_full (kr:C ring) N`;
    `laurent_const (kr:C ring) o (res:B->C)`;
    `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`;
    `x0_function_field (k:A ring) N`;
    `iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)`;
    `laurent_const (k:A ring) o (red:B->A)`]
   REGULAR_PROLONGATION_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The functions t = j(q^q)/j^q and t' = j/j(q^q)^q of level N q.            *)
(* ------------------------------------------------------------------------- *)

(* j, j(q^q), t and t' lie in the field of level N q; j and j(q^q) are not   *)
(* constants; t j^q = j(q^q) and t' j(q^q)^q = j.                            *)
let X0NQ_T_BASICS = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0)
        ==> field(modular_function_field_bar k0 hq (N * q)) /\
            modular_jbar k0 hq IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            modular_jnbar k0 hq q IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(modular_jbar k0 hq =
              ring_0(modular_function_field_bar k0 hq (N * q))) /\
            ~(modular_jnbar k0 hq q =
              ring_0(modular_function_field_bar k0 hq (N * q))) /\
            (!c. c IN ring_carrier k0
                 ==> ~(modular_jbar k0 hq = laurent_const k0 c)) /\
            (!c. c IN ring_carrier k0
                 ==> ~(modular_jnbar k0 hq q = laurent_const k0 c)) /\
            prolong_tuple_t_infty k0 hq N q IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            prolong_tuple_t_zero k0 hq N q IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ring_mul (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_infty k0 hq N q)
              (ring_pow (modular_function_field_bar k0 hq (N * q))
                 (modular_jbar k0 hq) q) = modular_jnbar k0 hq q /\
            ring_mul (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_zero k0 hq N q)
              (ring_pow (modular_function_field_bar k0 hq (N * q))
                 (modular_jnbar k0 hq q) q) = modular_jbar k0 hq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  REWRITE_TAC[PROLONG_TUPLE_T_INFTY; PROLONG_TUPLE_T_ZERO] THEN
  SUBGOAL_THEN
   `modular_jbar (k0:B ring) hq = modular_jq k0 /\
    modular_jnbar k0 hq q = laurent_qexpand k0 q (modular_jq k0)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFMAP;
                 MODULAR_JQ_COEFFMAP_QEXPAND];
    ALL_TAC] THEN
  MP_TAC(last(CONJUNCTS(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    X0NQ_BAR_FIELD_OPS))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_JBAR_IN_BASE_CHANGE) THEN
  ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JQ_COEFFMAP;
               GSYM modular_function_field_bar] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `modular_jq (k0:B ring)`] X0NQ_HECKE_BAR_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_const k0 (ring_0 k0:B) =
    ring_0(modular_function_field_bar k0 hq (N * q))`
  ASSUME_TAC THENL
   [REWRITE_TAC[X0NQ_BAR_FIELD_OPS] THEN
    ASM_SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k0
         ==> ~(modular_jq (k0:B ring) = laurent_const k0 c)) /\
    (!c. c IN ring_carrier k0
         ==> ~(laurent_qexpand k0 q (modular_jq (k0:B ring)) =
               laurent_const k0 c))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_JQ_NOT_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(modular_jq (k0:B ring) =
      ring_0(modular_function_field_bar k0 hq (N * q))) /\
    ~(laurent_qexpand k0 q (modular_jq (k0:B ring)) =
      ring_0(modular_function_field_bar k0 hq (N * q)))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_qexpand k0 q (modular_jq (k0:B ring))`;
    `ring_pow (modular_function_field_bar (k0:B ring) hq (N * q))
              (modular_jq k0) q`] FIELD_DIV_BASICS) THEN
  MP_TAC(ISPECL
   [`modular_function_field_bar (k0:B ring) hq (N * q)`;
    `modular_jq (k0:B ring)`;
    `ring_pow (modular_function_field_bar (k0:B ring) hq (N * q))
              (laurent_qexpand k0 q (modular_jq k0)) q`]
   FIELD_DIV_BASICS) THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]);;

(* The Atkin-Lehner involution of level N q exchanges j and j(q^q), and so   *)
(* t and t'.                                                                 *)
let X0NQ_ATKIN_LEHNER_T = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ ~(q divides N)
        ==> atkin_lehner_bar k0 hq N q (modular_jbar k0 hq) =
            modular_jnbar k0 hq q /\
            atkin_lehner_bar k0 hq N q (modular_jnbar k0 hq q) =
            modular_jbar k0 hq /\
            atkin_lehner_bar k0 hq N q (prolong_tuple_t_infty k0 hq N q) =
            prolong_tuple_t_zero k0 hq N q /\
            atkin_lehner_bar k0 hq N q (prolong_tuple_t_zero k0 hq N q) =
            prolong_tuple_t_infty k0 hq N q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_T_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ABBREV_TAC `al = atkin_lehner_bar (k0:B ring) hq N q` THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (modular_function_field_bar k0 hq (N * q),
      modular_function_field_bar k0 hq (N * q))
     (al:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN
    MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[GSYM ring_automorphism] THEN
    MATCH_MP_TAC(ISPECL
     [`laurent_const (k0:B ring)`;
      `atkin_lehner_bar (k0:B ring) hq N q`; `k0:B ring`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`]
     GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
      X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. (al:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->B)#((1->num)->B)->bool)) (al x) = x`
  ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN GEN_TAC THEN
    MATCH_MP_TAC ATKIN_LEHNER_BAR_INVOLUTION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(al:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) (modular_jbar k0 hq) =
    modular_jnbar k0 hq q`
  ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                   `modular_jbar (k0:B ring) hq`]
      X0NQ_ATKIN_LEHNER_BAR_ALPHA) THEN
    ASM_SIMP_TAC[modular_function_field_bar; MODULAR_JBAR_IN_BASE_CHANGE] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFMAP;
                 MODULAR_JQ_COEFFMAP_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(al:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) (modular_jnbar k0 hq q) =
    modular_jbar k0 hq`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (modular_function_field_bar (k0:B ring) hq (N * q))
             (modular_jbar k0 hq) q IN
    ring_carrier(modular_function_field_bar k0 hq (N * q))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(al:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))
      (prolong_tuple_t_infty k0 hq N q) = prolong_tuple_t_zero k0 hq N q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `ring_pow (modular_function_field_bar (k0:B ring) hq (N * q))
                (modular_jnbar k0 hq q) q`] THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `al:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)`]
     RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL
     [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `al:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)`]
     RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`modular_jbar (k0:B ring) hq`; `q:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`prolong_tuple_t_infty (k0:B ring) hq N q`;
      `ring_pow (modular_function_field_bar (k0:B ring) hq (N * q))
                (modular_jbar k0 hq) q`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* j and j(q^q) are integers of the first prolongation; their residues, read *)
(* in the function field over k, are j and j^q.                              *)
let X0NQ_TUPLE_RESIDUE_J = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ v subring_of k0 /\
        field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        field kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2))
        ==> modular_jbar k0 hq IN w1 /\ modular_jnbar k0 hq q IN w1 /\
            iota(r1(modular_jbar k0 hq)) = modular_jq k /\
            iota(r1(modular_jnbar k0 hq q)) =
            ring_pow (x0_function_field k N) (modular_jq k) q /\
            modular_jq k IN ring_carrier(x0_function_field k N) /\
            ~(modular_jq k = ring_0(x0_function_field k N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_T_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(CONJ (el 1 (CONJUNCTS th))
                                             (el 2 (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `q:num`]
    MODULAR_JBAR_JNBAR_IN_LAURENT_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `k:A ring`;
                 `red:B->A`; `q:num`]
    MODULAR_JBAR_JNBAR_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field_full (kr:C ring) N`;
    `laurent_const (kr:C ring) o (res:B->C)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)`] CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 5 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `modular_jbar (k0:B ring) hq IN w1 /\
    (r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) (modular_jbar k0 hq) =
    laurent_coeffmap (k0,kr) (res:B->C) (modular_jbar k0 hq) /\
    modular_jnbar k0 hq q IN w1 /\
    r1 (modular_jnbar k0 hq q) =
    laurent_coeffmap (k0,kr) res (modular_jnbar k0 hq q)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `kr:C ring`; `k:A ring`; `v:B->bool`;
                 `res:B->C`; `redbar:C->A`; `red:B->A`;
                 `modular_jbar (k0:B ring) hq`]
    LAURENT_COEFFMAP_INTEGRAL_COMPOSE) THEN
  MP_TAC(ISPECL [`k0:B ring`; `kr:C ring`; `k:A ring`; `v:B->bool`;
                 `res:B->C`; `redbar:C->A`; `red:B->A`;
                 `modular_jnbar (k0:B ring) hq q`]
    LAURENT_COEFFMAP_INTEGRAL_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow (x0_function_field (k:A ring) N) = ring_pow (laurent_field k) /\
    ring_0 (x0_function_field (k:A ring) N) = ring_0 (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED;
                CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
      (r1 (modular_jbar (k0:B ring) hq)) = modular_jq k`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) (modular_jbar k0 hq)` th) THEN
      ASSUME_TAC th) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
      (r1 (modular_jnbar (k0:B ring) hq q)) =
    ring_pow (x0_function_field k N) (modular_jq k) q`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)) (modular_jnbar k0 hq q)` th) THEN
      ASSUME_TAC th) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[MODULAR_JQ_QEXPAND_CHAR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MODULAR_JQ_NONZERO] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* t and t' are integers of both prolongations. In the function field over k *)
(* the first residue of t and the second residue of t' are 1; the second     *)
(* residue of t is the first residue of t', and that is the inverse of       *)
(* j^(q^2 - 1).                                                              *)
let RING_UNIT_CANCEL_LEMMA = RING_RULE
 `!r (t:A) j x.
      t IN ring_carrier r /\ j IN ring_carrier r /\ x IN ring_carrier r /\
      ring_mul r t (ring_mul r j x) = j
      ==> ring_mul r j (ring_mul r t x) = ring_mul r j (ring_1 r)`;;

let X0NQ_TUPLE_RESIDUE_T = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ ~(q divides N) /\ v subring_of k0 /\
        field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        field kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\
        IMAGE res v = ring_carrier kr /\ IMAGE red v = ring_carrier k /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2))
        ==> prolong_tuple_t_infty k0 hq N q IN w1 /\
            prolong_tuple_t_infty k0 hq N q IN w2 /\
            prolong_tuple_t_zero k0 hq N q IN w1 /\
            prolong_tuple_t_zero k0 hq N q IN w2 /\
            iota(r1(prolong_tuple_t_infty k0 hq N q)) =
            ring_1(x0_function_field k N) /\
            iota(r2(prolong_tuple_t_zero k0 hq N q)) =
            ring_1(x0_function_field k N) /\
            iota(r2(prolong_tuple_t_infty k0 hq N q)) =
            iota(r1(prolong_tuple_t_zero k0 hq N q)) /\
            ring_mul (x0_function_field k N)
              (iota(r1(prolong_tuple_t_zero k0 hq N q)))
              (ring_pow (x0_function_field k N) (modular_jq k) (q * q - 1)) =
            ring_1(x0_function_field k N)`,
  let fmul = `ring_mul (ffk:(((1->num)->A)#((1->num)->A)->bool)ring)` in
  let MUL_LAW x y =
    FIRST_ASSUM(MP_TAC o SPECL [x; y] o check (fun th ->
      can (find_term ((=) fmul)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_T_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_T) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(prolong_tuple_t_zero (k0:B ring) hq N q IN w1
     ==> prolong_tuple_t_infty k0 hq N q IN w2 /\
         (r2:(((1->num)->B)#((1->num)->B)->bool)->
             (((1->num)->C)#((1->num)->C)->bool))
           (prolong_tuple_t_infty k0 hq N q) =
         r1 (prolong_tuple_t_zero k0 hq N q)) /\
    (prolong_tuple_t_infty (k0:B ring) hq N q IN w1
     ==> prolong_tuple_t_zero k0 hq N q IN w2 /\
         (r2:(((1->num)->B)#((1->num)->B)->bool)->
             (((1->num)->C)#((1->num)->C)->bool))
           (prolong_tuple_t_zero k0 hq N q) =
         r1 (prolong_tuple_t_infty k0 hq N q))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let cl = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
      MP_TAC(CONJ (el 7 cl) (CONJ (el 8 cl) (el 9 cl)))) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_RESIDUE_J) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0NQ_RESIDUE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN o check
   (fun th -> concl th = `field(x0_function_field (k:A ring) N)`)) THEN
  ABBREV_TAC `ffk = x0_function_field (k:A ring) N` THEN
  ABBREV_TAC `ffl = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC `jk = modular_jq (k:A ring)` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN w1 /\
        ~((iota:(((1->num)->C)#((1->num)->C)->bool)->
                (((1->num)->A)#((1->num)->A)->bool))
            ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                 (((1->num)->C)#((1->num)->C)->bool)) x) = ring_0 ffk)
        ==> ring_inv ffl x IN w1`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `ffl:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`; `v:B->bool`;
      `ffk:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `laurent_const (k:A ring) o (red:B->A)`;
      `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
             (((1->num)->A)#((1->num)->A)->bool)) o
       (r1:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->C)#((1->num)->C)->bool))`;
      `x:((1->num)->B)#((1->num)->B)->bool`] CHART_FIBRE_REGPRO_UNIT) THEN
    ASM_REWRITE_TAC[o_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow ffl (modular_jbar (k0:B ring) hq) q IN w1 /\
    ring_pow ffl (modular_jnbar (k0:B ring) hq q) q IN w1 /\
    (iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
      (r1 (ring_pow ffl (modular_jbar (k0:B ring) hq) q)) =
    ring_pow ffk jk q /\
    iota (r1 (ring_pow ffl (modular_jnbar (k0:B ring) hq q) q)) =
    ring_pow ffk (ring_pow ffk jk q) q /\
    ring_pow ffk jk q IN ring_carrier ffk /\
    ~(ring_pow ffk jk q = ring_0 ffk) /\
    ring_pow ffk jk (q * q - 1) IN ring_carrier ffk`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv ffl (ring_pow ffl (modular_jbar (k0:B ring) hq) q) IN w1 /\
    ring_inv ffl (ring_pow ffl (modular_jnbar (k0:B ring) hq q) q) IN w1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prolong_tuple_t_infty (k0:B ring) hq N q IN w1 /\
    prolong_tuple_t_zero (k0:B ring) hq N q IN w1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PROLONG_TUPLE_T_INFTY; PROLONG_TUPLE_T_ZERO; ring_div] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
      (r1 (prolong_tuple_t_infty (k0:B ring) hq N q)) = ring_1 ffk`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`ffk:(((1->num)->A)#((1->num)->A)->bool)ring`;
                          `ring_pow ffk (jk:((1->num)->A)#((1->num)->A)->bool)
                                    q`] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID] THEN
    MUL_LAW `prolong_tuple_t_infty (k0:B ring) hq N q`
            `ring_pow ffl (modular_jbar (k0:B ring) hq) q` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul ffk
      ((iota:(((1->num)->C)#((1->num)->C)->bool)->
             (((1->num)->A)#((1->num)->A)->bool))
         (r1 (prolong_tuple_t_zero (k0:B ring) hq N q)))
      (ring_pow ffk jk (q * q - 1)) = ring_1 ffk`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`ffk:(((1->num)->A)#((1->num)->A)->bool)ring`;
                          `jk:((1->num)->A)#((1->num)->A)->bool`] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL] THEN
    MATCH_MP_TAC RING_UNIT_CANCEL_LEMMA THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul ffk jk (ring_pow ffk jk (q * q - 1)) =
      ring_pow ffk (ring_pow ffk (jk:((1->num)->A)#((1->num)->A)->bool) q) q`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_POW] THEN
      REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> SUC(n - 1) = n`) THEN
      ASM_REWRITE_TAC[MULT_EQ_0];
      ALL_TAC] THEN
    MUL_LAW `prolong_tuple_t_zero (k0:B ring) hq N q`
            `ring_pow ffl (modular_jnbar (k0:B ring) hq q) q` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The units at a place of the residue curve that is not affine.             *)
(* ------------------------------------------------------------------------- *)

(* A place is a place over its own ring, with the identity as structure      *)
(* map.                                                                      *)
let CURVE_PLACE_SELF = prove
 (`!k l (h:A->B) w.
        curve_place (k,l) h w ==> curve_place (subring_generated l w,l) I w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_place; I_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring];
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]]);;

(* At a place y of the residue curve that is not affine j has a pole; so an  *)
(* inverse tq of a positive power of j vanishes at y and tq - 1 is a unit  *)
(* at y.                                                                     *)
let X0NQ_PLACE_NOT_AFFINE_UNIT = prove
 (`!(k:A ring) N y tq m.
        field k /\ ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        ~(is_affine_geom_place k N y) /\
        modular_jq k IN ring_carrier(x0_function_field k N) /\
        tq IN ring_carrier(x0_function_field k N) /\ ~(m = 0) /\
        ring_mul (x0_function_field k N) tq
          (ring_pow (x0_function_field k N) (modular_jq k) m) =
        ring_1(x0_function_field k N)
        ==> ~(ring_sub (x0_function_field k N) tq
                (ring_1(x0_function_field k N)) =
              ring_0(x0_function_field k N)) /\
            curve_ord (x0_function_field k N) y
              (ring_sub (x0_function_field k N) tq
                 (ring_1(x0_function_field k N))) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`;
                 `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    IS_AFFINE_GEOM_PLACE_OR_ORD_JQ_LT_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `ffk = x0_function_field (k:A ring) N` THEN
  ABBREV_TAC `jk = modular_jq (k:A ring)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN o check
   (fun th -> concl th =
      `field(ffk:(((1->num)->A)#((1->num)->A)->bool)ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_SELF) THEN
  SUBGOAL_THEN
   `~(ring_1 ffk:((1->num)->A)#((1->num)->A)->bool = ring_0 ffk)`
  ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(jk:((1->num)->A)#((1->num)->A)->bool = ring_0 ffk)`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `curve_ord ffk y
        (ring_0 ffk:((1->num)->A)#((1->num)->A)->bool) < &0` THEN
    REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow ffk (jk:((1->num)->A)#((1->num)->A)->bool) m IN
    ring_carrier ffk /\ ~(ring_pow ffk jk m = ring_0 ffk)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(tq:((1->num)->A)#((1->num)->A)->bool = ring_0 ffk)`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul ffk (ring_0 ffk)
        (ring_pow ffk (jk:((1->num)->A)#((1->num)->A)->bool) m) =
      ring_1 ffk` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < curve_ord ffk y (tq:((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `ffk:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `laurent_const (k:A ring)`;
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `tq:((1->num)->A)#((1->num)->A)->bool`;
      `ring_pow ffk (jk:((1->num)->A)#((1->num)->A)->bool) m`]
     CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ffk:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `laurent_const (k:A ring)`;
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `jk:((1->num)->A)#((1->num)->A)->bool`; `m:num`] CURVE_ORD_POW) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ffk:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `laurent_const (k:A ring)`;
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool`] CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&m:int`;
      `--(curve_ord ffk y (jk:((1->num)->A)#((1->num)->A)->bool))`]
     INT_LT_MUL) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ; INT_MUL_RNEG] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CHART_FIBRE_ORD_SUB_CONST THEN
  EXISTS_TAC `subring_generated ffk
               (y:(((1->num)->A)#((1->num)->A)->bool)->bool)` THEN
  ASM_SIMP_TAC[RING_1] THEN
  MATCH_MP_TAC CURVE_ORD_1 THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `laurent_const (k:A ring)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The places of level N q over a place of the residue curve that is not     *)
(* affine.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* Such a place W is on the infinity side or on the zero side; t and t' are  *)
(* regular at W; on the zero side the value of t lies in v and reduces to 0. *)
let X0NQ_CUSP_FIBRE_SIDES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        ~(q divides N) /\ IMAGE red v = ring_carrier k /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        ~is_affine_geom_place k N (place_spec_reduce_fst k0 hq N q sp W)
        ==> prolong_tuple_t_infty k0 hq N q IN W /\
            prolong_tuple_t_zero k0 hq N q IN W /\
            (prolong_tuple_is_infty_side k k0 hq N q v red W \/
             prolong_tuple_is_zero_side k k0 hq N q v red W) /\
            (prolong_tuple_is_zero_side k k0 hq N q v red W
             ==> curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) W (prolong_tuple_t_infty k0 hq N q)
                 IN v /\
                 red(curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                       (laurent_const k0) W
                       (prolong_tuple_t_infty k0 hq N q)) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(SPEC_ALL X0NQ_CUSPIDAL_OF_REDUCE_FST_NOT_AFFINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_INFTY_OR_ZERO_SIDE_OF_CUSPIDAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_T_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    X0NQ_RESIDUE_MAP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?mm. q * q = SUC mm /\ ~(mm = 0)`
  (X_CHOOSE_THEN `mm:num` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `q * q - 1` THEN
    MP_TAC(SPECL [`2`; `q:num`; `2`; `q:num`] LE_MULT2) THEN
    ASM_SIMP_TAC[PRIME_GE_2] THEN
    SPEC_TAC(`q * q`,`n:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(prolong_tuple_is_infty_side k k0 hq N q v (red:B->A) W
     ==> prolong_tuple_t_infty k0 hq N q IN W /\
         prolong_tuple_t_zero k0 hq N q IN W) /\
    (prolong_tuple_is_zero_side k k0 hq N q v (red:B->A) W
     ==> prolong_tuple_t_infty k0 hq N q IN W /\
         prolong_tuple_t_zero k0 hq N q IN W /\
         curve_eval (k0,modular_function_field_bar k0 hq (N * q))
           (laurent_const k0) W (prolong_tuple_t_infty k0 hq N q) IN v /\
         red(curve_eval (k0,modular_function_field_bar k0 hq (N * q))
               (laurent_const k0) W
               (prolong_tuple_t_infty k0 hq N q)) = ring_0 k)`
  MP_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[]] THEN
  REWRITE_TAC[PROLONG_TUPLE_IS_INFTY_SIDE; PROLONG_TUPLE_IS_ZERO_SIDE;
              PROLONG_TUPLE_IS_CUSPIDAL; PROLONG_TUPLE_IS_CUSPIDAL_SND] THEN
  CONJ_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`; `v:B->bool`; `k:A ring`; `red:B->A`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `modular_jbar (k0:B ring) hq`; `modular_jnbar (k0:B ring) hq q`;
      `prolong_tuple_t_zero (k0:B ring) hq N q`;
      `prolong_tuple_t_infty (k0:B ring) hq N q`; `q:num`; `mm:num`]
     CURVE_PLACE_SMALL_VALUE) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`; `v:B->bool`; `k:A ring`; `red:B->A`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `modular_jnbar (k0:B ring) hq q`; `modular_jbar (k0:B ring) hq`;
      `prolong_tuple_t_infty (k0:B ring) hq N q`;
      `prolong_tuple_t_zero (k0:B ring) hq N q`; `q:num`; `mm:num`]
     CURVE_PLACE_SMALL_VALUE) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sum law over the places of level N q with a given first reduction.    *)
(* ------------------------------------------------------------------------- *)

(* For a function f that is a unit of both prolongations the orders of f at  *)
(* the places W with first reduction Frobenius u add up to the order of the  *)
(* first residue at Frobenius u plus the order of the second residue at u.   *)
let X0NQ_SUM_LAW_ISUM = prove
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
        curve_place (k,x0_function_field k N) (laurent_const k) u
        ==> !f. f IN w1 /\ f IN w2 /\
                ~(iota(r1 f) = ring_0(x0_function_field k N)) /\
                ~(iota(r2 f) = ring_0(x0_function_field k N))
                ==> isum {W | W IN
                               {W | curve_place
                                     (k0,modular_function_field_bar k0 hq
                                           (N * q)) (laurent_const k0) W /\
                                    place_spec_reduce_fst k0 hq N q sp W =
                                    frob_on_places_geom_level k q N u} /\
                              ~(curve_ord
                                 (modular_function_field_bar k0 hq (N * q))
                                 W f = &0)}
                         (\W. curve_ord
                               (modular_function_field_bar k0 hq (N * q))
                               W f) =
                    curve_ord (x0_function_field k N)
                      (frob_on_places_geom_level k q N u) (iota(r1 f)) +
                    curve_ord (x0_function_field k N) u (iota(r2 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
      (ring_0(x0_function_field_full (kr:C ring) N)) =
    ring_0(x0_function_field (k:A ring) N) /\
    f IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q)) /\
    ((r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))
       (ring_0(modular_function_field_bar (k0:B ring) hq (N * q))) =
     ring_0(x0_function_field_full (kr:C ring) N))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let cl = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
      MP_TAC(MATCH_MP CHART_FIBRE_REGPRO_RING (el 4 cl)) THEN
      MP_TAC(el 2 cl)) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)) f =
      ring_0(x0_function_field_full (kr:C ring) N)) /\
    ~((r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)) f =
      ring_0(x0_function_field_full (kr:C ring) N)) /\
    ~(f = ring_0(modular_function_field_bar (k0:B ring) hq (N * q)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; curve_has_principal_divisors] THEN
  DISCH_THEN(MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(SPEC_ALL X0NQ_REDUCE_FST_DIVISOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[FREE_ABELIAN_GROUP] o check (fun th ->
    can (find_term (fun t ->
      is_const t && fst(dest_const t) = "free_abelian_group")) (concl th)))
  THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; frag_support] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{W | (curve_place (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const (k0:B ring)) W /\
          place_spec_reduce_fst k0 hq N q
            (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                ((((1->num)->A)#((1->num)->A)->bool)->bool)) W =
          frob_on_places_geom_level (k:A ring) q N u) /\
         ~(curve_ord (modular_function_field_bar k0 hq (N * q)) W f = &0)} =
    {W | ~(dest_frag
            (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) W = &0) /\
         place_spec_reduce_fst k0 hq N q sp W =
         frob_on_places_geom_level k q N u}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The regularity over a place that is not affine.                           *)
(* ------------------------------------------------------------------------- *)

(* The functions t' - 1 and t - 1 in both prolongations: the first is a unit *)
(* of the first with residue tq - 1, tq the first residue of t', and lies in *)
(* the maximal ideal of the second; the second is the mirror.                *)
let X0NQ_CUSP_UNITS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0) /\ ~(q divides N) /\ v subring_of k0 /\
        field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        field kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\
        IMAGE res v = ring_carrier kr /\ IMAGE red v = ring_carrier k /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2))
        ==> ring_sub (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_zero k0 hq N q)
              (ring_1(modular_function_field_bar k0 hq (N * q))) IN w1 /\
            ring_sub (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_zero k0 hq N q)
              (ring_1(modular_function_field_bar k0 hq (N * q))) IN w2 /\
            ring_sub (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_infty k0 hq N q)
              (ring_1(modular_function_field_bar k0 hq (N * q))) IN w1 /\
            ring_sub (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_infty k0 hq N q)
              (ring_1(modular_function_field_bar k0 hq (N * q))) IN w2 /\
            iota(r1(ring_sub (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_zero k0 hq N q)
              (ring_1(modular_function_field_bar k0 hq (N * q))))) =
            ring_sub (x0_function_field k N)
              (iota(r1(prolong_tuple_t_zero k0 hq N q)))
              (ring_1(x0_function_field k N)) /\
            iota(r2(ring_sub (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_zero k0 hq N q)
              (ring_1(modular_function_field_bar k0 hq (N * q))))) =
            ring_0(x0_function_field k N) /\
            iota(r1(ring_sub (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_infty k0 hq N q)
              (ring_1(modular_function_field_bar k0 hq (N * q))))) =
            ring_0(x0_function_field k N) /\
            iota(r2(ring_sub (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_infty k0 hq N q)
              (ring_1(modular_function_field_bar k0 hq (N * q))))) =
            ring_sub (x0_function_field k N)
              (iota(r1(prolong_tuple_t_zero k0 hq N q)))
              (ring_1(x0_function_field k N)) /\
            iota(r1(prolong_tuple_t_zero k0 hq N q)) IN
            ring_carrier(x0_function_field k N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_RESIDUE_T) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0NQ_RESIDUE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_REGPRO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP CHART_FIBRE_REGPRO_RING (CONJUNCT1(CONJUNCT2 th))) THEN
    MP_TAC(MATCH_MP CHART_FIBRE_REGPRO_RING (CONJUNCT1 th))) THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `ffk = x0_function_field (k:A ring) N` THEN
  ABBREV_TAC `ffl = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  SUBGOAL_THEN
   `ring_1 ffk IN ring_carrier
      (ffk:(((1->num)->A)#((1->num)->A)->bool)ring) /\
    (iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))
      (r1 (prolong_tuple_t_zero (k0:B ring) hq N q)) IN ring_carrier ffk`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_REFL]);;

(* THE REGULARITY OVER A PLACE THAT IS NOT AFFINE, for every function of the *)
(* first prolongation: if f in w1 is regular at every place of level N q     *)
(* whose first reduction is the place y = Frobenius u, y not affine, then    *)
(* the first residue of f is regular at y.                                   *)
let X0NQ_CUSP_REGULAR_WHOLE = prove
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
        ==> !f. f IN w1 /\
                (!W. curve_place
                      (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W /\
                     place_spec_reduce_fst k0 hq N q sp W =
                     frob_on_places_geom_level k q N u
                     ==> f IN W)
                ==> iota(r1 f) IN frob_on_places_geom_level k q N u`,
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
  MP_TAC(SPEC_ALL X0NQ_SUM_LAW_ISUM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `m:B->bool`]
    X0NQ_VALUATION_DIVIDES_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0NQ_RESIDUE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                 `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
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
  MP_TAC(ISPECL [`k:A ring`; `N:num`;
                 `frob_on_places_geom_level (k:A ring) q N u`;
                 `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))
                    (r1 (prolong_tuple_t_zero (k0:B ring) hq N q))`;
                 `q * q - 1`] X0NQ_PLACE_NOT_AFFINE_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`;
                 `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))
                    (r1 (prolong_tuple_t_zero (k0:B ring) hq N q))`;
                 `q * q - 1`] X0NQ_PLACE_NOT_AFFINE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `v:B->bool`; `m:B->bool`; `red:B->A`;
                 `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                     ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                 `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag
                         ->bool)->
                        (((((1->num)->A)#((1->num)->A)->bool)->bool)frag
                         ->bool)`] X0NQ_CUSP_FIBRE_SIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_SELF o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "frob_on_places_geom_level")) (concl th))) THEN
  ABBREV_TAC `ffk = x0_function_field (k:A ring) N` THEN
  ABBREV_TAC `ffl = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC `y = frob_on_places_geom_level (k:A ring) q N u` THEN
  ABBREV_TAC
   `ee = ring_sub ffl (prolong_tuple_t_zero (k0:B ring) hq N q)
                      (ring_1 ffl)` THEN
  ABBREV_TAC
   `ee' = ring_sub ffl (prolong_tuple_t_infty (k0:B ring) hq N q)
                       (ring_1 ffl)` THEN
  ABBREV_TAC
   `sd = {W | curve_place (k0:B ring,ffl) (laurent_const k0) W /\
              place_spec_reduce_fst k0 hq N q
               (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                   ((((1->num)->A)#((1->num)->A)->bool)->bool)) W = y}` THEN
  SUBGOAL_THEN
   `(!P. P IN sd ==> curve_place (k0:B ring,ffl) (laurent_const k0) P) /\
    (!P. P IN sd ==> ee IN P) /\ (!P. P IN sd ==> ee' IN P)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sd" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXPAND_TAC ["ee"; "ee'"] THEN
    REPEAT STRIP_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier ffl /\ ~(f = ring_0 ffl)
        ==> ?n. ring_mul ffl
                  (ring_pow ffl (ee:((1->num)->B)#((1->num)->B)->bool) n) f
                IN w2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k0:B ring`; `ffl:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`; `v:B->bool`;
      `ffk:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `laurent_const (k:A ring) o (red:B->A)`;
      `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
             (((1->num)->A)#((1->num)->A)->bool)) o
       (r2:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->C)#((1->num)->C)->bool))`]
     REGULAR_PROLONGATION_POW_ABSORB) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING o check (fun th ->
      can (find_term ((=) `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`))
          (concl th))) THEN
    REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `ffl:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `ffk:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `laurent_const (k:A ring) o (red:B->A)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `(iota:(((1->num)->C)#((1->num)->C)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)) o
     (r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))`;
    `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `(iota:(((1->num)->C)#((1->num)->C)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)) o
     (r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))`;
    `subring_generated ffk
       (y:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `sd:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`;
    `ee:((1->num)->B)#((1->num)->B)->bool`;
    `ee':((1->num)->B)#((1->num)->B)->bool`]
   CHART_FIBRE_REGULAR_OF_SUM) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  EXPAND_TAC "sd" THEN REWRITE_TAC[IN_ELIM_THM]);;

the_interface := mg_x0model_cusplaw_saved_interface;;
type_invention_error := mg_x0model_cusplaw_saved_tie;;
