(* ========================================================================= *)
(* The converse of the mirabolic unfolding (Langlands-Tunnell; the reduction *)
(* and the exhaustion).                                                      *)
(*                                                                           *)
(* Notation as in FLT/cbd_rs_unfold.ml: for ft >= 0 Borel on GL2 of the      *)
(* adeles, left invariant under GL2(k), and qr >= 0 Borel on pairs of adeles *)
(* the folded integrand is F(gx,t) = ft(z(t) gx) * (sum over the nonzero     *)
(* rows (a1,a2) of k of qr(t (a1,a2) gx)) on (slab domain) x dom, and the    *)
(* unfolded integrand is U(x,u,t,v) = ft(n(x) z(u) d(t) v) * qr((0,u) v) /   *)
(* |t| on mu1 = BOX x (mi x ((mi on dom) x mK)). RS_MIRABOLIC_UNFOLD says:   *)
(* U integrable ==> F integrable and INT F = c0 * INT U. This file proves    *)
(*                                                                           *)
(*   RS_MIRABOLIC_UNFOLD_CONVERSE   if the sums of qr over the nonzero rows  *)
(*       converge and F is integrable, then U is integrable.                 *)
(*                                                                           *)
(* Proof. (1) The reduction, RS_MIRABOLIC_UNFOLD_CONVERSE_REDUCTION: the     *)
(* statement holds if there are sets om n in GL2 of the adeles and cs n in   *)
(* the pairs of adeles with: om n Borel, left invariant under GL2(k),        *)
(* increasing, covering GL2 of the adeles; cs n Borel, increasing,           *)
(* containing every row (0,u) v (u an idele, v in the maximal compact        *)
(* subgroup) for large n; and for all Borel fa, qa >= 0 and all n the        *)
(* unfolded integrand of the TRUNCATIONS                                     *)
(*         fa_n = fa on om n INTER {fa <= n}, 0 elsewhere,                   *)
(*         qa_n = qa on cs n INTER {qa <= n}, 0 elsewhere                    *)
(* is integrable on mu1. For then the truncations are Borel, nonnegative,    *)
(* increasing in n, and fa_n is invariant (RSUB_TRUNC_FACTS);                *)
(* RS_MIRABOLIC_UNFOLD at (ft_n,qr_n) gives INT U_n = INT F_n / c0 <=        *)
(* INT F / c0 (RSUB_FOLDED_LE: F_n <= F); U_n increases to U at every point  *)
(* of mu1 (RSUB_MU1_CARRIER), so that U is integrable by monotone            *)
(* convergence (MEASURE_REAL_INTEGRAL_POS_MONOTONE).                         *)
(* (2) The exhaustion, RSUC_EXHAUSTION: om n = the matrices with 1/(n+1) <=  *)
(* |det| <= n+1 (RSUC_BAND_EXISTS) and cs n = the lower rows of the n-th set *)
(* of a compact exhaustion of GL2 of the adeles (RSUC_ROWS_EXISTS). If       *)
(* (0,u) v is the lower row of gx in a compact set W, then gx v^-1 lies in   *)
(* the compact set W KMAX^-1 and has the lower row (0,u), and h |-> h22 is   *)
(* continuous from the upper triangular matrices to the ideles: so u lies in *)
(* a compact set of ideles (RSUC_ROW_IDELE_COMPACT) and 1/bd <= |u| <= bd.   *)
(* On the band |det| = |u|^2 |t| then confines |t| to a band of dom, which   *)
(* has finite measure (IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE), and   *)
(* bounds 1/|t|: the truncated integrand is measurable                       *)
(* (RSUC_UNFOLDED_MEASURABLE), bounded, and vanishes off a rectangle of      *)
(* finite measure (RSUC_UNFOLDED_BOUNDED_INTEGRABLE, RSUC_TRUNC_INTEGRABLE). *)
(*                                                                           *)
(* The file needs FLT/cbd_rs_unfold.ml only. The first section holds         *)
(* general lemmas; the other lemmas have the prefix RSUB_ (the reduction) or *)
(* RSUC_ (the exhaustion).                                                   *)
(* ========================================================================= *)


let cbd_rs_unfold_converse_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_rs_unfold.ml";;
type_invention_error := true;;

let cbd_rs_unfold_converse_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Abbreviations of two types, for this file only (removed at its end): the  *)
(* adeles of k and the 2 x 2 matrices of adeles.                             *)

new_type_abbrev("rsub_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("rsub_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;

(* A conversion that turns a paired lambda into an ordinary one with FST and *)
(* SND.                                                                      *)

let rsuc_unpair_conv tm =
  if is_abs tm || not(is_gabs tm) then failwith "rsuc_unpair_conv" else
  let vs,_ = dest_gabs tm in
  let p = variant (frees tm) (mk_var("p",type_of vs)) in
  let rec tup v t =
    if is_pair v then
      let a,b = dest_pair v in
      mk_pair(tup a (mk_icomb(`FST:C#D->C`,t)),
              tup b (mk_icomb(`SND:C#D->D`,t)))
    else t in
  let tp = tup vs p in
  let th1 = GEN_BETA_CONV(mk_comb(tm,tp))
  and th2 = AP_TERM tm (REWRITE_CONV[PAIR] tp) in
  TRANS (SYM(ETA_CONV(mk_abs(p,mk_comb(tm,p)))))
        (ABS p (TRANS (SYM th2) th1));;


(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The sublevel sets of a Borel real function are Borel, and so is the       *)
(* function cut off outside a Borel set and above a level.                   *)
(* ------------------------------------------------------------------------- *)

let BOREL_IN_REAL_SUBLEVEL = prove
 (`!top (f:A->real) b.
        borel_measurable_map (top,euclidean) (lift o f)
        ==> borel_in top {x | x IN topspace top /\ f x <= b}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[borel_measurable_map] THEN
  DISCH_THEN(MP_TAC o SPEC `{y:real^1 | drop y <= b}` o CONJUNCT2) THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM; LIFT_DROP] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
  REWRITE_TAC[GSYM CLOSED_IN; drop; CLOSED_HALFSPACE_COMPONENT_LE]);;

let BOREL_MEASURABLE_MAP_REAL_CASES_SUBLEVEL = prove
 (`!top s (f:A->real) b.
        borel_in top s /\ borel_measurable_map (top,euclidean) (lift o f)
        ==> borel_measurable_map (top,euclidean)
              (lift o (\x. if x IN s INTER
                                   {x | x IN topspace top /\ f x <= b}
                           then f x else &0))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_CASES_ZERO THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BOREL_IN_INTER THEN
  ASM_SIMP_TAC[BOREL_IN_REAL_SUBLEVEL]);;

(* ------------------------------------------------------------------------- *)
(* Compact sets of a Hausdorff space are Borel; a positive continuous real   *)
(* function is bounded above and away from 0 on a compact set.               *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_IMP_BOREL_IN = prove
 (`!(top:A topology) s.
        hausdorff_space top /\ compact_in top s ==> borel_in top s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
  MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[]);;

let CONTINUOUS_MAP_POS_BOUNDS_ON_COMPACT = prove
 (`!(top:A topology) (f:A->real) s.
        continuous_map (top,euclideanreal) f /\
        (!x. x IN topspace top ==> &0 < f x) /\
        compact_in top s
        ==> ?b. &1 < b /\ !x. x IN s ==> inv b <= f x /\ f x <= b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?b1. !x:A. x IN s ==> abs(f x) <= b1`
   (X_CHOOSE_THEN `b1:real` (LABEL_TAC "u1"))
  THENL
   [MP_TAC(ISPECL [`top:A topology`; `euclideanreal`; `f:A->real`;
                   `s:A->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[GSYM real_compact_def] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?b2. !x:A. x IN s ==> abs(inv(f x)) <= b2`
   (X_CHOOSE_THEN `b2:real` (LABEL_TAC "u2"))
  THENL
   [MP_TAC(ISPECL [`top:A topology`; `euclideanreal`;
                   `\x:A. inv((f:A->real) x)`; `s:A->bool`]
      IMAGE_COMPACT_IN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REAL_LT_IMP_NZ];
      REWRITE_TAC[GSYM real_compact_def] THEN
      DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[real_bounded; FORALL_IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `&2 + abs b1 + abs b2` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (f:A->real) x` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "u1" (MP_TAC o SPEC `x:A`) THEN
  REMOVE_THEN "u2" (MP_TAC o SPEC `x:A`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Compact sets have finite Haar measure (a clause of radon_measure).        *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_COMPACT_IN_FINITE = prove
 (`!(G:A group) top m c.
        haar_measure G top m /\ compact_in top c ==> c IN measure_finite m`,
  REWRITE_TAC[haar_measure; radon_measure] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A measurable function with values between 0 and a constant that vanishes  *)
(* off a set of finite measure is integrable.                                *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRABLE_BOUNDED_FINITE_SUPPORT = prove
 (`!(m:A measure_space) (f:A->real) s b.
        measure_measurable m (lift o f) /\ s IN measure_finite m /\
        (!x. x IN measure_carrier m ==> &0 <= f x /\ f x <= b) /\
        (!x. x IN measure_carrier m /\ ~(x IN s) ==> f x = &0)
        ==> measure_real_integrable m f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_DOMINATED THEN
  EXISTS_TAC `\x:A. if x IN s then b:real else &0` THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* If the lower row of a 2 x 2 matrix m is u times the lower row of an       *)
(* invertible matrix v, then the lower row of m v^-1 is (0,u).               *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MUL_INV_LOWER_ROW_2 = prove
 (`!(r:A ring) u (m:A^2^2) (v:A^2^2).
        u IN ring_carrier r /\ ring_matrix r m /\ ring_matrix r v /\
        ring_unit r (ring_matrix_det r v) /\
        m$2$1 = ring_mul r u (v$2$1) /\ m$2$2 = ring_mul r u (v$2$2)
        ==> (ring_matrix_mul r m (ring_matrix_inv r v))$2$1 = ring_0 r /\
            (ring_matrix_mul r m (ring_matrix_inv r v))$2$2 = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A^2^2`] RING_MATRIX_MUL_RINV) THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A^2^2`] RING_MATRIX_INV) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w:A^2^2 = ring_matrix_inv r v` THEN
  DISCH_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `\n:A^2^2. n$2$1` th) THEN
    MP_TAC(AP_TERM `\n:A^2^2. n$2$2` th)) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(v:A^2^2)$2$1 IN ring_carrier r /\ v$2$2 IN ring_carrier r /\
    (w:A^2^2)$1$1 IN ring_carrier r /\ w$1$2 IN ring_carrier r /\
    w$2$1 IN ring_carrier r /\ w$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix r (w:A^2^2)` THEN
    UNDISCH_TAC `ring_matrix r (v:A^2^2)` THEN
    SIMP_TAC[RING_MATRIX_IN_CARRIER_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2; RING_MATRIX_1_MAT2;
               RING_MAT2_COMPONENT] THEN
  MP_TAC(INST
   [`(v:A^2^2)$2$1`,`a:A`; `(w:A^2^2)$1$1`,`b:A`; `(v:A^2^2)$2$2`,`c:A`;
    `(w:A^2^2)$2$1`,`d:A`; `(w:A^2^2)$1$2`,`e:A`; `(w:A^2^2)$2$2`,`f:A`]
   (RING_RULE
     `ring_add r (ring_mul r a e) (ring_mul r c f) = ring_1 r /\
      ring_add r (ring_mul r a b) (ring_mul r c d) = ring_0 r
      ==> ring_add r (ring_mul r (ring_mul r u a) b)
                     (ring_mul r (ring_mul r u c) d) = ring_0 r /\
          ring_add r (ring_mul r (ring_mul r u a) e)
                     (ring_mul r (ring_mul r u c) f) = (u:A)`)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* A rectangle of two sets of finite measure has finite product measure      *)
(* (the first half of PROD_MEASURE_RECTANGLE, in a form for backchaining).   *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_RECTANGLE_FINITE = prove
 (`!(m1:A measure_space) (m2:B measure_space) s t.
        s IN measure_finite m1 /\ t IN measure_finite m2
        ==> s CROSS t IN measure_finite (prod_measure m1 m2)`,
  SIMP_TAC[PROD_MEASURE_RECTANGLE]);;

(* ========================================================================= *)
(* The reduction of the converse of the mirabolic unfolding to an            *)
(* exhaustion with integrable truncations.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The truncations at the level n: of ft on om n, of qr on cs n. They are    *)
(* Borel, between 0 and the function and n, increasing in n, and the first   *)
(* is left invariant under GL2(k) as ft and om n are.                        *)
(* ------------------------------------------------------------------------- *)

let RSUB_TRUNC_FACTS = prove
 (`!(k:A ring) (om:num->rsub_gl->bool) (cs:num->rsub_ad#rsub_ad->bool)
   (ft:rsub_gl->real) (qr:rsub_ad#rsub_ad->real) n. number_field k /\ (!n.
   borel_in (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) ((om:num->rsub_gl->bool)
   n) /\ (om:num->rsub_gl->bool) n SUBSET (om:num->rsub_gl->bool) (SUC n)
   /\ (!(q:A^2^2) gx. q IN group_carrier(general_linear_group k) /\ gx IN
   group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) ==> ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_map
   (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl))) IN
   (om:num->rsub_gl->bool) n <=> gx IN (om:num->rsub_gl->bool) n))) /\ (!n.
   borel_in (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) ((cs:num->rsub_ad#rsub_ad->bool) n) /\
   (cs:num->rsub_ad#rsub_ad->bool) n SUBSET (cs:num->rsub_ad#rsub_ad->bool)
   (SUC n)) /\ borel_measurable_map ((general_linear_topology (adele_ring
   (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology),euclidean)
   (lift o (ft:rsub_gl->real)) /\ borel_measurable_map (prod_topology
   (adele_topology (k:A ring)) (adele_topology (k:A ring)),euclidean) (lift
   o (qr:rsub_ad#rsub_ad->real)) /\ (!gx. &0 <= (ft:rsub_gl->real) gx) /\
   (!pq. &0 <= (qr:rsub_ad#rsub_ad->real) pq) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group (k:A ring)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   (ft:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_map (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl))
   ((gx:rsub_gl)))) = (ft:rsub_gl->real) gx) ==> borel_measurable_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (lift o (\gx:rsub_gl. if gx IN
   (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0)) /\ borel_measurable_map (prod_topology
   (adele_topology (k:A ring)) (adele_topology (k:A ring)),euclidean) (lift
   o (\pq:rsub_ad#rsub_ad. if pq IN (cs:num->rsub_ad#rsub_ad->bool) (n)
   INTER {pq | pq IN topspace(prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)}
   then (qr:rsub_ad#rsub_ad->real) pq else &0)) /\ (!gx. &0 <=
   (\gx:rsub_gl. if gx IN (om:num->rsub_gl->bool) (n) INTER {gx | gx IN
   topspace (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx
   <= &(n)} then (ft:rsub_gl->real) gx else &0) gx /\ (\gx:rsub_gl. if gx
   IN (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0) gx <= (ft:rsub_gl->real) gx /\
   (\gx:rsub_gl. if gx IN (om:num->rsub_gl->bool) (n) INTER {gx | gx IN
   topspace (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx
   <= &(n)} then (ft:rsub_gl->real) gx else &0) gx <= &n /\ (\gx:rsub_gl.
   if gx IN (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0) gx <= (\gx:rsub_gl. if gx IN
   (om:num->rsub_gl->bool) (SUC n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(SUC n)} then
   (ft:rsub_gl->real) gx else &0) gx) /\ (!pq. &0 <= (\pq:rsub_ad#rsub_ad.
   if pq IN (cs:num->rsub_ad#rsub_ad->bool) (n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0) pq /\ (\pq:rsub_ad#rsub_ad. if pq
   IN (cs:num->rsub_ad#rsub_ad->bool) (n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0) pq <= (qr:rsub_ad#rsub_ad->real)
   pq /\ (\pq:rsub_ad#rsub_ad. if pq IN (cs:num->rsub_ad#rsub_ad->bool) (n)
   INTER {pq | pq IN topspace(prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)}
   then (qr:rsub_ad#rsub_ad->real) pq else &0) pq <= &n /\
   (\pq:rsub_ad#rsub_ad. if pq IN (cs:num->rsub_ad#rsub_ad->bool) (n) INTER
   {pq | pq IN topspace(prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)}
   then (qr:rsub_ad#rsub_ad->real) pq else &0) pq <= (\pq:rsub_ad#rsub_ad.
   if pq IN (cs:num->rsub_ad#rsub_ad->bool) (SUC n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(SUC n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0) pq) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group k) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   (\gx:rsub_gl. if gx IN (om:num->rsub_gl->bool) (n) INTER {gx | gx IN
   topspace (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx
   <= &(n)} then (ft:rsub_gl->real) gx else &0)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_map (adele_map (k:A ring))
   ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl)))) = (\gx:rsub_gl. if gx IN
   (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0) gx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["nf"; "omh"; "csh"; "bft"; "bqr"; "fpos"; "qpos"; "finv"]
        (CONJUNCTS th))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_CASES_SUBLEVEL THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_CASES_SUBLEVEL THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `gx:rsub_gl` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `(gx:rsub_gl) IN (om:num->rsub_gl->bool) (n:num) /\ gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &n` THEN
    ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
      SUBGOAL_THEN `(gx:rsub_gl) IN (om:num->rsub_gl->bool) (SUC n) /\
   (ft:rsub_gl->real) gx <= &(SUC n)`
      ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "omh" (MP_TAC o CONJUNCT1 o CONJUNCT2 o SPEC `n:num`) THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN ASM_REAL_ARITH_TAC];
        ASM_REWRITE_TAC[REAL_LE_REFL]];
      REWRITE_TAC[REAL_LE_REFL; REAL_POS] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL]];
    X_GEN_TAC `pq:rsub_ad#rsub_ad` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `(pq:rsub_ad#rsub_ad) IN (cs:num->rsub_ad#rsub_ad->bool) (n:num) /\ pq
   IN topspace(prod_topology (adele_topology (k:A ring)) (adele_topology
   (k:A ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &n` THEN
    ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
      SUBGOAL_THEN
       `(pq:rsub_ad#rsub_ad) IN (cs:num->rsub_ad#rsub_ad->bool) (SUC n) /\
   (qr:rsub_ad#rsub_ad->real) pq <= &(SUC n)`
      ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "csh" (MP_TAC o CONJUNCT2 o SPEC `n:num`) THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN ASM_REAL_ARITH_TAC];
        ASM_REWRITE_TAC[REAL_LE_REFL]];
      REWRITE_TAC[REAL_LE_REFL; REAL_POS] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL]];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A^2^2`; `gx:rsub_gl`]
      RSUA_GLOBAL_MUL_DET_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "finv" (MP_TAC o SPECL [`q:A^2^2`; `gx:rsub_gl`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "omh" (MP_TAC o SPECL [`q:A^2^2`; `gx:rsub_gl`] o
      CONJUNCT2 o CONJUNCT2 o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY]]);;

(* ------------------------------------------------------------------------- *)
(* The Haar measure of the adeles and the integral basis in the definition   *)
(* of cbd_box_measure, chosen by the choice operator, exist (the lemma       *)
(* RSWA_BOX_CHOICE of FLT/cbd_rs_whittaker.ml, which this file does not      *)
(* load).                                                                    *)
(* ------------------------------------------------------------------------- *)

let RSUB_BOX_CHOICE = prove
 (`!k:A ring. number_field k ==> haar_measure (ring_additive_group
   (adele_ring (k:A ring))) (adele_topology (k:A ring)) (@m. haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   m) /\ free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
   (extension_degree (subfield_generated k {},k) I) (@(w:num->A).
   free_basis (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A
   ring)) (extension_degree (subfield_generated (k:A ring) {},(k:A ring))
   I) (w:num->A))`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN CONV_TAC SELECT_CONV THENL
   [MATCH_MP_TAC ADELE_RING_HAAR_EXISTS;
    MATCH_MP_TAC RING_OF_INTEGERS_FREE] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The points p = (x,u,t,v) of the space of the unfolded side: the matrix    *)
(* n(x) z(u) d(t) v lies in GL2 of the adeles, u is an idele, v lies in the  *)
(* maximal compact subgroup, and the row (0,u) v is a pair of adeles.        *)
(* ------------------------------------------------------------------------- *)

let RSUB_MU1_CARRIER = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) dom (mK:rsub_gl measure_space)
   (p:rsub_ad#rsub_ad#rsub_ad#rsub_gl). number_field k /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ fundamental_domain (principal_ideles (k:A
   ring)) (ring_mul (adele_ring (k:A ring))) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ p IN measure_carrier (prod_measure
   (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool)) (mK:rsub_gl measure_space)))) ==> (ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) /\ ring_unit
   (adele_ring (k:A ring)) (FST(SND p)) /\ SND(SND(SND p)) IN
   (adelic_maximal_compact (k:A ring)) /\ (ring_mul (adele_ring (k:A ring))
   (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2)) IN topspace(prod_topology
   (adele_topology (k:A ring)) (adele_topology (k:A ring)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_box_measure] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["nf"; "hi"; "fd"; "hk"; "pc"] (CONJUNCTS th))) THEN
  MP_TAC(SPEC `k:A ring` RSUB_BOX_CHOICE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`; `(@m. haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   m)`;
                 `mK:rsub_gl measure_space`] RSUA_HAAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`; `(@m. haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   m)`;
                 `mK:rsub_gl measure_space`] RSUA_MU_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rad")
   (CONJUNCTS_THEN2 (LABEL_TAC "pic") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `(@(w:num->A). free_basis
   (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A ring))
   (extension_degree (subfield_generated (k:A ring) {},(k:A ring)) I)
   (w:num->A))`; `(@m. haar_measure (ring_additive_group(adele_ring (k:A
   ring))) (adele_topology (k:A ring)) m)`]
    ADELIC_BOX_HAAR_MEASURE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `adelic_box (k:A ring) (@(w:num->A). free_basis
   (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A ring))
   (extension_degree (subfield_generated (k:A ring) {},(k:A ring)) I)
   (w:num->A)) IN measure_sets (@m. haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   m) /\ (dom:rsub_ad->bool) IN measure_sets (mi:rsub_ad measure_space)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`; `(@m.
   haar_measure (ring_additive_group(adele_ring (k:A ring)))
   (adele_topology (k:A ring)) m)`;
                     `mK:rsub_gl measure_space`] RSUA_FACTOR_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`(adele_topology (k:A ring))`; `(@m. haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   m)`] BOREL_IN_IMP_MEASURE_SETS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [fundamental_domain])];
    ALL_TAC] THEN
  REMOVE_THEN "pc" MP_TAC THEN
  ASM_SIMP_TAC[PROD_MEASURE_CARRIER; MEASURE_SCALE_COMPONENTS;
               REAL_LT_INV_EQ; RESTRICT_MEASURE; IN_CROSS_FST_SND] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl) IN ring_carrier (adele_ring (k:A
   ring)) /\ ring_unit (adele_ring (k:A ring))
   (FST(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`(@m. haar_measure (ring_additive_group(adele_ring
   (k:A ring))) (adele_topology (k:A ring)) m)`; `adelic_box (k:A ring)
   (@(w:num->A). free_basis (integer_ring,ring_of_integers (k:A ring))
   (ring_of_int (k:A ring)) (extension_degree (subfield_generated (k:A
   ring) {},(k:A ring)) I) (w:num->A))`]
        MEASURE_SETS_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`mi:rsub_ad measure_space`; `dom:rsub_ad->bool`]
        MEASURE_SETS_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)`
  MP_TAC THENL
   [UNDISCH_TAC `(adelic_maximal_compact (k:A ring)) SUBSET group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` THEN
     REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
     [IN_GENERAL_LINEAR_GROUP; RING_MATRIX_IN_CARRIER_2])] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "pic" (MP_TAC o MATCH_MP
      CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    USE_THEN "rad" (fun th -> REWRITE_TAC
     [SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
      GSYM(CONJUNCT1(GEN_REWRITE_RULE I [radon_measure] th))]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND; IN_ELIM_THM];
    ASM_SIMP_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_ADELE_TOPOLOGY;
                 IN_CROSS] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The folded integrand is monotone in the pair of functions: for fn <= ft   *)
(* and qn <= qr (all nonnegative, the sums for qr convergent) the folded     *)
(* integrand of (fn,qn) is at most that of (ft,qr) at the points of          *)
(* (slab domain) x dom.                                                      *)
(* ------------------------------------------------------------------------- *)

let RSUB_FOLDED_LE = prove
 (`!(k:A ring) alpha beta s0 (mi:rsub_ad measure_space) dom
   (fn:rsub_gl->real) (qn:rsub_ad#rsub_ad->real) (ft:rsub_gl->real)
   (qr:rsub_ad#rsub_ad->real) (z:rsub_gl#rsub_ad). number_field k /\
   is_slab_fundamental_domain (k:A ring) (alpha:real) (beta:real)
   (s0:rsub_gl->bool) /\ haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\ (!gx. &0
   <= fn gx /\ fn gx <= (ft:rsub_gl->real) gx) /\ (!pq. &0 <= qn pq /\ qn
   pq <= (qr:rsub_ad#rsub_ad->real) pq) /\ (!t (gx:rsub_gl). ring_unit
   (adele_ring (k:A ring)) ((t:rsub_ad)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   family_summable ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift((qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2))))))))))) /\ z IN measure_carrier (prod_measure
   (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
   (k:A ring)):rsub_gl group) (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology) m)
   (s0:rsub_gl->bool)) (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool))) ==> (fn)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND ((z:rsub_gl#rsub_ad))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND ((z:rsub_gl#rsub_ad))):rsub_gl))
   (FST ((z:rsub_gl#rsub_ad))))) * drop(family_sum ((ring_carrier (k:A
   ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0
   (k:A ring))) (\ab. lift((qn)(((ring_mul (adele_ring (k:A ring)) (SND
   ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND
   ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$2))))))))))) <=
   ((ft:rsub_gl->real))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND ((z:rsub_gl#rsub_ad))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND ((z:rsub_gl#rsub_ad))):rsub_gl))
   (FST ((z:rsub_gl#rsub_ad))))) * drop(family_sum ((ring_carrier (k:A
   ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0
   (k:A ring))) (\ab. lift(((qr:rsub_ad#rsub_ad->real))(((ring_mul
   (adele_ring (k:A ring)) (SND ((z:rsub_gl#rsub_ad))) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST ((z:rsub_gl#rsub_ad)))$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND
   ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$2)))))))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["nf"; "slab"; "hi"; "fd"; "fle"; "qle"; "summ"; "zc"]
        (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
                 `&1`] SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `(dom:rsub_ad->bool) IN measure_sets (mi:rsub_ad measure_space)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [fundamental_domain]);
    ALL_TAC] THEN
  REMOVE_THEN "zc" MP_TAC THEN
  ASM_SIMP_TAC[PROD_MEASURE_CARRIER; RESTRICT_MEASURE; IN_CROSS_FST_SND] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `FST(z:rsub_gl#rsub_ad) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) /\ ring_unit
   (adele_ring (k:A ring)) (SND(z:rsub_gl#rsub_ad))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(s0:rsub_gl->bool) SUBSET group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`mi:rsub_ad measure_space`; `dom:rsub_ad->bool`]
        MEASURE_SETS_SUBSET_CARRIER) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "hi" MP_TAC THEN
      REWRITE_TAC[haar_measure; left_invariant_measure; UNIT_GROUP] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "summ" (MP_TAC o SPECL
   [`SND(z:rsub_gl#rsub_ad)`; `FST(z:rsub_gl#rsub_ad)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `family_summable ((ring_carrier (k:A ring) CROSS ring_carrier (k:A
   ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift((qn:rsub_ad#rsub_ad->real) (((ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$2))))))))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
    EXISTS_TAC
     `\ab:A#A. (qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A
   ring)) (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$2))))))))` THEN
    ASM_REWRITE_TAC[NORM_LIFT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ a <= b ==> abs a <= b`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE
   (ring_0 (k:A ring),ring_0 (k:A ring)))`;
    `\ab:A#A. lift((qn:rsub_ad#rsub_ad->real) (((ring_mul (adele_ring (k:A
   ring)) (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$2)))))))))`;
    `family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab:A#A.
   lift((qn:rsub_ad#rsub_ad->real) (((ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$2))))))))))`]
   FAMILY_SUMS_DROP_POS) THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM; LIFT_DROP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE
   (ring_0 (k:A ring),ring_0 (k:A ring)))`;
    `\ab:A#A. lift((qn:rsub_ad#rsub_ad->real) (((ring_mul (adele_ring (k:A
   ring)) (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$2)))))))))`;
    `\ab:A#A. lift((qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A
   ring)) (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$2)))))))))`;
    `family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab:A#A.
   lift((qn:rsub_ad#rsub_ad->real) (((ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$2))))))))))`;
    `family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab:A#A.
   lift((qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$2))))))))))`]
   FAMILY_SUMS_DROP_LE) THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM; LIFT_DROP] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The reduction, with ordinary lambdas: the unfolded integrands of the      *)
(* truncations are integrable by hypothesis, RS_MIRABOLIC_UNFOLD bounds      *)
(* their integrals by the integral of the folded integrand of (ft,qr)        *)
(* divided by c0, and they increase to the unfolded integrand of (ft,qr).    *)
(* ------------------------------------------------------------------------- *)

let RSUB_REDUCTION_UNPAIRED = prove
 (`!(k:A ring) alpha beta s0 (mi:rsub_ad measure_space) dom (mK:rsub_gl
   measure_space) (om:num->rsub_gl->bool) (cs:num->rsub_ad#rsub_ad->bool)
   (ft:rsub_gl->real) (qr:rsub_ad#rsub_ad->real). number_field k /\
   is_slab_fundamental_domain (k:A ring) (alpha:real) (beta:real)
   (s0:rsub_gl->bool) /\ haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\
   haar_measure (subgroup_generated (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ (!n. borel_in (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   ((om:num->rsub_gl->bool) n) /\ (om:num->rsub_gl->bool) n SUBSET
   (om:num->rsub_gl->bool) (SUC n) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group (k:A ring)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_map (adele_map
   (k:A ring)) ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl))) IN
   (om:num->rsub_gl->bool) n <=> gx IN (om:num->rsub_gl->bool) n))) /\
   (!gx. gx IN group_carrier (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) ==> ?n. gx IN (om:num->rsub_gl->bool) n) /\ (!n.
   borel_in (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) ((cs:num->rsub_ad#rsub_ad->bool) n) /\
   (cs:num->rsub_ad#rsub_ad->bool) n SUBSET (cs:num->rsub_ad#rsub_ad->bool)
   (SUC n)) /\ (!u v. ring_unit (adele_ring (k:A ring)) ((u:rsub_ad)) /\ v
   IN (adelic_maximal_compact (k:A ring)) ==> ?n. (ring_mul (adele_ring
   (k:A ring)) ((u:rsub_ad)) (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A
   ring)) ((u:rsub_ad)) (((v:rsub_gl))$2$2)) IN
   (cs:num->rsub_ad#rsub_ad->bool) n) /\ (!(ft:rsub_gl->real)
   (qr:rsub_ad#rsub_ad->real) n. borel_measurable_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (lift o (ft:rsub_gl->real)) /\
   borel_measurable_map (prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring)),euclidean) (lift o
   (qr:rsub_ad#rsub_ad->real)) /\ (!gx. &0 <= (ft:rsub_gl->real) gx) /\
   (!pq. &0 <= (qr:rsub_ad#rsub_ad->real) pq) ==> measure_real_integrable
   (prod_measure (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))
   (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. ((\gx:rsub_gl. if gx IN
   (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) * ((\pq:rsub_ad#rsub_ad. if
   pq IN (cs:num->rsub_ad#rsub_ad->bool) (n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0))((ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) /\
   borel_measurable_map ((general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology),euclidean) (lift o
   (ft:rsub_gl->real)) /\ borel_measurable_map (prod_topology
   (adele_topology (k:A ring)) (adele_topology (k:A ring)),euclidean) (lift
   o (qr:rsub_ad#rsub_ad->real)) /\ (!gx. &0 <= (ft:rsub_gl->real) gx) /\
   (!pq. &0 <= (qr:rsub_ad#rsub_ad->real) pq) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group (k:A ring)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   (ft:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_map (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl))
   ((gx:rsub_gl)))) = (ft:rsub_gl->real) gx) /\ (!t (gx:rsub_gl). ring_unit
   (adele_ring (k:A ring)) ((t:rsub_ad)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   family_summable ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift((qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2))))))))))) /\ measure_real_integrable (prod_measure
   (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
   (k:A ring)):rsub_gl group) (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology) m)
   (s0:rsub_gl->bool)) (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   ((ft:rsub_gl->real))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND ((z:rsub_gl#rsub_ad))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND ((z:rsub_gl#rsub_ad))):rsub_gl))
   (FST ((z:rsub_gl#rsub_ad))))) * drop(family_sum ((ring_carrier (k:A
   ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0
   (k:A ring))) (\ab. lift(((qr:rsub_ad#rsub_ad->real))(((ring_mul
   (adele_ring (k:A ring)) (SND ((z:rsub_gl#rsub_ad))) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST ((z:rsub_gl#rsub_ad)))$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND
   ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$2)))))))))))) ==> measure_real_integrable
   (prod_measure (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))
   (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   ((ft:rsub_gl->real))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((qr:rsub_ad#rsub_ad->real))((ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["nf"; "slab"; "hi"; "fd"; "hk"; "omh"; "omc"; "csh"; "csc"; "tri";
         "bft"; "bqr"; "fpos"; "qpos"; "finv"; "summ"; "fint"]
        (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`]
   (CONV_RULE(DEPTH_CONV rsuc_unpair_conv) RS_MIRABOLIC_UNFOLD)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "cpos") (LABEL_TAC "bb"))) THEN
  MP_TAC(GEN `n:num` (BETA_RULE(ISPECL
   [`k:A ring`; `om:num->rsub_gl->bool`; `cs:num->rsub_ad#rsub_ad->bool`;
    `ft:rsub_gl->real`; `qr:rsub_ad#rsub_ad->real`; `n:num`]
   RSUB_TRUNC_FACTS))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tf") THEN
  REMOVE_THEN "tri" (MP_TAC o GEN `n:num` o SPECL
   [`ft:rsub_gl->real`; `qr:rsub_ad#rsub_ad->real`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "un") THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   ((\gx:rsub_gl. if gx IN (om:num->rsub_gl->bool) (n) INTER {gx | gx IN
   topspace (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx
   <= &(n)} then (ft:rsub_gl->real) gx else &0))((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND ((z:rsub_gl#rsub_ad)))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   ((z:rsub_gl#rsub_ad))):rsub_gl)) (FST ((z:rsub_gl#rsub_ad))))) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(((\pq:rsub_ad#rsub_ad. if pq IN (cs:num->rsub_ad#rsub_ad->bool) (n)
   INTER {pq | pq IN topspace(prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)}
   then (qr:rsub_ad#rsub_ad->real) pq else &0))(((ring_mul (adele_ring (k:A
   ring)) (SND ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST ((z:rsub_gl#rsub_ad)))$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND
   ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$2)))))))))))) /\ measure_real_integral
   (prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   ((\gx:rsub_gl. if gx IN (om:num->rsub_gl->bool) (n) INTER {gx | gx IN
   topspace (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx
   <= &(n)} then (ft:rsub_gl->real) gx else &0))((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND ((z:rsub_gl#rsub_ad)))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   ((z:rsub_gl#rsub_ad))):rsub_gl)) (FST ((z:rsub_gl#rsub_ad))))) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(((\pq:rsub_ad#rsub_ad. if pq IN (cs:num->rsub_ad#rsub_ad->bool) (n)
   INTER {pq | pq IN topspace(prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)}
   then (qr:rsub_ad#rsub_ad->real) pq else &0))(((ring_mul (adele_ring (k:A
   ring)) (SND ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST ((z:rsub_gl#rsub_ad)))$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND
   ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$2)))))))))))) = c0 * measure_real_integral
   (prod_measure (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))
   (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. ((\gx:rsub_gl. if gx IN
   (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) * ((\pq:rsub_ad#rsub_ad. if
   pq IN (cs:num->rsub_ad#rsub_ad->bool) (n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0))((ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))`
  (LABEL_TAC "fn" o BETA_RULE) THENL
   [X_GEN_TAC `n:num` THEN
    REMOVE_THEN "bb" (MP_TAC o BETA_RULE o ISPECL [`(\gx:rsub_gl. if gx IN
   (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0)`; `(\pq:rsub_ad#rsub_ad. if pq IN
   (cs:num->rsub_ad#rsub_ad->bool) (n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0)`]) THEN
    USE_THEN "tf" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    USE_THEN "un" (ASSUME_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_real_integral (prod_measure (cbd_box_measure (k:A ring))
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl
   measure_space)))) (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. ((\gx:rsub_gl. if
   gx IN (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) * ((\pq:rsub_ad#rsub_ad. if
   pq IN (cs:num->rsub_ad#rsub_ad->bool) (n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0))((ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) <= inv c0
   * measure_real_integral (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   ((ft:rsub_gl->real))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND ((z:rsub_gl#rsub_ad))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND ((z:rsub_gl#rsub_ad))):rsub_gl))
   (FST ((z:rsub_gl#rsub_ad))))) * drop(family_sum ((ring_carrier (k:A
   ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0
   (k:A ring))) (\ab. lift(((qr:rsub_ad#rsub_ad->real))(((ring_mul
   (adele_ring (k:A ring)) (SND ((z:rsub_gl#rsub_ad))) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST ((z:rsub_gl#rsub_ad)))$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND
   ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$2))))))))))))`
  (LABEL_TAC "bd" o BETA_RULE) THENL
   [X_GEN_TAC `n:num` THEN
    USE_THEN "fn" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    USE_THEN "tf" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    MP_TAC(ISPECL
     [`(prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)))`; `\z:rsub_gl#rsub_ad.
   ((\gx:rsub_gl. if gx IN (om:num->rsub_gl->bool) (n) INTER {gx | gx IN
   topspace (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx
   <= &(n)} then (ft:rsub_gl->real) gx else &0))((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND ((z:rsub_gl#rsub_ad)))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   ((z:rsub_gl#rsub_ad))):rsub_gl)) (FST ((z:rsub_gl#rsub_ad))))) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(((\pq:rsub_ad#rsub_ad. if pq IN (cs:num->rsub_ad#rsub_ad->bool) (n)
   INTER {pq | pq IN topspace(prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)}
   then (qr:rsub_ad#rsub_ad->real) pq else &0))(((ring_mul (adele_ring (k:A
   ring)) (SND ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST ((z:rsub_gl#rsub_ad)))$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND
   ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$2)))))))))))`;
      `\z:rsub_gl#rsub_ad. ((ft:rsub_gl->real))((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND ((z:rsub_gl#rsub_ad)))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   ((z:rsub_gl#rsub_ad))):rsub_gl)) (FST ((z:rsub_gl#rsub_ad))))) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(((qr:rsub_ad#rsub_ad->real))(((ring_mul (adele_ring (k:A ring))
   (SND ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST ((z:rsub_gl#rsub_ad)))$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND
   ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$2)))))))))))`] MEASURE_REAL_INTEGRAL_LE_AE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `z:rsub_gl#rsub_ad` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
        `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`; `(\gx:rsub_gl. if
   gx IN (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0)`;
        `(\pq:rsub_ad#rsub_ad. if pq IN (cs:num->rsub_ad#rsub_ad->bool) (n)
   INTER {pq | pq IN topspace(prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)}
   then (qr:rsub_ad#rsub_ad->real) pq else &0)`; `ft:rsub_gl->real`;
     `qr:rsub_ad#rsub_ad->real`;
        `z:rsub_gl#rsub_ad`] RSUB_FOLDED_LE)) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
      EXISTS_TAC `c0:real` THEN
      ASM_SIMP_TAC[REAL_FIELD `&0 < c ==> c * inv c * x = x`]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\m n:num. ((om:num->rsub_gl->bool) m:rsub_gl->bool) SUBSET
   (om:num->rsub_gl->bool) n`
    TRANSITIVE_STEPWISE_LE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
     [MESON_TAC[SUBSET_TRANS];
      GEN_TAC THEN USE_THEN "omh" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
        SPEC `n:num`)];
    DISCH_THEN(LABEL_TAC "omm")] THEN
  MP_TAC(ISPEC `\m n:num. ((cs:num->rsub_ad#rsub_ad->bool)
   m:rsub_ad#rsub_ad->bool) SUBSET (cs:num->rsub_ad#rsub_ad->bool) n`
    TRANSITIVE_STEPWISE_LE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
     [MESON_TAC[SUBSET_TRANS];
      GEN_TAC THEN USE_THEN "csh" (ACCEPT_TAC o CONJUNCT2 o SPEC `n:num`)];
    DISCH_THEN(LABEL_TAC "csm")] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`(prod_measure (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))`;
    `\n (p:rsub_ad#rsub_ad#rsub_ad#rsub_gl). ((\gx:rsub_gl. if gx IN
   (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) * ((\pq:rsub_ad#rsub_ad. if
   pq IN (cs:num->rsub_ad#rsub_ad->bool) (n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0))((ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))`;
    `\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   ((ft:rsub_gl->real))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((qr:rsub_ad#rsub_ad->real))((ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))`;
    `inv c0 * measure_real_integral (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   ((ft:rsub_gl->real))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND ((z:rsub_gl#rsub_ad))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND ((z:rsub_gl#rsub_ad))):rsub_gl))
   (FST ((z:rsub_gl#rsub_ad))))) * drop(family_sum ((ring_carrier (k:A
   ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0
   (k:A ring))) (\ab. lift(((qr:rsub_ad#rsub_ad->real))(((ring_mul
   (adele_ring (k:A ring)) (SND ((z:rsub_gl#rsub_ad))) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST ((z:rsub_gl#rsub_ad)))$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND
   ((z:rsub_gl#rsub_ad))) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST
   ((z:rsub_gl#rsub_ad)))$2$2))))))))))))`]
   MEASURE_REAL_INTEGRAL_POS_MONOTONE)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`n:num`; `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl`] THEN
    DISCH_TAC THEN USE_THEN "tf" (MP_TAC o SPEC `n:num`) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `(ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))` (el 2 (CONJUNCTS th))) THEN
      MP_TAC(SPEC `(ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))` (el 3 (CONJUNCTS th)))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `FST(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))`]
     IDELE_NORM_POS_LE) THEN
    DISCH_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&0 <= inv((idele_norm (k:A ring)
   (FST(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_LE_INV_EQ]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  X_GEN_TAC `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`; `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl`]
   RSUB_MU1_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "omc" (MP_TAC o SPEC `(ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `n1:num`)] THEN
  USE_THEN "csc" (MP_TAC o SPECL
   [`FST(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))`;
    `SND(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `n2:num`)] THEN
  MP_TAC(SPEC `(ft:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n3:num`) THEN
  MP_TAC(SPEC `(qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring))
   (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2)))` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n4:num`) THEN
  MATCH_MP_TAC REALLIM_EVENTUALLY THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  EXISTS_TAC `n1 + n2 + n3 + n4:num` THEN X_GEN_TAC `n:num` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))) IN (om:num->rsub_gl->bool)
   (n:num) /\ (ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2)) IN
   (cs:num->rsub_ad#rsub_ad->bool) n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "omm" (MP_TAC o SPECL [`n1:num`; `n:num`]) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "csm" (MP_TAC o SPECL [`n2:num`; `n:num`]) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ft:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) <= &n /\
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) <= &n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&n3` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&n4` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* The reduction in the form of the statement RS_MIRABOLIC_UNFOLD_CONVERSE   *)
(* (paired lambdas): its body follows from the exhaustion hypothesis.        *)
(* ------------------------------------------------------------------------- *)

let RS_MIRABOLIC_UNFOLD_CONVERSE_REDUCTION = prove
 (`!(k:A ring) alpha beta s0 (mi:rsub_ad measure_space) dom (mK:rsub_gl
   measure_space) (om:num->rsub_gl->bool) (cs:num->rsub_ad#rsub_ad->bool).
   number_field k /\ is_slab_fundamental_domain (k:A ring) (alpha:real)
   (beta:real) (s0:rsub_gl->bool) /\ haar_measure (unit_group(adele_ring
   (k:A ring))) (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\
   haar_measure (subgroup_generated (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ (!n. borel_in (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   ((om:num->rsub_gl->bool) n) /\ (om:num->rsub_gl->bool) n SUBSET
   (om:num->rsub_gl->bool) (SUC n) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group (k:A ring)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_map (adele_map
   (k:A ring)) ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl))) IN
   (om:num->rsub_gl->bool) n <=> gx IN (om:num->rsub_gl->bool) n))) /\
   (!gx. gx IN group_carrier (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) ==> ?n. gx IN (om:num->rsub_gl->bool) n) /\ (!n.
   borel_in (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) ((cs:num->rsub_ad#rsub_ad->bool) n) /\
   (cs:num->rsub_ad#rsub_ad->bool) n SUBSET (cs:num->rsub_ad#rsub_ad->bool)
   (SUC n)) /\ (!u v. ring_unit (adele_ring (k:A ring)) ((u:rsub_ad)) /\ v
   IN (adelic_maximal_compact (k:A ring)) ==> ?n. (ring_mul (adele_ring
   (k:A ring)) ((u:rsub_ad)) (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A
   ring)) ((u:rsub_ad)) (((v:rsub_gl))$2$2)) IN
   (cs:num->rsub_ad#rsub_ad->bool) n) /\ (!(ft:rsub_gl->real)
   (qr:rsub_ad#rsub_ad->real) n. borel_measurable_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (lift o (ft:rsub_gl->real)) /\
   borel_measurable_map (prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring)),euclidean) (lift o
   (qr:rsub_ad#rsub_ad->real)) /\ (!gx. &0 <= (ft:rsub_gl->real) gx) /\
   (!pq. &0 <= (qr:rsub_ad#rsub_ad->real) pq) ==> measure_real_integrable
   (prod_measure (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))
   (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. ((\gx:rsub_gl. if gx IN
   (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) * ((\pq:rsub_ad#rsub_ad. if
   pq IN (cs:num->rsub_ad#rsub_ad->bool) (n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0))((ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) ==>
   !(ft:rsub_gl->real) (qr:rsub_ad#rsub_ad->real). borel_measurable_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (lift o (ft:rsub_gl->real)) /\
   borel_measurable_map (prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring)),euclidean) (lift o
   (qr:rsub_ad#rsub_ad->real)) /\ (!gx. &0 <= (ft:rsub_gl->real) gx) /\
   (!p. &0 <= (qr:rsub_ad#rsub_ad->real) p) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group k) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   (ft:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_map (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl))
   ((gx:rsub_gl)))) = (ft:rsub_gl->real) gx) /\ (!t (gx:rsub_gl). ring_unit
   (adele_ring (k:A ring)) ((t:rsub_ad)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   family_summable ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\(a1,a2).
   lift((qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) ((a1:A)))) (((gx:rsub_gl))$1$1)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) ((a2:A))))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) ((a1:A)))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) ((a2:A))))
   (((gx:rsub_gl))$2$2))))))))))) /\ measure_real_integrable (prod_measure
   (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
   (k:A ring)):rsub_gl group) (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology) m)
   (s0:rsub_gl->bool)) (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool))) (\(gx,t). (ft:rsub_gl->real)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\(a1,a2). lift((qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) ((a1:A))))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) ((a2:A)))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) ((a1:A))))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) ((a2:A)))) (((gx:rsub_gl))$2$2)))))))))))) ==>
   measure_real_integrable (prod_measure (cbd_box_measure (k:A ring))
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl
   measure_space)))) (\(x,u,t,v). (ft:rsub_gl->real)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) ((x:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 ((u:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   ((u:rsub_ad)):rsub_gl)))) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) ((v:rsub_gl)))) *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring))
   ((u:rsub_ad)) (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A ring))
   ((u:rsub_ad)) (((v:rsub_gl))$2$2))) * inv((idele_norm (k:A ring)
   ((t:rsub_ad)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  CONV_TAC(DEPTH_CONV rsuc_unpair_conv) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`; `om:num->rsub_gl->bool`;
    `cs:num->rsub_ad#rsub_ad->bool`; `ft:rsub_gl->real`;
    `qr:rsub_ad#rsub_ad->real`] RSUB_REDUCTION_UNPAIRED) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The exhaustion: the converse of the mirabolic unfolding.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The first sequence: om n = the matrices of GL2 of the adeles with         *)
(* 1/(n+1) <= |det| <= n+1. These sets are Borel, increasing, left invariant *)
(* under GL2(k), and they cover GL2 of the adeles.                           *)
(* ------------------------------------------------------------------------- *)

let RSUC_BAND_EXISTS = prove
 (`!k:A ring. number_field k ==> ?(om:num->rsub_gl->bool). (!n. borel_in
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) ((om:num->rsub_gl->bool) n) /\
   (om:num->rsub_gl->bool) n SUBSET (om:num->rsub_gl->bool) (SUC n) /\
   (!(q:A^2^2) gx. q IN group_carrier(general_linear_group k) /\ gx IN
   group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) ==> ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_map
   (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl))) IN
   (om:num->rsub_gl->bool) n <=> gx IN (om:num->rsub_gl->bool) n))) /\
   (!gx. gx IN group_carrier (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) ==> ?n. gx IN (om:num->rsub_gl->bool) n) /\ (!n
   gx. gx IN (om:num->rsub_gl->bool) n ==> gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) /\ inv(&n +
   &1) <= (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl)))) /\ (idele_norm (k:A ring) (ring_matrix_det (adele_ring
   (k:A ring)) ((gx:rsub_gl)))) <= &n + &1)`,
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC
   `\n:num. {gx:rsub_gl | gx IN topspace (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology) /\
   (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl)))) IN real_interval[inv(&n + &1),&n + &1]}`
  THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_IN_IDELE_NORM_DET_REAL_INTERVAL THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_REAL_INTERVAL;
                  GSYM REAL_OF_NUM_SUC] THEN
      X_GEN_TAC `gx:rsub_gl` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&n + &1)` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
        MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&n + &1` THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      MAP_EVERY X_GEN_TAC [`q:A^2^2`; `gx:rsub_gl`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `q:A^2^2`; `gx:rsub_gl`]
        RSUA_GLOBAL_MUL_DET_NORM) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `gx:rsub_gl` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < (idele_norm (k:A ring) (ring_matrix_det (adele_ring
   (k:A ring)) ((gx:rsub_gl))))` ASSUME_TAC THENL
     [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(gx:rsub_gl) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv((idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((gx:rsub_gl)))))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    MP_TAC(SPEC `(idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A
   ring)) ((gx:rsub_gl)))) + inv((idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((gx:rsub_gl)))))` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The key topological fact: if the row (0,u) v (u an idele, v in the        *)
(* maximal compact subgroup) is the lower row of a matrix of a compact set   *)
(* wk of GL2 of the adeles, then u lies in a compact set of ideles that      *)
(* depends on wk only. (With gx in wk of that lower row, gx v^-1 lies in the *)
(* compact set wk KMAX^-1 and has the lower row (0,u); the entry h22 is a    *)
(* continuous function from the upper triangular matrices to the ideles.)    *)
(* ------------------------------------------------------------------------- *)

let RSUC_ROW_IDELE_COMPACT = prove
 (`!(k:A ring) (wk:rsub_gl->bool). number_field k /\ compact_in
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) wk ==> ?ck. compact_in (idele_topology (k:A
   ring)) ck /\ !u v. ring_unit (adele_ring (k:A ring)) ((u:rsub_ad)) /\ v
   IN (adelic_maximal_compact (k:A ring)) /\ (ring_mul (adele_ring (k:A
   ring)) ((u:rsub_ad)) (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A
   ring)) ((u:rsub_ad)) (((v:rsub_gl))$2$2)) IN IMAGE (\gx:rsub_gl.
   gx$2$1,gx$2$2) wk ==> u IN ck`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_GROUP_GL2_ADELE_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` COMPACT_IN_ADELIC_MAXIMAL_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASSUME_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),(general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology))
   (\z:rsub_gl#rsub_gl. group_mul (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) (FST z) (group_inv
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) (SND z)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A ring)):rsub_gl
   group)`; `(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)`; `prod_topology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology)`;
                   `SND:rsub_gl#rsub_gl->rsub_gl`]
      CONTINUOUS_MAP_GROUP_INV) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A ring)):rsub_gl
   group)`; `(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)`; `prod_topology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology)`;
                   `FST:rsub_gl#rsub_gl->rsub_gl`;
                   `\z:rsub_gl#rsub_gl. group_inv
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) (SND z)`]
      CONTINUOUS_MAP_GROUP_MUL) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
    ALL_TAC] THEN
  ABBREV_TAC
   `wq = IMAGE (\z:rsub_gl#rsub_gl. group_mul
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) (FST z)
   (group_inv (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (SND z))) (wk CROSS (adelic_maximal_compact (k:A ring)))` THEN
  SUBGOAL_THEN `compact_in (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (wq:rsub_gl->bool)` ASSUME_TAC
     THENL
   [EXPAND_TAC "wq" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology)` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `closed_in (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) {gx:rsub_gl | gx IN
   group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) /\ gx$2$1 = ring_0 (adele_ring (k:A ring))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\gx:rsub_gl. gx$2$1`; `(general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)`;
     `(adele_topology
   (k:A ring))`; `{ring_0 (adele_ring (k:A ring))}`]
      CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    REWRITE_TAC[IN_SING; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `(adele_topology (k:A
   ring))`; `2`; `1`]
        (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2; ARITH] THEN
      SIMP_TAC[];
      MATCH_MP_TAC CLOSED_IN_HAUSDORFF_SING THEN
      ASM_SIMP_TAC[HAUSDORFF_SPACE_ADELE_TOPOLOGY; TOPSPACE_ADELE_TOPOLOGY;
                   RING_0]];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (\gx:rsub_gl. gx$2$2) (wq INTER {gx:rsub_gl | gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) /\ gx$2$1 =
   ring_0 (adele_ring (k:A ring))})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `subtopology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) {gx:rsub_gl | gx IN
   group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) /\ gx$2$1 = ring_0 (adele_ring (k:A ring))}` THEN
    REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET] THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPEC `k:A ring` ADELE_BOREL_COORD_HOMEOMORPHIC_MAPS) THEN
      ASM_REWRITE_TAC[homeomorphic_maps] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:rsub_ad`; `v:rsub_gl`] THEN
  REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `gx:rsub_gl` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM))
     ASSUME_TAC)))) THEN
  EXISTS_TAC `group_mul (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) (gx:rsub_gl) (group_inv
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) (v:rsub_gl))`
     THEN
  SUBGOAL_THEN `(gx:rsub_gl) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) /\
   (v:rsub_gl) IN group_carrier (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)`; `wk:rsub_gl->bool`]
        COMPACT_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `u:rsub_ad`; `gx:rsub_gl`;
    `v:rsub_gl`]
    RING_MATRIX_MUL_INV_LOWER_ROW_2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    UNDISCH_TAC `(v:rsub_gl) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` THEN
    UNDISCH_TAC `(gx:rsub_gl) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "wq" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(gx:rsub_gl),(v:rsub_gl)` THEN
    ASM_REWRITE_TAC[IN_CROSS];
    MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[GROUP_INV]]);;

(* ------------------------------------------------------------------------- *)
(* The second sequence: cs n = the lower rows of the n-th set of a compact   *)
(* exhaustion of GL2 of the adeles. These sets are compact, hence Borel,     *)
(* increasing, they contain every row (0,u) v (the lower row of the matrix   *)
(* z(u) v), and the ideles u with (0,u) v in cs n lie in a compact set.      *)
(* ------------------------------------------------------------------------- *)

let RSUC_ROWS_EXISTS = prove
 (`!k:A ring. number_field k ==> ?(cs:num->rsub_ad#rsub_ad->bool). (!n.
   borel_in (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) ((cs:num->rsub_ad#rsub_ad->bool) n) /\
   (cs:num->rsub_ad#rsub_ad->bool) n SUBSET (cs:num->rsub_ad#rsub_ad->bool)
   (SUC n)) /\ (!u v. ring_unit (adele_ring (k:A ring)) ((u:rsub_ad)) /\ v
   IN (adelic_maximal_compact (k:A ring)) ==> ?n. (ring_mul (adele_ring
   (k:A ring)) ((u:rsub_ad)) (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A
   ring)) ((u:rsub_ad)) (((v:rsub_gl))$2$2)) IN
   (cs:num->rsub_ad#rsub_ad->bool) n) /\ (!n. ?ck. compact_in
   (idele_topology (k:A ring)) ck /\ !u v. ring_unit (adele_ring (k:A
   ring)) ((u:rsub_ad)) /\ v IN (adelic_maximal_compact (k:A ring)) /\
   (ring_mul (adele_ring (k:A ring)) ((u:rsub_ad))
   (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A ring)) ((u:rsub_ad))
   (((v:rsub_gl))$2$2)) IN (cs:num->rsub_ad#rsub_ad->bool) n ==> u IN ck)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)`; `topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology)`] OPEN_IN_COMPACT_EXHAUSTION) THEN
  ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               OPEN_IN_TOPSPACE] THEN
  DISCH_THEN(X_CHOOSE_THEN `wn:num->rsub_gl->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\n:num. IMAGE (\gx:rsub_gl. gx$2$1,gx$2$2)
                  ((wn:num->rsub_gl->bool) n)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `continuous_map ((general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology),prod_topology
   (adele_topology (k:A ring)) (adele_topology (k:A ring))) (\gx:rsub_gl.
   gx$2$1,gx$2$2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN
    MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `(adele_topology (k:A ring))`;
      `2`; `1`]
      (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
    MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `(adele_topology (k:A ring))`;
      `2`; `2`]
      (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2; ARITH] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_IMP_BOREL_IN THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[HAUSDORFF_SPACE_PROD_TOPOLOGY;
                     HAUSDORFF_SPACE_ADELE_TOPOLOGY];
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `(general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)` THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`u:rsub_ad`; `v:rsub_gl`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(ring_0(adele_ring (k:A ring)))`; `u:rsub_ad`;
      `(ring_1(adele_ring
   (k:A ring)))`; `v:rsub_gl`]
      RSUA_PI_DET_NORM) THEN
    ASM_SIMP_TAC[RING_0; RING_UNIT_1] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `(ring_0(adele_ring (k:A
   ring)))`; `u:rsub_ad`; `(ring_1(adele_ring (k:A ring)))`; `v:rsub_gl`]
      RSUA_PI_LOWER_ROW) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_0; RING_UNIT_1] THEN
      MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `v:rsub_gl`) THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    DISCH_THEN(MP_TAC o SPEC `(ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring)))
   ((ring_0(adele_ring (k:A ring)))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 ((u:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   ((u:rsub_ad)):rsub_gl)))) ((ring_mat2 ((ring_1(adele_ring (k:A ring))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl)))`) THEN
    ASM_REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN
    EXISTS_TAC `(ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((ring_0(adele_ring (k:A
   ring)))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl))))
   ((ring_mat2 ((ring_1(adele_ring (k:A ring)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) ((v:rsub_gl)))` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN MATCH_MP_TAC RSUC_ROW_IDELE_COMPACT THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Real arithmetic: if a <= |u|^2 |t| <= b and 1/bd <= |u| <= bd then        *)
(* a / bd^2 <= |t| <= b bd^2.                                                *)
(* ------------------------------------------------------------------------- *)

let RSUC_BAND_ARITH = prove
 (`!(a:real) (b:real) (bd:real) (nu:real) (nt:real).
        &0 < a /\ &1 < bd /\ &0 < nt /\ inv bd <= nu /\ nu <= bd /\
        a <= (nu * nu) * nt /\ (nu * nu) * nt <= b
        ==> a * inv(bd * bd) <= nt /\ nt <= b * (bd * bd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < bd` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < nu` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `inv bd` THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < bd * bd` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nu * nu <= bd * bd` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= nu * bd` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `nu:real`; `bd:real`] REAL_LE_LDIV_EQ) THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LID] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(nu * nu) * nt` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `((nu * nu) * nt) * (bd * bd)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `((nu * nu) * nt) * (bd * bd) = nt * ((nu * bd) * (nu * bd))`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* The measure of the box: it lives on the box, the box has finite measure,  *)
(* and the relatively open subsets of the box are measurable                 *)
(* (ADELIC_BOX_HAAR_MEASURE_FINITE at the two choices in cbd_box_measure).   *)
(* ------------------------------------------------------------------------- *)

let RSUC_BOX_FACTS = prove
 (`!k:A ring. number_field k ==> second_countable (subtopology
   (adele_topology (k:A ring)) (adelic_box k (@(w:num->A). free_basis
   (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A ring))
   (extension_degree (subfield_generated (k:A ring) {},(k:A ring)) I)
   (w:num->A)))) /\ sigma_finite_measure (cbd_box_measure k) /\
   measure_carrier (cbd_box_measure k) = adelic_box k (@(w:num->A).
   free_basis (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A
   ring)) (extension_degree (subfield_generated (k:A ring) {},(k:A ring))
   I) (w:num->A)) /\ topspace (subtopology (adele_topology (k:A ring))
   (adelic_box k (@(w:num->A). free_basis (integer_ring,ring_of_integers
   (k:A ring)) (ring_of_int (k:A ring)) (extension_degree
   (subfield_generated (k:A ring) {},(k:A ring)) I) (w:num->A)))) =
   adelic_box k (@(w:num->A). free_basis (integer_ring,ring_of_integers
   (k:A ring)) (ring_of_int (k:A ring)) (extension_degree
   (subfield_generated (k:A ring) {},(k:A ring)) I) (w:num->A)) /\ (!s.
   open_in (subtopology (adele_topology (k:A ring)) (adelic_box k
   (@(w:num->A). free_basis (integer_ring,ring_of_integers (k:A ring))
   (ring_of_int (k:A ring)) (extension_degree (subfield_generated (k:A
   ring) {},(k:A ring)) I) (w:num->A)))) s ==> s IN measure_sets
   (cbd_box_measure k)) /\ adelic_box k (@(w:num->A). free_basis
   (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A ring))
   (extension_degree (subfield_generated (k:A ring) {},(k:A ring)) I)
   (w:num->A)) IN measure_finite (cbd_box_measure k) /\ adelic_box k
   (@(w:num->A). free_basis (integer_ring,ring_of_integers (k:A ring))
   (ring_of_int (k:A ring)) (extension_degree (subfield_generated (k:A
   ring) {},(k:A ring)) I) (w:num->A)) SUBSET ring_carrier (adele_ring (k:A
   ring))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` RSUB_BOX_CHOICE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(@(w:num->A). free_basis
   (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A ring))
   (extension_degree (subfield_generated (k:A ring) {},(k:A ring)) I)
   (w:num->A))`; `(@m. haar_measure (ring_additive_group(adele_ring (k:A
   ring))) (adele_topology (k:A ring)) m)`; `cbd_box_measure (k:A ring)`]
    ADELIC_BOX_HAAR_MEASURE_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[cbd_box_measure]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o CONJUNCT1))))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
    MATCH_MP_TAC SECOND_COUNTABLE_ADELE_TOPOLOGY THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
    MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> t INTER s = s`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[INTER_COMM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `adelic_box (k:A ring) (@(w:num->A). free_basis
   (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A ring))
   (extension_degree (subfield_generated (k:A ring) {},(k:A ring)) I)
   (w:num->A)) SUBSET topspace (adele_topology (k:A ring))` THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY]]);;

(* ------------------------------------------------------------------------- *)
(* The points p = (x,u,t,v) of the space of the unfolded side: x lies in the *)
(* box, u is an idele, t an idele of dom, v lies in the maximal compact      *)
(* subgroup.                                                                 *)
(* ------------------------------------------------------------------------- *)

let RSUC_MU1_POINTS = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) dom (mK:rsub_gl measure_space)
   (p:rsub_ad#rsub_ad#rsub_ad#rsub_gl). number_field k /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ fundamental_domain (principal_ideles (k:A
   ring)) (ring_mul (adele_ring (k:A ring))) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ p IN measure_carrier (prod_measure
   (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool)) (mK:rsub_gl measure_space)))) ==> FST p IN
   adelic_box k (@(w:num->A). free_basis (integer_ring,ring_of_integers
   (k:A ring)) (ring_of_int (k:A ring)) (extension_degree
   (subfield_generated (k:A ring) {},(k:A ring)) I) (w:num->A)) /\ FST p IN
   ring_carrier (adele_ring (k:A ring)) /\ ring_unit (adele_ring (k:A
   ring)) (FST(SND p)) /\ FST(SND(SND p)) IN dom /\ ring_unit (adele_ring
   (k:A ring)) (FST(SND(SND p))) /\ SND(SND(SND p)) IN
   (adelic_maximal_compact (k:A ring))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RSUC_BOX_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RSUB_BOX_CHOICE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`; `(@m. haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   m)`;
                 `mK:rsub_gl measure_space`] RSUA_HAAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(dom:rsub_ad->bool) IN measure_sets (mi:rsub_ad measure_space)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [fundamental_domain]);
    ALL_TAC] THEN
  UNDISCH_TAC
   `(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl) IN measure_carrier (prod_measure
   (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))` THEN
  ASM_SIMP_TAC[PROD_MEASURE_CARRIER; RESTRICT_MEASURE; IN_CROSS_FST_SND] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `adelic_box (k:A ring) (@(w:num->A). free_basis
   (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A ring))
   (extension_degree (subfield_generated (k:A ring) {},(k:A ring)) I)
   (w:num->A)) SUBSET ring_carrier (adele_ring (k:A ring))` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`mi:rsub_ad measure_space`; `dom:rsub_ad->bool`]
      MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Measurability of the unfolded integrand of two nonnegative Borel          *)
(* functions fb, qb on the space of the unfolded side: gx |-> fb gx *        *)
(* qb(lower row of gx) is Borel on GL2 of the adeles; the integrand is Borel *)
(* on the product topology of the coordinates (x,u,t,v), also when x and t   *)
(* are restricted to subsets; and the space of the unfolded side is a        *)
(* product of measures on second countable spaces whose open sets are        *)
(* measurable.                                                               *)
(* ------------------------------------------------------------------------- *)

let RSUC_ROW_PRODUCT_BOREL = prove
 (`!(k:A ring) (fb:rsub_gl->real) (qb:rsub_ad#rsub_ad->real). number_field
   k /\ borel_measurable_map ((general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology),euclidean) (lift o
   fb) /\ borel_measurable_map (prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring)),euclidean) (lift o qb) /\ (!gx. &0 <= fb gx)
   /\ (!pq. &0 <= qb pq) ==> borel_measurable_map ((general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl
   topology),euclidean) (lift o (\gx:rsub_gl. fb gx * qb(gx$2$1,gx$2$2)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_LIFT_O_MUL THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN
   `lift o (\gx:rsub_gl. (qb:rsub_ad#rsub_ad->real) (gx$2$1,gx$2$2)) =
    (lift o qb) o (\gx. (gx$2$1,gx$2$2))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (adele_topology (k:A ring)) (adele_topology
   (k:A ring))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
  REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN
  MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `(adele_topology (k:A ring))`; `2`;
    `1`]
    (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
  MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `(adele_topology (k:A ring))`; `2`;
    `2`]
    (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2; ARITH] THEN
  SIMP_TAC[]);;

let RSUC_BOREL_FROM_SUBTOPOLOGIES = prove
 (`!(top1:A topology) (tq2:B topology) (top3:C topology) (top4:D topology)
   (top:E topology) s1 s3 (f:A#B#C#D->E). borel_measurable_map
   (prod_topology top1 (prod_topology tq2 (prod_topology top3 top4)), top)
   f ==> borel_measurable_map (prod_topology (subtopology top1 s1)
   (prod_topology tq2 (prod_topology (subtopology top3 s3) top4)), top) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY; SUBTOPOLOGY_SUBTOPOLOGY] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_FROM_SUBTOPOLOGY THEN
  ASM_REWRITE_TAC[]);;

let RSUC_UNFOLDED_BOREL = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (mK:rsub_gl measure_space)
   (fb:rsub_gl->real) (qb:rsub_ad#rsub_ad->real). number_field k /\
   haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology (k:A
   ring)) (mi:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ borel_measurable_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (lift o fb) /\ borel_measurable_map
   (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring)),euclidean) (lift o qb) /\ (!gx. &0 <= fb gx) /\ (!pq. &0 <= qb
   pq) ==> borel_measurable_map ((prod_topology (adele_topology (k:A ring))
   (prod_topology (idele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (subtopology (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring)))))),euclidean) (lift o
   (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. inv((idele_norm (k:A ring)
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((fb)((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) * (qb)(((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$1,((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RSUB_BOX_CHOICE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`; `(@m. haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   m)`;
                 `mK:rsub_gl measure_space`] RSUA_MU_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fb:rsub_gl->real`;
                 `qb:rsub_ad#rsub_ad->real`] RSUC_ROW_PRODUCT_BOREL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`(prod_topology (adele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (prod_topology (idele_topology (k:A ring))
   (subtopology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (adelic_maximal_compact
   (k:A ring))))))`;
    `\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. inv((idele_norm (k:A ring)
   (FST(SND(SND p)))))`;
    `\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   (fb:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   (qb:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$1,((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2)`]
   BOREL_MEASURABLE_MAP_LIFT_O_MUL)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. (idele_norm (k:A ring)
   (FST(SND(SND p))))) = idele_norm (k:A ring) o (\p. FST(SND(SND p)))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `(idele_topology (k:A ring))` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_IDELE_NORM THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl` THEN
      REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; IN_CROSS_FST_SND] THEN
      MP_TAC(ISPEC `k:A ring` TOPSPACE_IDELE_TOPOLOGY) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
      STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `lift o (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   (fb:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) * (qb:rsub_ad#rsub_ad->real)
   (((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$1,((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2)) = (lift o (\gx:rsub_gl.
   fb gx * qb(gx$2$1,gx$2$2))) o (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   (ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_LE_INV_EQ; IDELE_NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]]);;

let RSUC_UNFOLDED_MEASURABLE = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) dom (mK:rsub_gl measure_space)
   (fb:rsub_gl->real) (qb:rsub_ad#rsub_ad->real). number_field k /\
   haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology (k:A
   ring)) (mi:rsub_ad measure_space) /\ fundamental_domain
   (principal_ideles (k:A ring)) (ring_mul (adele_ring (k:A ring)))
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\ haar_measure
   (subgroup_generated (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ borel_measurable_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (lift o fb) /\ borel_measurable_map
   (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring)),euclidean) (lift o qb) /\ (!gx. &0 <= fb gx) /\ (!pq. &0 <= qb
   pq) ==> measure_measurable (prod_measure (cbd_box_measure (k:A ring))
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl
   measure_space)))) (lift o (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   (fb)((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) * (qb)((ring_mul (adele_ring
   (k:A ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))
   ((SND(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul
   (adele_ring (k:A ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))
   ((SND(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) *
   inv((idele_norm (k:A ring) (FST(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `mK:rsub_gl measure_space`; `fb:rsub_gl->real`;
                 `qb:rsub_ad#rsub_ad->real`] RSUC_UNFOLDED_BOREL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` RSUB_BOX_CHOICE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`; `(@m. haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   m)`;
                 `mK:rsub_gl measure_space`] RSUA_FACTOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RSUC_BOX_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(dom:rsub_ad->bool) IN measure_sets (mi:rsub_ad measure_space)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [fundamental_domain]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(idele_topology (k:A ring))`; `mi:rsub_ad measure_space`;
    `dom:rsub_ad->bool`]
    RESTRICT_MEASURE_OPEN_IN_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subtopology (idele_topology (k:A ring))
   (dom:rsub_ad->bool)`; `(subtopology (general_linear_topology (adele_ring
   (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring)))`;
                 `restrict_measure (mi:rsub_ad measure_space) dom`;
                 `mK:rsub_gl measure_space`]
    PROD_MEASURE_OPEN_IN_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(idele_topology (k:A ring))`;
                 `prod_topology (subtopology (idele_topology (k:A ring))
   (dom:rsub_ad->bool)) (subtopology (general_linear_topology (adele_ring
   (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring)))`;
                 `mi:rsub_ad measure_space`; `(prod_measure
   (restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool))
   (mK:rsub_gl measure_space))`]
    PROD_MEASURE_OPEN_IN_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subtopology (adele_topology (k:A ring)) (adelic_box (k:A
   ring) (@(w:num->A). free_basis (integer_ring,ring_of_integers (k:A
   ring)) (ring_of_int (k:A ring)) (extension_degree (subfield_generated
   (k:A ring) {},(k:A ring)) I) (w:num->A)))`;
                 `prod_topology (idele_topology (k:A ring)) (prod_topology
   (subtopology (idele_topology (k:A ring)) (dom:rsub_ad->bool))
   (subtopology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (adelic_maximal_compact
   (k:A ring))))`;
                 `cbd_box_measure (k:A ring)`; `(prod_measure (mi:rsub_ad
   measure_space) (prod_measure (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl measure_space)))`]
    PROD_MEASURE_OPEN_IN_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure (cbd_box_measure (k:A ring))
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl
   measure_space)))) (lift o (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   inv((idele_norm (k:A ring) (FST(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   (((fb:rsub_gl->real))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((qb:rsub_ad#rsub_ad->real))(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$1,((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2))))`
  MP_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_BOREL_MAP THEN
    EXISTS_TAC `(prod_topology (subtopology (adele_topology (k:A ring))
   (adelic_box (k:A ring) (@(w:num->A). free_basis
   (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A ring))
   (extension_degree (subfield_generated (k:A ring) {},(k:A ring)) I)
   (w:num->A)))) (prod_topology (idele_topology (k:A ring)) (prod_topology
   (subtopology (idele_topology (k:A ring)) (dom:rsub_ad->bool))
   (subtopology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (adelic_maximal_compact
   (k:A ring))))))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RSUC_BOREL_FROM_SUBTOPOLOGIES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] MEASURE_MEASURABLE_EQ_ON)) THEN
  X_GEN_TAC `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; LIFT_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `dom:rsub_ad->bool`; `mK:rsub_gl measure_space`;
                 `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl`] RSUC_MU1_POINTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(adele_ring (k:A ring))`;
    `FST(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)`;
      `FST(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))`;
                 `FST(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))`;
                   `SND(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))`]
    RSUA_PI_LOWER_ROW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC
      `SND(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))`) THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The unfolded integrand of two bounded nonnegative Borel functions fb, qb  *)
(* is integrable when fb vanishes off a band a <= |det| <= b and the rows    *)
(* (0,u) v at which qb does not vanish have u in a compact set ck of ideles: *)
(* then |u| lies between 1/bd and bd, so that |t| = |det| / |u|^2 lies in    *)
(* the band from a / bd^2 to b bd^2, and the integrand is bounded and        *)
(* vanishes off the rectangle box x ck x (the band of dom) x KMAX, which has *)
(* finite measure.                                                           *)
(* ------------------------------------------------------------------------- *)

let RSUC_UNFOLDED_BOUNDED_INTEGRABLE = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) dom (mK:rsub_gl measure_space)
   (fb:rsub_gl->real) (qb:rsub_ad#rsub_ad->real) ck m a b. number_field k
   /\ haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology (k:A
   ring)) (mi:rsub_ad measure_space) /\ fundamental_domain
   (principal_ideles (k:A ring)) (ring_mul (adele_ring (k:A ring)))
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\ haar_measure
   (subgroup_generated (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ borel_measurable_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (lift o fb) /\ borel_measurable_map
   (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring)),euclidean) (lift o qb) /\ (!gx. &0 <= fb gx /\ fb gx <= m) /\
   (!pq. &0 <= qb pq /\ qb pq <= m) /\ &0 < a /\ a <= b /\ (!gx. ~(fb gx =
   &0) ==> a <= (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A
   ring)) ((gx:rsub_gl)))) /\ (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((gx:rsub_gl)))) <= b) /\ compact_in
   (idele_topology (k:A ring)) ck /\ (!u v. ring_unit (adele_ring (k:A
   ring)) ((u:rsub_ad)) /\ v IN (adelic_maximal_compact (k:A ring)) /\
   ~(qb((ring_mul (adele_ring (k:A ring)) ((u:rsub_ad))
   (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A ring)) ((u:rsub_ad))
   (((v:rsub_gl))$2$2))) = &0) ==> u IN ck) ==> measure_real_integrable
   (prod_measure (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))
   (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. (fb)((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) * (qb)((ring_mul (adele_ring
   (k:A ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))
   ((SND(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul
   (adele_ring (k:A ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))
   ((SND(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) *
   inv((idele_norm (k:A ring) (FST(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["nf"; "hi"; "fd"; "hk"; "bf"; "bq"; "fm"; "qm"; "apos"; "ab";
         "fsup"; "cck"; "qsup"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`(idele_topology (k:A ring))`; `idele_norm (k:A ring)`;
    `ck:rsub_ad->bool`]
    CONTINUOUS_MAP_POS_BOUNDS_ON_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; TOPSPACE_IDELE_TOPOLOGY;
                 IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELE_NORM_POS THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `bd:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ckb")))] THEN
  SUBGOAL_THEN `&1 < bd * bd` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `bd:real` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ((a:real) * inv((bd:real) * bd)) /\ ((a:real) *
   inv((bd:real) * bd)) < ((b:real) * ((bd:real) * bd))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `((a:real) * inv((bd:real) * bd)) < a * &1 /\ b * &1 <=
   ((b:real) * ((bd:real) * bd))` MP_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= m` ASSUME_TAC THENL
   [USE_THEN "fm" (MP_TAC o SPEC `ARB:rsub_gl`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= m * m * inv(((a:real) * inv((bd:real) * bd)))` ASSUME_TAC
    THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(dom:rsub_ad->bool) IN measure_sets (mi:rsub_ad measure_space)`
  ASSUME_TAC THENL
   [USE_THEN "fd" (ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [fundamental_domain]);
    ALL_TAC] THEN
  SUBGOAL_THEN `((adelic_box (k:A ring) (@(w:num->A). free_basis
   (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A ring))
   (extension_degree (subfield_generated (k:A ring) {},(k:A ring)) I)
   (w:num->A))) CROSS ((ck:rsub_ad->bool) CROSS (((dom:rsub_ad->bool) INTER
   {x | ring_unit (adele_ring (k:A ring)) x /\ ((a:real) * inv((bd:real) *
   bd)) <= idele_norm (k:A ring) x /\ idele_norm (k:A ring) x <= ((b:real)
   * ((bd:real) * bd))}) CROSS (adelic_maximal_compact (k:A ring))))) IN
   measure_finite (prod_measure (cbd_box_measure (k:A ring)) (prod_measure
   (mi:rsub_ad measure_space) (prod_measure (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))`
     ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC PROD_MEASURE_RECTANGLE_FINITE THEN CONJ_TAC) THENL
     [MP_TAC(SPEC `k:A ring` RSUC_BOX_FACTS) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      MATCH_MP_TAC HAAR_MEASURE_COMPACT_IN_FINITE THEN
      MAP_EVERY EXISTS_TAC [`unit_group (adele_ring (k:A ring))`;
        `(idele_topology
   (k:A ring))`] THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; INTER_SUBSET] THEN
      MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                     `dom:rsub_ad->bool`; `((a:real) * inv((bd:real) * bd))`;
                       `((b:real)
   * ((bd:real) * bd))`]
        IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MATCH_MP_TAC HAAR_MEASURE_COMPACT_IN_FINITE THEN
      MAP_EVERY EXISTS_TAC [`subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))`; `(subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))`] THEN
      ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL] THEN
      MATCH_MP_TAC COMPACT_IN_ADELIC_MAXIMAL_COMPACT THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. p IN measure_carrier (prod_measure
   (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool)) (mK:rsub_gl measure_space)))) /\
   ~((fb:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) = &0) /\
   ~((qb:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) = &0) ==> p IN
   ((adelic_box (k:A ring) (@(w:num->A). free_basis
   (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A ring))
   (extension_degree (subfield_generated (k:A ring) {},(k:A ring)) I)
   (w:num->A))) CROSS ((ck:rsub_ad->bool) CROSS (((dom:rsub_ad->bool) INTER
   {x | ring_unit (adele_ring (k:A ring)) x /\ ((a:real) * inv((bd:real) *
   bd)) <= idele_norm (k:A ring) x /\ idele_norm (k:A ring) x <= ((b:real)
   * ((bd:real) * bd))}) CROSS (adelic_maximal_compact (k:A ring))))) /\
   ((a:real) * inv((bd:real) * bd)) <= (idele_norm (k:A ring) (FST(SND(SND
   p))))`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                   `dom:rsub_ad->bool`; `mK:rsub_gl measure_space`;
                   `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl`] RSUC_MU1_POINTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `FST(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)`;
      `FST(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))`;
                   `FST(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))`;
                     `SND(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))`]
      RSUA_PI_DET_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    REMOVE_THEN "fsup" (MP_TAC o SPEC `(ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "qsup" (MP_TAC o SPECL
     [`FST(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))`;
       `SND(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "ckb" (MP_TAC o SPEC
      `FST(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`a:real`; `b:real`; `bd:real`;
                   `(idele_norm (k:A ring)
   (FST(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))`; `(idele_norm (k:A ring)
   (FST(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))`]
      RSUC_BAND_ARITH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDELE_NORM_POS THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[IN_CROSS_FST_SND; IN_INTER; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_BOUNDED_FINITE_SUPPORT THEN
  MAP_EVERY EXISTS_TAC [`((adelic_box (k:A ring) (@(w:num->A). free_basis
   (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A ring))
   (extension_degree (subfield_generated (k:A ring) {},(k:A ring)) I)
   (w:num->A))) CROSS ((ck:rsub_ad->bool) CROSS (((dom:rsub_ad->bool) INTER
   {x | ring_unit (adele_ring (k:A ring)) x /\ ((a:real) * inv((bd:real) *
   bd)) <= idele_norm (k:A ring) x /\ idele_norm (k:A ring) x <= ((b:real)
   * ((bd:real) * bd))}) CROSS (adelic_maximal_compact (k:A ring)))))`; `m
   * m * inv(((a:real) * inv((bd:real) * bd)))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RSUC_UNFOLDED_MEASURABLE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(fb:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL]; ALL_TAC] THEN
    ASM_CASES_TAC `(qb:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LE_REFL];
      ALL_TAC] THEN
    REMOVE_THEN "key" (MP_TAC o SPEC `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_LE_INV_EQ; IDELE_NORM_POS_LE];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_REWRITE_TAC[REAL_LE_INV_EQ; IDELE_NORM_POS_LE];
        MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_REWRITE_TAC[REAL_LE_INV_EQ; IDELE_NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]];
    X_GEN_TAC `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(fb:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO]; ALL_TAC] THEN
    ASM_CASES_TAC `(qb:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO]; ALL_TAC] THEN
    REMOVE_THEN "key" (MP_TAC o SPEC `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl`) THEN
      ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The last clause of the exhaustion: for om n inside the band 1/(n+1) <=    *)
(* |det| <= n+1 and cs n such that the rows (0,u) v in cs n have u in a      *)
(* compact set of ideles, the unfolded integrand of the truncations at the   *)
(* level n of two nonnegative Borel functions is integrable.                 *)
(* ------------------------------------------------------------------------- *)

let RSUC_TRUNC_INTEGRABLE = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) dom (mK:rsub_gl measure_space)
   (om:num->rsub_gl->bool) (cs:num->rsub_ad#rsub_ad->bool) ck
   (ft:rsub_gl->real) (qr:rsub_ad#rsub_ad->real) n. number_field k /\
   haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology (k:A
   ring)) (mi:rsub_ad measure_space) /\ fundamental_domain
   (principal_ideles (k:A ring)) (ring_mul (adele_ring (k:A ring)))
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\ haar_measure
   (subgroup_generated (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ borel_in (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   ((om:num->rsub_gl->bool) n) /\ (!gx. gx IN (om:num->rsub_gl->bool) n ==>
   gx IN group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) /\ inv(&n + &1) <= (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((gx:rsub_gl)))) /\ (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl)))) <= &n + &1) /\
   borel_in (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) ((cs:num->rsub_ad#rsub_ad->bool) n) /\ compact_in
   (idele_topology (k:A ring)) ck /\ (!u v. ring_unit (adele_ring (k:A
   ring)) ((u:rsub_ad)) /\ v IN (adelic_maximal_compact (k:A ring)) /\
   (ring_mul (adele_ring (k:A ring)) ((u:rsub_ad))
   (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A ring)) ((u:rsub_ad))
   (((v:rsub_gl))$2$2)) IN (cs:num->rsub_ad#rsub_ad->bool) n ==> u IN ck)
   /\ borel_measurable_map ((general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology),euclidean) (lift o
   (ft:rsub_gl->real)) /\ borel_measurable_map (prod_topology
   (adele_topology (k:A ring)) (adele_topology (k:A ring)),euclidean) (lift
   o (qr:rsub_ad#rsub_ad->real)) /\ (!gx. &0 <= (ft:rsub_gl->real) gx) /\
   (!pq. &0 <= (qr:rsub_ad#rsub_ad->real) pq) ==> measure_real_integrable
   (prod_measure (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))
   (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. ((\gx:rsub_gl. if gx IN
   (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) * ((\pq:rsub_ad#rsub_ad. if
   pq IN (cs:num->rsub_ad#rsub_ad->bool) (n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0))((ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`; `(\gx:rsub_gl. if gx IN
   (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0)`; `(\pq:rsub_ad#rsub_ad. if pq IN
   (cs:num->rsub_ad#rsub_ad->bool) (n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0)`; `ck:rsub_ad->bool`;
    `&n`; `inv(&n + &1)`; `&n + &1`]
   RSUC_UNFOLDED_BOUNDED_INTEGRABLE) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_CASES_SUBLEVEL THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_CASES_SUBLEVEL THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `gx:rsub_gl` THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_POS] THEN POP_ASSUM MP_TAC THEN
    SIMP_TAC[IN_INTER; IN_ELIM_THM];
    X_GEN_TAC `pq:rsub_ad#rsub_ad` THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_POS] THEN POP_ASSUM MP_TAC THEN
    SIMP_TAC[IN_INTER; IN_ELIM_THM];
    REWRITE_TAC[REAL_LT_INV_EQ] THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INV_LE_1; ALL_TAC] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
    X_GEN_TAC `gx:rsub_gl` THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [IN_INTER]) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`u:rsub_ad`; `v:rsub_gl`] THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [IN_INTER]) THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `v:rsub_gl` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The exhaustion hypothesis of RS_MIRABOLIC_UNFOLD_CONVERSE_REDUCTION holds *)
(* for the two sequences above.                                              *)
(* ------------------------------------------------------------------------- *)

let RSUC_EXHAUSTION = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) dom (mK:rsub_gl measure_space).
   number_field k /\ haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\
   haar_measure (subgroup_generated (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) ==> ?(om:num->rsub_gl->bool)
   (cs:num->rsub_ad#rsub_ad->bool). (!n. borel_in (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   ((om:num->rsub_gl->bool) n) /\ (om:num->rsub_gl->bool) n SUBSET
   (om:num->rsub_gl->bool) (SUC n) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group (k:A ring)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_map (adele_map
   (k:A ring)) ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl))) IN
   (om:num->rsub_gl->bool) n <=> gx IN (om:num->rsub_gl->bool) n))) /\
   (!gx. gx IN group_carrier (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) ==> ?n. gx IN (om:num->rsub_gl->bool) n) /\ (!n.
   borel_in (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) ((cs:num->rsub_ad#rsub_ad->bool) n) /\
   (cs:num->rsub_ad#rsub_ad->bool) n SUBSET (cs:num->rsub_ad#rsub_ad->bool)
   (SUC n)) /\ (!u v. ring_unit (adele_ring (k:A ring)) ((u:rsub_ad)) /\ v
   IN (adelic_maximal_compact (k:A ring)) ==> ?n. (ring_mul (adele_ring
   (k:A ring)) ((u:rsub_ad)) (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A
   ring)) ((u:rsub_ad)) (((v:rsub_gl))$2$2)) IN
   (cs:num->rsub_ad#rsub_ad->bool) n) /\ (!(ft:rsub_gl->real)
   (qr:rsub_ad#rsub_ad->real) n. borel_measurable_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (lift o (ft:rsub_gl->real)) /\
   borel_measurable_map (prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring)),euclidean) (lift o
   (qr:rsub_ad#rsub_ad->real)) /\ (!gx. &0 <= (ft:rsub_gl->real) gx) /\
   (!pq. &0 <= (qr:rsub_ad#rsub_ad->real) pq) ==> measure_real_integrable
   (prod_measure (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))
   (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. ((\gx:rsub_gl. if gx IN
   (om:num->rsub_gl->bool) (n) INTER {gx | gx IN topspace
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) /\ (ft:rsub_gl->real) gx <= &(n)} then
   (ft:rsub_gl->real) gx else &0))((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))):rsub_gl)))) ((ring_mat2
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) * ((\pq:rsub_ad#rsub_ad. if
   pq IN (cs:num->rsub_ad#rsub_ad->bool) (n) INTER {pq | pq IN
   topspace(prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) /\ (qr:rsub_ad#rsub_ad->real) pq <= &(n)} then
   (qr:rsub_ad#rsub_ad->real) pq else &0))((ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RSUC_BAND_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `om:num->rsub_gl->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "band")))) THEN
  MP_TAC(SPEC `k:A ring` RSUC_ROWS_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:num->rsub_ad#rsub_ad->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "rows")))) THEN
  MAP_EVERY EXISTS_TAC
   [`om:num->rsub_gl->bool`; `cs:num->rsub_ad#rsub_ad->bool`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`ft:rsub_gl->real`; `qr:rsub_ad#rsub_ad->real`; `n:num`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "rows" (MP_TAC o SPEC `n:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `ck:rsub_ad->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "band" (ASSUME_TAC o SPEC `n:num`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`; `om:num->rsub_gl->bool`;
    `cs:num->rsub_ad#rsub_ad->bool`; `ck:rsub_ad->bool`;
    `ft:rsub_gl->real`; `qr:rsub_ad#rsub_ad->real`; `n:num`]
   RSUC_TRUNC_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The converse of the mirabolic unfolding: the reduction at the two         *)
(* sequences of the exhaustion.                                              *)
(* ------------------------------------------------------------------------- *)

let RS_MIRABOLIC_UNFOLD_CONVERSE = prove
 (`!(k:A ring) alpha beta s0 (mi:rsub_ad measure_space) dom (mK:rsub_gl
   measure_space). number_field k /\ is_slab_fundamental_domain (k:A ring)
   (alpha:real) (beta:real) (s0:rsub_gl->bool) /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ fundamental_domain (principal_ideles (k:A
   ring)) (ring_mul (adele_ring (k:A ring))) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) ==> !(ft:rsub_gl->real)
   (qr:rsub_ad#rsub_ad->real). borel_measurable_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (lift o (ft:rsub_gl->real)) /\
   borel_measurable_map (prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring)),euclidean) (lift o
   (qr:rsub_ad#rsub_ad->real)) /\ (!gx. &0 <= (ft:rsub_gl->real) gx) /\
   (!p. &0 <= (qr:rsub_ad#rsub_ad->real) p) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group k) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   (ft:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_map (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl))
   ((gx:rsub_gl)))) = (ft:rsub_gl->real) gx) /\ (!t (gx:rsub_gl). ring_unit
   (adele_ring (k:A ring)) ((t:rsub_ad)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   family_summable ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\(a1,a2).
   lift((qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) ((a1:A)))) (((gx:rsub_gl))$1$1)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) ((a2:A))))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) ((a1:A)))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) ((a2:A))))
   (((gx:rsub_gl))$2$2))))))))))) /\ measure_real_integrable (prod_measure
   (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
   (k:A ring)):rsub_gl group) (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology) m)
   (s0:rsub_gl->bool)) (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool))) (\(gx,t). (ft:rsub_gl->real)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\(a1,a2). lift((qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) ((a1:A))))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) ((a2:A)))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) ((a1:A))))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) ((a2:A)))) (((gx:rsub_gl))$2$2)))))))))))) ==>
   measure_real_integrable (prod_measure (cbd_box_measure (k:A ring))
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl
   measure_space)))) (\(x,u,t,v). (ft:rsub_gl->real)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) ((x:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 ((u:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   ((u:rsub_ad)):rsub_gl)))) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) ((v:rsub_gl)))) *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring))
   ((u:rsub_ad)) (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A ring))
   ((u:rsub_ad)) (((v:rsub_gl))$2$2))) * inv((idele_norm (k:A ring)
   ((t:rsub_ad)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`] RSUC_EXHAUSTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `om:num->rsub_gl->bool`
   (X_CHOOSE_THEN `cs:num->rsub_ad#rsub_ad->bool` ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`; `om:num->rsub_gl->bool`;
    `cs:num->rsub_ad#rsub_ad->bool`]
   RS_MIRABOLIC_UNFOLD_CONVERSE_REDUCTION) THEN
  ANTS_TAC THENL
   [REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

remove_type_abbrev "rsub_ad";;
remove_type_abbrev "rsub_gl";;
the_interface := cbd_rs_unfold_converse_saved_interface;;
type_invention_error := cbd_rs_unfold_converse_saved_tie;;
