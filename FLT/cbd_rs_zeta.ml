(* ========================================================================= *)
(* The unfolded Rankin-Selberg integral (Langlands-Tunnell).                 *)
(*                                                                           *)
(*   RS_UNFOLD   for a slab fundamental domain s0, a Haar measure mi of the  *)
(*               ideles, a fundamental domain dom of the principal ideles    *)
(*               and a Haar measure mK of the maximal compact subgroup there *)
(*               is c0 > 0 such that for members y1, y2 of class spaces      *)
(*               with central characters xc1, xc2 of modulus 1, a tensor     *)
(*               (c,d,v1,v2) and 1 < x <= 2: the function                    *)
(*                 (v,u,t) |-> W(y1)(z(u) d(t) v) * cnj(W(y2)(z(u) d(t) v))  *)
(*                             * tensor((0,u) v) * |u|^(2x-2) * |t|^(x-2)    *)
(*               is integrable on mK x (mi x mi), and the pairing over s0 of *)
(*               y1 * E with y2 is c0 times its integral, E the Eisenstein   *)
(*               series cbd_rs_eis of the tensor with the character          *)
(*               u |-> xc1 u * cnj(xc2 u) * |u|^-2 at x.                     *)
(*                                                                           *)
(* Notation: A = adele_ring k, GA = GL2(A), n(x) = [1 x; 0 1], z(u) =        *)
(* [u 0; 0 u], d(t) = [t 0; 0 1], W(y) = cbd_whittaker k y, BOX =            *)
(* cbd_box_measure k, mG = the chosen Haar measure of GA. The spaces:        *)
(*   mu0 = (mG on s0) x (mi on dom)         the folded side, points (gx,t)   *)
(*   mu1 = BOX x (mi x ((mi on dom) x mK))  the unfolded side, (x,u,t,v)     *)
(*   nu  = mi x (mi x mK)                   points (u,t,v)                   *)
(*   mu2 = mK x (mi x mi)                   the space of the statement       *)
(* For a function ph on GA put ft(gx) = |ph gx|^2 |det gx|^(x-1); for a real *)
(* function qr >= 0 on A x A the folded integrand is F(gx,t) = ft(z(t) gx) * *)
(* (the sum over (a1,a2) in k^2, not (0,0), of qr(t (a1,a2) gx)), and the    *)
(* unfolded integrand is U(x,u,t,v) = ft(n(x) z(u) d(t) v) qr((0,u) v) /|t|. *)
(*                                                                           *)
(* Route: polarization at the top, and every integral chain for nonnegative  *)
(* real functions. A FORM is a pair (ph,wf): ph continuous on GA and left    *)
(* invariant under GL2(k), wf continuous, and for every gx the sum over al   *)
(* in k, al not 0, of |wf(d(al) gx)|^2 is the integral for BOX of            *)
(* |ph(n(x) gx)|^2. A member y with W(y) is a form (RS_WHITTAKER_PARSEVAL,   *)
(* RS_WHITTAKER_CONTINUOUS), and so is y1 + e y2 with W(y1) + e W(y2).       *)
(*   RSUB_UNFOLDED_CHAIN   for a form whose U is integrable on mu1, the      *)
(*       target integrand h(u,t,v) = |wf(z(u) d(t) v)|^2 qr((0,u) v)         *)
(*       |u|^(2x-2) |t|^(x-2) is integrable on nu with the same integral:    *)
(*       the box integral in x is the Parseval sum over al, and the sum over *)
(*       al with t in dom unfolds to all ideles t (the unfolding lemma of    *)
(*       FLT/cbd_rs_unfold.ml on nu, with the maps t |-> al t).              *)
(*   RSUB_MEMBER_UNFOLDED  for a member and the tensor, F is integrable on   *)
(*       mu0 (Tonelli: the sections by RS_EIS_INTEGRABLE, the integral of    *)
(*       the sections over s0 by RS_SLAB_INTEGRAL_SIEGEL_BOUND, GPS_DECAY,   *)
(*       RS_EIS_BOUND_POLAR, RS_EIS_CONTINUOUS, RS_EIS_LEFT_INVARIANT), and  *)
(*       hence U on mu1 (RS_MIRABOLIC_UNFOLD_CONVERSE).                      *)
(*   RSUB_PAIR_UNFOLDED    the same for y1 + e y2, norm e = 1 (domination).  *)
(*   RSUB_PAIR_IDENTITY    INT_mu0 F = c0 * INT_nu h for y1 + e y2, with the *)
(*       constant c0 of RS_MIRABOLIC_UNFOLD.                                 *)
(*   RS_UNFOLD             a * cnj b is the combination of |a + e b|^2 for   *)
(*       e = 1, -1, i, -i, on mu0 and on mu2 (after reordering nu); the      *)
(*       pairing is the integral over mu0 of the complex folded integrand    *)
(*       (PROD_FUBINI_VECTOR and the definition of cbd_rs_eis).              *)
(*                                                                           *)
(* The file uses GPS_DECAY (FLT/cbd_gps_class.ml);                           *)
(* RS_SLAB_INTEGRAL_SIEGEL_BOUND, RS_MIRABOLIC_UNFOLD                        *)
(* (FLT/cbd_rs_unfold.ml); RS_WHITTAKER_CONTINUOUS, RS_WHITTAKER_PARSEVAL    *)
(* (FLT/cbd_rs_whittaker.ml); RS_PAIR_CHARACTER, RS_THETA_SUMMABLE,          *)
(* RS_EIS_INTEGRABLE, RS_EIS_LEFT_INVARIANT, RS_EIS_CONTINUOUS               *)
(* (FLT/cbd_rs_eisenstein.ml); RS_EIS_BOUND_POLAR                            *)
(* (FLT/cbd_rs_eisbound.ml); RS_MIRABOLIC_UNFOLD_CONVERSE                    *)
(* (FLT/cbd_rs_unfold_converse.ml).                                          *)
(*                                                                           *)
(* The first section holds the general lemmas; the other lemmas have the     *)
(* prefix RSUB_.                                                             *)
(* ========================================================================= *)


let cbd_rs_zeta_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
type_invention_error := false;;
needs "FLT/archcasimir.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_unfold.ml";;
(* RS_MIRABOLIC_UNFOLD_CONVERSE (rsuc).                                      *)
type_invention_error := false;;
needs "FLT/cbd_rs_unfold_converse.ml";;
(* RS_PAIR_CHARACTER, RS_THETA_SUMMABLE, RS_EIS_INTEGRABLE,                  *)
(* RS_EIS_LEFT_INVARIANT, RS_EIS_CONTINUOUS (rsea).                          *)
type_invention_error := false;;
needs "FLT/cbd_rs_eisenstein.ml";;
(* RS_EIS_BOUND_POLAR.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_rs_eisbound.ml";;
(* GPS_DECAY.                                                                *)
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
type_invention_error := true;;

let cbd_rs_zeta_saved_interface = !the_interface;;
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
(* SND (as rsua_unpair_conv of FLT/cbd_rs_unfold.ml).                        *)

let rsub_unpair_conv tm =
  if is_abs tm || not(is_gabs tm) then failwith "rsub_unpair_conv" else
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

(* The assumption "cbd_box_measure k = (the scaled restriction of a Haar    *)
(* measure to a box)" is turned round, so that rewriting with the            *)
(* assumptions keeps cbd_box_measure k.                                      *)

let rsub_boxeq_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    let l,_ = dest_eq(concl th) in
    if fst(dest_const(rator l)) = "cbd_box_measure"
    then ASSUME_TAC(SYM th) else failwith "rsub_boxeq_tac");;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An unordered sum of real numbers along an injective enumeration of the    *)
(* index set: the partial sums converge to the sum.                          *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_ENUMERATION_REALLIM = prove
 (`!(en:num->A) s (f:A->real) l.
        (!m n. en m = en n ==> m = n) /\ IMAGE en (:num) = s /\
        ((\x. lift(f x)) family_sums lift l) s
        ==> ((\N. sum (0..N) (\n. f(en n))) ---> l) sequentially`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) MP_TAC)) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(ISPECL [`en:num->A`; `(:num)`; `(\x. lift(f x)):A->real^1`;
                 `lift l`] FAMILY_SUMS_REINDEX) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
  SIMP_TAC[sums; INTER_UNIV; TENDSTO_REAL; o_DEF; LIFT_SUM;
           FINITE_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* Rotation of a threefold product of sigma-finite measure spaces:           *)
(* (a,(b,c)) |-> (c,(a,b)) carries m1 x (m2 x m3) to m3 x (m1 x m2); the     *)
(* same for integrals.                                                       *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_ROTATE = prove
 (`!(m1:A measure_space) (m2:B measure_space) (m3:C measure_space).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        sigma_finite_measure m3
        ==> pushforward_measure
             (\z. SND(SND z),(FST z,FST(SND z)))
             (measure_carrier m3 CROSS
              (measure_carrier m1 CROSS measure_carrier m2))
             (prod_measure m1 (prod_measure m2 m3)) =
            prod_measure m3 (prod_measure m1 m2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[PROD_MEASURE_CARRIER] (ISPECL
   [`m1:A measure_space`;
    `prod_measure (m2:B measure_space) (m3:C measure_space)`]
   PROD_MEASURE_SWAP)) THEN
  DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[PROD_MEASURE_CARRIER] (ISPECL
   [`m2:B measure_space`; `m3:C measure_space`; `m1:A measure_space`]
   PROD_MEASURE_ASSOC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:A#(B#C). SND z,FST z`;
    `\z:(B#C)#A. FST(FST z),(SND(FST z),SND z)`;
    `\z:A#(B#C). FST(SND z),(SND(SND z),FST z)`;
    `(measure_carrier (m2:B measure_space) CROSS
      measure_carrier (m3:C measure_space)) CROSS
     measure_carrier (m1:A measure_space)`;
    `measure_carrier (m2:B measure_space) CROSS
     (measure_carrier (m3:C measure_space) CROSS
      measure_carrier (m1:A measure_space))`;
    `prod_measure (m1:A measure_space)
       (prod_measure (m2:B measure_space) (m3:C measure_space))`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(REWRITE_RULE[PROD_MEASURE_CARRIER] (ISPECL
   [`m2:B measure_space`;
    `prod_measure (m3:C measure_space) (m1:A measure_space)`]
   PROD_MEASURE_SWAP)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:A#(B#C). FST(SND z),(SND(SND z),FST z)`;
    `\z:B#(C#A). SND z,FST z`;
    `\z:A#(B#C). (SND(SND z),FST z),FST(SND z)`;
    `measure_carrier (m2:B measure_space) CROSS
     (measure_carrier (m3:C measure_space) CROSS
      measure_carrier (m1:A measure_space))`;
    `(measure_carrier (m3:C measure_space) CROSS
      measure_carrier (m1:A measure_space)) CROSS
     measure_carrier (m2:B measure_space)`;
    `prod_measure (m1:A measure_space)
       (prod_measure (m2:B measure_space) (m3:C measure_space))`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(REWRITE_RULE[PROD_MEASURE_CARRIER] (ISPECL
   [`m3:C measure_space`; `m1:A measure_space`; `m2:B measure_space`]
   PROD_MEASURE_ASSOC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:A#(B#C). (SND(SND z),FST z),FST(SND z)`;
    `\z:(C#A)#B. FST(FST z),(SND(FST z),SND z)`;
    `\z:A#(B#C). SND(SND z),(FST z,FST(SND z))`;
    `(measure_carrier (m3:C measure_space) CROSS
      measure_carrier (m1:A measure_space)) CROSS
     measure_carrier (m2:B measure_space)`;
    `measure_carrier (m3:C measure_space) CROSS
     (measure_carrier (m1:A measure_space) CROSS
      measure_carrier (m2:B measure_space))`;
    `prod_measure (m1:A measure_space)
       (prod_measure (m2:B measure_space) (m3:C measure_space))`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let PROD_MEASURE_ROTATE_INTEGRAL = prove
 (`!(m1:A measure_space) (m2:B measure_space) (m3:C measure_space)
    (f:C#A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        sigma_finite_measure m3
        ==> (measure_real_integrable
               (prod_measure m3 (prod_measure m1 m2)) f <=>
             measure_real_integrable
               (prod_measure m1 (prod_measure m2 m3))
               (\z. f(SND(SND z),FST z,FST(SND z)))) /\
            measure_real_integral
               (prod_measure m3 (prod_measure m1 m2)) f =
            measure_real_integral
               (prod_measure m1 (prod_measure m2 m3))
               (\z. f(SND(SND z),FST z,FST(SND z)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP PROD_MEASURE_ROTATE) THEN
  MP_TAC(ISPECL
   [`\z:A#(B#C). SND(SND z),(FST z,FST(SND z))`;
    `measure_carrier (m3:C measure_space) CROSS
     (measure_carrier (m1:A measure_space) CROSS
      measure_carrier (m2:B measure_space))`;
    `prod_measure (m1:A measure_space)
       (prod_measure (m2:B measure_space) (m3:C measure_space))`;
    `f:C#A#B->real`] MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Parseval's formula for a combination a1 + e a2 from the four formulas for *)
(* the pairs (a1,a1), (a1,a2), (a2,a1), (a2,a2): unordered sums on one side, *)
(* integrals on the other.                                                   *)
(* ------------------------------------------------------------------------- *)

let PARSEVAL_FAMILY_SUMS_COMBINATION = prove
 (`!(s:A->bool) (m:B measure_space) a1 a2 b1 b2 e. ((\al. a1 al * cnj(a1
   al)) family_sums measure_integral m (\x. b1 x * cnj(b1 x))) s /\ ((\al.
   a1 al * cnj(a2 al)) family_sums measure_integral m (\x. b1 x * cnj(b2
   x))) s /\ ((\al. a2 al * cnj(a1 al)) family_sums measure_integral m (\x.
   b2 x * cnj(b1 x))) s /\ ((\al. a2 al * cnj(a2 al)) family_sums
   measure_integral m (\x. b2 x * cnj(b2 x))) s /\ measure_integrable m
   (\x. b1 x * cnj(b1 x)) /\ measure_integrable m (\x. b1 x * cnj(b2 x)) /\
   measure_integrable m (\x. b2 x * cnj(b1 x)) /\ measure_integrable m (\x.
   b2 x * cnj(b2 x)) ==> ((\al. (a1 al + e * a2 al) * cnj(a1 al + e * a2
   al)) family_sums measure_integral m (\x. (b1 x + e * b2 x) * cnj(b1 x +
   e * b2 x))) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\al:A. (a1 al + e * a2 al) * cnj(a1 al + e * a2 al)) =
    (\al. a1 al * cnj(a1 al) +
          (cnj e * (a1 al * cnj(a2 al)) +
           (e * (a2 al * cnj(a1 al)) +
            (e * cnj e) * (a2 al * cnj(a2 al))))) /\
    (\x:B. (b1 x + e * b2 x) * cnj(b1 x + e * b2 x)) =
    (\x. b1 x * cnj(b1 x) +
         (cnj e * (b1 x * cnj(b2 x)) +
          (e * (b2 x * cnj(b1 x)) +
           (e * cnj e) * (b2 x * cnj(b2 x)))))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; CNJ_ADD; CNJ_MUL] THEN
    CONJ_TAC THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:B measure_space`; `\x:B. b1 x * cnj(b2 x)`; `cnj e`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  MP_TAC(ISPECL [`m:B measure_space`; `\x:B. b2 x * cnj(b1 x)`; `e:complex`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  MP_TAC(ISPECL [`m:B measure_space`; `\x:B. b2 x * cnj(b2 x)`;
                 `e * cnj e`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "i22")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "i21")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "i12")) THEN
  MP_TAC(ISPECL [`m:B measure_space`; `\x:B. e * b2 x * cnj(b1 x)`;
                 `\x:B. (e * cnj e) * b2 x * cnj(b2 x)`]
    MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "j3")) THEN
  MP_TAC(ISPECL [`m:B measure_space`; `\x:B. cnj e * b1 x * cnj(b2 x)`;
                 `\x:B. e * b2 x * cnj(b1 x) +
                        (e * cnj e) * b2 x * cnj(b2 x)`]
    MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "j2")) THEN
  MP_TAC(ISPECL [`m:B measure_space`; `\x:B. b1 x * cnj(b1 x)`;
                 `\x:B. cnj e * b1 x * cnj(b2 x) +
                        (e * b2 x * cnj(b1 x) +
                         (e * cnj e) * b2 x * cnj(b2 x))`]
    MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC FAMILY_SUMS_ADD THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The image of a subset s of a ring under z |-> v + d z, d a unit: it is    *)
(* the set of the y with d^-1 (y - v) in s.                                  *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_AFFINE_IMAGE = prove
 (`!(r:A ring) s d v y.
        s SUBSET ring_carrier r /\ ring_unit r d /\ v IN ring_carrier r
        ==> ((?z. z IN s /\ y = ring_add r v (ring_mul r d z)) <=>
             y IN ring_carrier r /\
             ring_mul r (ring_inv r d) (ring_sub r y v) IN s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(d:A) IN ring_carrier r /\ ring_inv r d IN ring_carrier r /\
    ring_mul r (ring_inv r d) d = ring_1 r`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_LINV];
    ALL_TAC] THEN
  SPEC_TAC(`ring_inv r (d:A)`,`di:A`) THEN GEN_TAC THEN STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    SUBGOAL_THEN
     `ring_mul r di (ring_sub r (ring_add r v (ring_mul r d z)) v):A = z`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(SPEC_ALL(RING_RULE
     `ring_mul (r:A ring) di d = ring_1 r
      ==> ring_mul r di (ring_sub r (ring_add r v (ring_mul r d z)) v) =
          z`)) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    EXISTS_TAC `ring_mul r di (ring_sub r y v):A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL(RING_RULE
     `ring_mul (r:A ring) di d = ring_1 r
      ==> ring_add r v (ring_mul r d (ring_mul r di (ring_sub r y v))) =
          y`)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A real function is integrable iff its image in the complex numbers is.    *)
(* ------------------------------------------------------------------------- *)

let RSUB_MEASURE_INTEGRABLE_CX = prove
 (`!(m:A measure_space) (r:A->real).
        measure_integrable m (\x. Cx(r x)) <=> measure_real_integrable m r`,
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
              GSYM IM_DEF; RE_CX; IM_CX; ETA_AX;
              MEASURE_REAL_INTEGRAL_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* A Haar measure of a second countable group: sigma-finite, carried by the  *)
(* group, and open sets are measurable.                                      *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_BOREL_FACTS = prove
 (`!(G:A group) top m.
        haar_measure G top m /\ second_countable top
        ==> sigma_finite_measure m /\
            measure_carrier m = topspace top /\
            (!u. open_in top u ==> u IN measure_sets m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  REWRITE_TAC[radon_measure] THEN SMT_TAC[OPEN_IMP_BOREL_IN]);;

(* ------------------------------------------------------------------------- *)
(* Polarization: a * cnj b from the four squares |a + e b|^2, e = 1, -1, i,  *)
(* -i; and the integral of a function given pointwise by such a combination  *)
(* of four real integrable functions.                                        *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POLARIZATION_NORM = prove
 (`!a b:complex.
        a * cnj b =
        (Cx(norm(a + Cx(&1) * b) pow 2) -
         Cx(norm(a + --Cx(&1) * b) pow 2) +
         ii * Cx(norm(a + ii * b) pow 2) -
         ii * Cx(norm(a + --ii * b) pow 2)) / Cx(&4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CX_POW; COMPLEX_NORM_POW_2] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CX; CNJ_II] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let MEASURE_INTEGRAL_POLARIZATION = prove
 (`!(m:A measure_space) r1 r2 r3 r4 (f:A->complex).
        measure_real_integrable m r1 /\ measure_real_integrable m r2 /\
        measure_real_integrable m r3 /\ measure_real_integrable m r4 /\
        (!x. x IN measure_carrier m
             ==> f x = (Cx(r1 x) - Cx(r2 x) +
                        ii * Cx(r3 x) - ii * Cx(r4 x)) / Cx(&4))
        ==> measure_integrable m f /\
            measure_integral m f =
            (Cx(measure_real_integral m r1) -
             Cx(measure_real_integral m r2) +
             ii * Cx(measure_real_integral m r3) -
             ii * Cx(measure_real_integral m r4)) / Cx(&4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Cx(r1 x)`; `\x:A. Cx(r2 x)`]
    MEASURE_INTEGRAL_SUB) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Cx(r3 x)`; `ii`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Cx(r4 x)`; `ii`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[RSUB_MEASURE_INTEGRABLE_CX; MEASURE_INTEGRAL_CX] THEN
  STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. ii * Cx(r3 x)`;
                 `\x:A. ii * Cx(r4 x)`] MEASURE_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Cx(r1 x) - Cx(r2 x)`;
                 `\x:A. ii * Cx(r3 x) - ii * Cx(r4 x)`]
    MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. Cx(r1 x) - Cx(r2 x) + ii * Cx(r3 x) - ii * Cx(r4 x)`;
    `inv(Cx(&4))`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. inv(Cx(&4)) *
           (Cx(r1 x) - Cx(r2 x) + ii * Cx(r3 x) - ii * Cx(r4 x))`;
    `f:A->complex`] MEASURE_INTEGRAL_AE_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_FIELD;
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Two by two matrices over a commutative ring: the product of two elements  *)
(* of the general linear group, and d(al) z(u) d(t) = z(u) d(al t).          *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_MUL_CLOSED = prove
 (`!(r:A ring) (x:A^N^N) y.
        x IN group_carrier(general_linear_group r) /\
        y IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r x y IN group_carrier(general_linear_group r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^N^N)group`;
                 `x:A^N^N`; `y:A^N^N`] GROUP_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))]);;

let RING_MATRIX_MUL_MAT2_DIAG_SCALAR_DIAG = prove
 (`!(r:A ring) al u t. al IN ring_carrier r /\ u IN ring_carrier r /\ t IN
   ring_carrier r ==> ring_matrix_mul r (ring_matrix_mul r (ring_mat2 al
   (ring_0 r) (ring_0 r) (ring_1 r)) (ring_mat2 u (ring_0 r) (ring_0 r) u))
   (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r)):A^2^2 = ring_matrix_mul r
   (ring_mat2 u (ring_0 r) (ring_0 r) u) (ring_mat2 (ring_mul r al t)
   (ring_0 r) (ring_0 r) (ring_1 r))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_MUL_LID; RING_MUL_RID] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Matrices and coordinates over the adeles.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The products z(u) d(t) v and n(x) z(u) d(t) v over a commutative ring.    *)
(* ------------------------------------------------------------------------- *)

let RSUB_MAT2_TORUS = prove
 (`!(r:A ring) x u t (v:A^2^2). x IN ring_carrier r /\ ring_unit r u /\
   ring_unit r t /\ v IN group_carrier(general_linear_group r) ==>
   ring_matrix_mul r (ring_matrix_mul r (ring_mat2 u (ring_0 r) (ring_0 r)
   u) (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r))) v IN
   group_carrier(general_linear_group r) /\ ring_matrix_mul r
   (ring_matrix_mul r (ring_matrix_mul r (ring_mat2 (ring_1 r) x (ring_0 r)
   (ring_1 r)) (ring_mat2 u (ring_0 r) (ring_0 r) u)) (ring_mat2 t (ring_0
   r) (ring_0 r) (ring_1 r))) v = ring_matrix_mul r (ring_mat2 (ring_1 r) x
   (ring_0 r) (ring_1 r)) (ring_matrix_mul r (ring_matrix_mul r (ring_mat2
   u (ring_0 r) (ring_0 r) u) (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1
   r))) v) /\ (!al. ring_unit r al ==> ring_matrix_mul r (ring_mat2 al
   (ring_0 r) (ring_0 r) (ring_1 r)) (ring_matrix_mul r (ring_matrix_mul r
   (ring_mat2 u (ring_0 r) (ring_0 r) u) (ring_mat2 t (ring_0 r) (ring_0 r)
   (ring_1 r))) v) = ring_matrix_mul r (ring_matrix_mul r (ring_mat2 u
   (ring_0 r) (ring_0 r) u) (ring_mat2 (ring_mul r al t) (ring_0 r) (ring_0
   r) (ring_1 r))) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ t IN ring_carrier r /\
    ring_matrix r (v:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mat2 u (ring_0 r) (ring_0 r) u:A^2^2) IN
    group_carrier(general_linear_group r) /\
    (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r):A^2^2) IN
    group_carrier(general_linear_group r)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_UNIT_1];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_CLOSED THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_MAT2;
                 RING_0; RING_1];
    X_GEN_TAC `al:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_MAT2;
                 RING_0; RING_1] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MUL_MAT2_DIAG_SCALAR_DIAG THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Iwasawa product n(x) z(u) d(t) v over the adeles (v in the maximal    *)
(* compact subgroup): it is n(x) times z(u) d(t) v, its determinant has norm *)
(* |u|^2 |t|, its lower row is u times that of v, and d(al) for al in k^*    *)
(* moves t to al t without changing the norm.                                *)
(* ------------------------------------------------------------------------- *)

let RSUB_COORD_FACTS = prove
 (`!(k:A ring) x u t (v:rsub_gl). number_field k /\ x IN ring_carrier
   (adele_ring (k:A ring)) /\ ring_unit (adele_ring (k:A ring))
   ((u:rsub_ad)) /\ ring_unit (adele_ring (k:A ring)) ((t:rsub_ad)) /\ v IN
   (adelic_maximal_compact (k:A ring)) ==> v IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) /\
   (ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl)) ((ring_mat2
   ((t:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl))) IN
   group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) /\ (ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl))))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) ((v:rsub_gl))) = (ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 ((u:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   ((u:rsub_ad)):rsub_gl)) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) ((v:rsub_gl))))) /\ (ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring)))
   ((x:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl))))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) ((v:rsub_gl))) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) /\
   (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) ((x:rsub_ad)) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2
   ((u:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) ((u:rsub_ad)):rsub_gl)))) ((ring_mat2 ((t:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl)))))) =
   ((idele_norm (k:A ring) ((u:rsub_ad))) * (idele_norm (k:A ring)
   ((u:rsub_ad)))) * (idele_norm (k:A ring) ((t:rsub_ad))) /\
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) ((x:rsub_ad)) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2
   ((u:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) ((u:rsub_ad)):rsub_gl)))) ((ring_mat2 ((t:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl))))$2$1 =
   (ring_mul (adele_ring (k:A ring)) ((u:rsub_ad)) (v$2$1)) /\
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) ((x:rsub_ad)) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2
   ((u:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) ((u:rsub_ad)):rsub_gl)))) ((ring_mat2 ((t:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl))))$2$2 =
   (ring_mul (adele_ring (k:A ring)) ((u:rsub_ad)) (v$2$2)) /\
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl)) ((ring_mat2
   ((t:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl))))$2$1
   = (ring_mul (adele_ring (k:A ring)) ((u:rsub_ad)) (v$2$1)) /\
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl)) ((ring_mat2
   ((t:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl))))$2$2
   = (ring_mul (adele_ring (k:A ring)) ((u:rsub_ad)) (v$2$2)) /\ (!al. al
   IN ring_carrier k /\ ~(al = ring_0 k) ==> (ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 ((adele_map (k:A ring) ((al:A))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   ((u:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) ((u:rsub_ad)):rsub_gl)) ((ring_mat2 ((t:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl))))) =
   (ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl)) ((ring_mat2
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) ((al:A))))
   ((t:rsub_ad)))) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl))) /\
   ring_unit (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) ((al:A)))) ((t:rsub_ad)))) /\ (idele_norm (k:A
   ring) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring)
   ((al:A)))) ((t:rsub_ad))))) = (idele_norm (k:A ring) ((t:rsub_ad))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:rsub_gl) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` ASSUME_TAC
     THENL
   [MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `(ring_0(adele_ring (k:A ring)))`;
    `u:rsub_ad`;
                 `t:rsub_ad`; `v:rsub_gl`] RSUA_PI_LOWER_ROW) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `(ring_0(adele_ring (k:A ring)))`;
    `u:rsub_ad`;
                 `t:rsub_ad`; `v:rsub_gl`] RSUB_MAT2_TORUS) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  REWRITE_TAC[GSYM RING_MATRIX_1_MAT2] THEN
  SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:rsub_ad`; `u:rsub_ad`;
                 `t:rsub_ad`; `v:rsub_gl`] RSUB_MAT2_TORUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:rsub_ad`; `u:rsub_ad`; `t:rsub_ad`;
                 `v:rsub_gl`] RSUA_PI_DET_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:rsub_ad`; `u:rsub_ad`;
                 `t:rsub_ad`; `v:rsub_gl`] RSUA_PI_LOWER_ROW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `al:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`] RSUA_ADELE_MAP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_NORM_MUL; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The exponents: |t|^-1 (|u|^2 |t|)^(x-1) = |u|^(2x-2) |t|^(x-2).           *)
(* ------------------------------------------------------------------------- *)

let RSUB_WEIGHT_ARITH = prove
 (`!a b xr:real.
        &0 < a /\ &0 < b
        ==> inv b * ((a * a) * b) rpow (xr - &1) =
            a rpow (&2 * xr - &2) * b rpow (xr - &2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_MUL] THEN
  SUBGOAL_THEN
   `&2 * xr - &2 = (xr - &1) + (xr - &1) /\ xr - &2 = (xr - &1) - &1`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_ADD; RPOW_SUB; RPOW_POW; REAL_POW_1] THEN
  UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The space nu = mi x (mi x mK) of the points (u,t,v): its carrier, its     *)
(* topology, and the continuity of (u,t,v) |-> z(u) d(t) v and of the two    *)
(* idele coordinates.                                                        *)
(* ------------------------------------------------------------------------- *)

let RSUB_NU_FACTS = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (ma:rsub_ad measure_space)
   (mK:rsub_gl measure_space). number_field (k:A ring) /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   (ma:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) ==> measure_carrier (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl
   measure_space))) = {x | ring_unit (adele_ring (k:A ring)) x} CROSS ({x |
   ring_unit (adele_ring (k:A ring)) x} CROSS (adelic_maximal_compact (k:A
   ring))) /\ measure_carrier (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl measure_space))) =
   topspace (prod_topology (idele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (subtopology (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring))))) /\ sigma_finite_measure
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mK:rsub_gl measure_space))) /\ (!s. open_in
   (prod_topology (idele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (subtopology (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring))))) s ==> s IN measure_sets
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mK:rsub_gl measure_space)))) /\ continuous_map
   ((prod_topology (idele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (subtopology (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring))))),(general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology))
   (\q:rsub_ad#rsub_ad#rsub_gl. (ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) /\
   continuous_map ((prod_topology (idele_topology (k:A ring))
   (prod_topology (idele_topology (k:A ring)) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A
   ring))))),(idele_topology (k:A ring))) (\q:rsub_ad#rsub_ad#rsub_gl. FST
   q) /\ continuous_map ((prod_topology (idele_topology (k:A ring))
   (prod_topology (idele_topology (k:A ring)) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A
   ring))))),(idele_topology (k:A ring))) (\q:rsub_ad#rsub_ad#rsub_gl.
   FST(SND q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
    RSUA_FACTOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(idele_topology (k:A ring))`; `(subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))`; `mi:rsub_ad
   measure_space`;
                 `mK:rsub_gl measure_space`]
    PROD_MEASURE_OPEN_IN_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(idele_topology (k:A ring))`; `prod_topology
   (idele_topology (k:A ring)) (subtopology (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring)))`;
                 `mi:rsub_ad measure_space`;
                 `prod_measure (mi:rsub_ad measure_space)
                               (mK:rsub_gl measure_space)`]
    PROD_MEASURE_OPEN_IN_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
    RSUA_HAAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topspace (prod_topology (idele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (subtopology (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring))))) = {x | ring_unit (adele_ring (k:A
   ring)) x} CROSS ({x | ring_unit (adele_ring (k:A ring)) x} CROSS
   (adelic_maximal_compact (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                   `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
      RSUA_MU_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`(prod_topology (idele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (subtopology (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring)))))`; `(prod_topology (adele_topology
   (k:A ring)) (prod_topology (idele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (subtopology (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring))))))`; `(general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)`;
      `\q:rsub_ad#rsub_ad#rsub_gl. ((ring_0(adele_ring (k:A ring))),q)`;
      `\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. (ring_matrix_mul (adele_ring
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))`]
     CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                  CONTINUOUS_MAP_CONST] THEN
      DISJ2_TAC THEN ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; RING_0];
      ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ_ALT] CONTINUOUS_MAP_EQ)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `q:rsub_ad#rsub_ad#rsub_gl` THEN
    ASM_REWRITE_TAC[IN_CROSS_FST_SND; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(ring_0(adele_ring (k:A ring)))`;
       `FST(q:rsub_ad#rsub_ad#rsub_gl)`;
      `FST(SND(q:rsub_ad#rsub_ad#rsub_gl))`;
      `SND(SND(q:rsub_ad#rsub_ad#rsub_gl))`] RSUB_COORD_FACTS) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
    REWRITE_TAC[GSYM RING_MATRIX_1_MAT2] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_LID THEN REWRITE_TAC[RING_MATRIX_MUL];
    REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
    SUBGOAL_THEN
     `(\q:rsub_ad#rsub_ad#rsub_gl. FST(SND q)) = FST o SND`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (idele_topology (k:A ring)) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))` THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]]);;

(* ========================================================================= *)
(* Forms. A form is a pair (ph,wf) of functions on GL2 of the adeles: ph is  *)
(* continuous and left invariant under GL2(k), wf is continuous, and for     *)
(* every gx the sum over al in k^* of |wf(d(al) gx)|^2 is the integral over  *)
(* the box of |ph(n(x) gx)|^2 (Parseval). Members of class spaces with their *)
(* Whittaker functions are forms, and so are the combinations y1 + e y2.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The function gx |-> |ph gx|^2 |det gx|^(x-1) of a continuous invariant ph *)
(* is Borel, nonnegative and invariant.                                      *)
(* ------------------------------------------------------------------------- *)

let RSUB_FT_FACTS = prove
 (`!(k:A ring) (ph:rsub_gl->complex) xr. number_field k /\ continuous_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (ph:rsub_gl->complex) /\ (!(q:A^2^2)
   gx. q IN group_carrier(general_linear_group k) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   (ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_map (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl))
   ((gx:rsub_gl)))) = (ph:rsub_gl->complex) gx) ==> borel_measurable_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (lift o (\gx.
   (norm((ph:rsub_gl->complex) ((gx:rsub_gl))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow
   ((xr:real) - &1)))) /\ (!gx. &0 <= (norm((ph:rsub_gl->complex)
   ((gx:rsub_gl))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow ((xr:real) - &1))) /\
   (!(q:A^2^2) gx. q IN group_carrier(general_linear_group k) /\ gx IN
   group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) ==> (norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_map (adele_map (k:A ring))
   ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl))))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_map (adele_map (k:A ring))
   ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl)))))) rpow ((xr:real) - &1)) =
   (norm((ph:rsub_gl->complex) ((gx:rsub_gl))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow
   ((xr:real) - &1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[ETA_AX];
      SUBGOAL_THEN
       `(\gx:rsub_gl. (idele_norm (k:A ring) (ring_matrix_det (adele_ring
   (k:A ring)) ((gx:rsub_gl)))) rpow (xr - &1)) = (\gx. norm(Cx((idele_norm
   (k:A ring) (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl))))
   rpow (xr - &1))))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; COMPLEX_NORM_CX] THEN GEN_TAC THEN
        CONV_TAC SYM_CONV THEN REWRITE_TAC[REAL_ABS_REFL] THEN
        MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[IDELE_NORM_POS_LE];
        MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
        MATCH_MP_TAC CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW THEN
        ASM_REWRITE_TAC[]]];
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC RPOW_POS_LE THEN
    REWRITE_TAC[IDELE_NORM_POS_LE];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A^2^2`; `gx:rsub_gl`]
      RSUA_GLOBAL_MUL_DET_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Parseval for a form, in real terms.                                       *)
(* ------------------------------------------------------------------------- *)

let RSUB_FORM_PARSEVAL_REAL = prove
 (`!(k:A ring) (ph:rsub_gl->complex) (wf:rsub_gl->complex) (gx:rsub_gl).
   continuous_map ((general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology),euclidean)
   ((ph:rsub_gl->complex):rsub_gl->complex) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group (k:A ring)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   (ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_map (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl))
   ((gx:rsub_gl)))) = (ph:rsub_gl->complex) gx) /\ continuous_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean)
   ((wf:rsub_gl->complex):rsub_gl->complex) /\ (!gx. gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==> ((\al.
   (wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((adele_map (k:A ring) ((al:A)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))) *
   cnj((wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((adele_map (k:A ring) ((al:A)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))))) family_sums measure_integral
   (cbd_box_measure (k:A ring)) (\x. (ph:rsub_gl->complex)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring)))
   ((x:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))) *
   cnj((ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl))))))) (ring_carrier (k:A ring) DELETE
   ring_0 (k:A ring))) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==> ((\al.
   lift(norm((wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((adele_map (k:A ring) ((al:A)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl))))) pow 2)) family_sums
   lift(measure_real_integral (cbd_box_measure k) (\x.
   norm((ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl))))) pow 2))) (ring_carrier (k:A ring)
   DELETE ring_0 (k:A ring))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `gx:rsub_gl`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; MEASURE_INTEGRAL_CX;
              FAMILY_SUMS_CX]);;

(* ------------------------------------------------------------------------- *)
(* A member of a class space with its Whittaker function is a form.          *)
(* ------------------------------------------------------------------------- *)

let RSUB_MEMBER_FORM = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb (y:rsub_gl->complex).
   number_field k /\ is_slab_fundamental_domain (k:A ring) (alpha:real)
   (beta:real) (s0:rsub_gl->bool) /\ hecke_character k xc /\ cbd_level k s
   U /\ y IN cbd_class_space k s0 xc U s chis tb ==> continuous_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean)
   ((y:rsub_gl->complex):rsub_gl->complex) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group (k:A ring)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   (y:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_map (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl))
   ((gx:rsub_gl)))) = (y:rsub_gl->complex) gx) /\ continuous_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (cbd_whittaker k y:rsub_gl->complex)
   /\ (!gx. gx IN group_carrier (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) ==> ((\al. cbd_whittaker k y((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 ((adele_map (k:A ring) ((al:A))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((gx:rsub_gl)))) *
   cnj(cbd_whittaker k y((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((adele_map (k:A ring) ((al:A)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))))) family_sums measure_integral
   (cbd_box_measure (k:A ring)) (\x. (y:rsub_gl->complex)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring)))
   ((x:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))) *
   cnj((y:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl))))))) (ring_carrier (k:A ring) DELETE
   ring_0 (k:A ring)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_MEMBER_FACTS) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RS_WHITTAKER_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `s0:rsub_gl->bool`; `xc:rsub_ad->complex`;
      `U:rsub_gl->bool`; `s:(A->bool)->bool`;
      `chis:((A->real)->complex^2^2->complex)->bool`;
      `tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
          ((A->real)->complex^2^2->complex)#
          ((((A->complex)->complex)^2^2->complex)->complex)`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `gx:rsub_gl` THEN DISCH_TAC THEN
    MATCH_MP_TAC RS_WHITTAKER_PARSEVAL THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `s0:rsub_gl->bool`; `xc:rsub_ad->complex`;
      `xc:rsub_ad->complex`; `U:rsub_gl->bool`; `s:(A->bool)->bool`;
      `U:rsub_gl->bool`; `s:(A->bool)->bool`;
      `chis:((A->real)->complex^2^2->complex)->bool`;
      `tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
          ((A->real)->complex^2^2->complex)#
          ((((A->complex)->complex)^2^2->complex)->complex)`;
      `tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
          ((A->real)->complex^2^2->complex)#
          ((((A->complex)->complex)^2^2->complex)->complex)`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The combination y1 + e y2 of two members (of class spaces with any        *)
(* central characters) with W(y1) + e W(y2) is a form.                       *)
(* ------------------------------------------------------------------------- *)

let RSUB_PAIR_FORM = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 s1 U2 s2 chis tb1 tb2
   (y1:rsub_gl->complex) (y2:rsub_gl->complex) e. number_field k /\
   is_slab_fundamental_domain (k:A ring) (alpha:real) (beta:real)
   (s0:rsub_gl->bool) /\ hecke_character k xc1 /\ hecke_character k xc2 /\
   cbd_level k s1 U1 /\ cbd_level k s2 U2 /\ (y1:rsub_gl->complex) IN
   cbd_class_space k s0 xc1 U1 s1 chis tb1 /\ (y2:rsub_gl->complex) IN
   cbd_class_space k s0 xc2 U2 s2 chis tb2 ==> continuous_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) ((\gx. (y1:rsub_gl->complex) gx + e
   * (y2:rsub_gl->complex) gx):rsub_gl->complex) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group (k:A ring)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==> (\gx.
   (y1:rsub_gl->complex) gx + e * (y2:rsub_gl->complex)
   gx)((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_map
   (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl)))) = (\gx.
   (y1:rsub_gl->complex) gx + e * (y2:rsub_gl->complex) gx) gx) /\
   continuous_map ((general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology),euclidean) ((\gx.
   cbd_whittaker k (y1:rsub_gl->complex) gx + e * cbd_whittaker k
   (y2:rsub_gl->complex) gx):rsub_gl->complex) /\ (!gx. gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==> ((\al.
   (\gx. cbd_whittaker k (y1:rsub_gl->complex) gx + e * cbd_whittaker k
   (y2:rsub_gl->complex) gx)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((adele_map (k:A ring) ((al:A)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))) * cnj((\gx. cbd_whittaker k
   (y1:rsub_gl->complex) gx + e * cbd_whittaker k (y2:rsub_gl->complex)
   gx)((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 ((adele_map
   (k:A ring) ((al:A)))) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (ring_1(adele_ring (k:A ring))):rsub_gl))
   ((gx:rsub_gl)))))) family_sums measure_integral (cbd_box_measure (k:A
   ring)) (\x. (\gx. (y1:rsub_gl->complex) gx + e * (y2:rsub_gl->complex)
   gx)((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) ((x:rsub_ad)) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)) ((gx:rsub_gl)))) *
   cnj((\gx. (y1:rsub_gl->complex) gx + e * (y2:rsub_gl->complex)
   gx)((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) ((x:rsub_ad)) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)) ((gx:rsub_gl)))))))
   (ring_carrier (k:A ring) DELETE ring_0 (k:A ring)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `xc1:rsub_ad->complex`; `U1:rsub_gl->bool`; `s1:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `tb1:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
         ((A->real)->complex^2^2->complex)#
         ((((A->complex)->complex)^2^2->complex)->complex)`;
    `y1:rsub_gl->complex`] RSUB_MEMBER_FORM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `xc2:rsub_ad->complex`; `U2:rsub_gl->bool`; `s2:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `tb2:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
         ((A->real)->complex^2^2->complex)#
         ((((A->complex)->complex)^2^2->complex)->complex)`;
    `y2:rsub_gl->complex`] RSUB_MEMBER_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c2") (CONJUNCTS_THEN2
   (LABEL_TAC "i2") (CONJUNCTS_THEN2 (LABEL_TAC "w2") (LABEL_TAC "p2")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2
   (LABEL_TAC "i1") (CONJUNCTS_THEN2 (LABEL_TAC "w1") (LABEL_TAC "p1")))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN ASM_REWRITE_TAC[ETA_AX]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  X_GEN_TAC `gx:rsub_gl` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(ring_carrier (k:A ring) DELETE ring_0 (k:A ring))`; `cbd_box_measure
   (k:A ring)`;
    `\al:A. cbd_whittaker k (y1:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 ((adele_map (k:A ring) ((al:A))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((gx:rsub_gl))))`;
    `\al:A. cbd_whittaker k (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 ((adele_map (k:A ring) ((al:A))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((gx:rsub_gl))))`;
    `\x:rsub_ad. (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl))))`;
    `\x:rsub_ad. (y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl))))`;
    `e:complex`] PARSEVAL_FAMILY_SUMS_COMBINATION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `continuous_map ((adele_topology (k:A ring)),euclidean) (\x:rsub_ad.
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl))))) /\ continuous_map ((adele_topology
   (k:A ring)),euclidean) (\x:rsub_ad. (y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) ((x:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((gx:rsub_gl)))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC THWH_CONTINUOUS_MAP_UNIPOTENT_TRANSLATE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "p1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RS_WHITTAKER_PARSEVAL THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
      `xc1:rsub_ad->complex`; `xc2:rsub_ad->complex`;
      `U1:rsub_gl->bool`; `s1:(A->bool)->bool`;
      `U2:rsub_gl->bool`; `s2:(A->bool)->bool`;
      `chis:((A->real)->complex^2^2->complex)->bool`;
      `tb1:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
           ((A->real)->complex^2^2->complex)#
           ((((A->complex)->complex)^2^2->complex)->complex)`;
      `tb2:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
           ((A->real)->complex^2^2->complex)#
           ((((A->complex)->complex)^2^2->complex)->complex)`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RS_WHITTAKER_PARSEVAL THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
      `xc2:rsub_ad->complex`; `xc1:rsub_ad->complex`;
      `U2:rsub_gl->bool`; `s2:(A->bool)->bool`;
      `U1:rsub_gl->bool`; `s1:(A->bool)->bool`;
      `chis:((A->real)->complex^2^2->complex)->bool`;
      `tb2:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
           ((A->real)->complex^2^2->complex)#
           ((((A->complex)->complex)^2^2->complex)->complex)`;
      `tb1:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
           ((A->real)->complex^2^2->complex)#
           ((((A->complex)->complex)^2^2->complex)->complex)`] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "p2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RSWA_BOX_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The unfolded chain: from the integral over box x ideles x dom x KMAX of   *)
(* the unfolded integrand of a form to the integral over ideles x ideles x   *)
(* KMAX of the square of its second function.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The unfolded integrand with the weight first and the lower row of the     *)
(* Iwasawa product (the form used by FLT/cbd_rs_unfold.ml) is Borel and      *)
(* nonnegative, and agrees with the integrand of the interface at the points *)
(* of the coordinate space.                                                  *)
(* ------------------------------------------------------------------------- *)

let RSUB_UNFOLDED_BOREL = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (ma:rsub_ad measure_space)
   (mK:rsub_gl measure_space) (ph:rsub_gl->complex)
   (qr:rsub_ad#rsub_ad->real) xr. number_field (k:A ring) /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   (ma:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ continuous_map ((general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl
   topology),euclidean) (ph:rsub_gl->complex) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group (k:A ring)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   (ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_map (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl))
   ((gx:rsub_gl)))) = (ph:rsub_gl->complex) gx) /\ borel_measurable_map
   (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring)),euclidean) (lift o (qr:rsub_ad#rsub_ad->real)) /\ (!p. &0 <=
   (qr:rsub_ad#rsub_ad->real) p) ==> borel_measurable_map ((prod_topology
   (adele_topology (k:A ring)) (prod_topology (idele_topology (k:A ring))
   (prod_topology (idele_topology (k:A ring)) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A
   ring)))))),euclidean) (lift o (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   inv((idele_norm (k:A ring) (FST(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2)))) /\
   (!p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. &0 <= inv((idele_norm (k:A ring)
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2))) /\
   (!p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. FST p IN ring_carrier (adele_ring
   (k:A ring)) /\ ring_unit (adele_ring (k:A ring)) (FST(SND p)) /\
   ring_unit (adele_ring (k:A ring)) (FST(SND(SND p))) /\ SND(SND(SND p))
   IN (adelic_maximal_compact (k:A ring)) ==> inv((idele_norm (k:A ring)
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2)) =
   (norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ph:rsub_gl->complex`; `xr:real`]
    RSUB_FT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
    RSUA_MU_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `\gx:rsub_gl. (norm((ph:rsub_gl->complex) ((gx:rsub_gl)))
   pow 2 * (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl)))) rpow ((xr:real) - &1))`; `qr:rsub_ad#rsub_ad->real`]
   RSUA_H_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`(prod_topology (adele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (prod_topology (idele_topology (k:A ring))
   (subtopology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (adelic_maximal_compact
   (k:A ring))))))`;
      `\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. inv((idele_norm (k:A ring)
   (FST(SND(SND p)))))`;
      `\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. (norm((ph:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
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
   (norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2)) = (lift o (\gx:rsub_gl.
   (norm((ph:rsub_gl->complex) ((gx:rsub_gl))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow
   ((xr:real) - &1)) * (qr:rsub_ad#rsub_ad->real)(gx$2$1,gx$2$2))) o
   (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. (ring_matrix_mul (adele_ring (k:A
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_LE_INV_EQ; IDELE_NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; IDELE_NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `FST(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)`;
      `FST(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))`;
      `FST(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))`;
      `SND(SND(SND(p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))`]
     RSUB_COORD_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* From the measure of the interface to the Haar measures (the indicator of  *)
(* box x ideles x dom x KMAX), and Fubini in the variable of the box.        *)
(* ------------------------------------------------------------------------- *)

let RSUB_UNFOLDED_FUBINI = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (ma:rsub_ad measure_space)
   (mK:rsub_gl measure_space) dom w (ph:rsub_gl->complex)
   (qr:rsub_ad#rsub_ad->real) xr. number_field (k:A ring) /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   (ma:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ fundamental_domain (principal_ideles (k:A
   ring)) (ring_mul (adele_ring (k:A ring))) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) /\ free_basis (integer_ring,ring_of_integers (k:A
   ring)) (ring_of_int (k:A ring)) (extension_degree (subfield_generated
   (k:A ring) {},(k:A ring)) I) (w:num->A) /\ cbd_box_measure (k:A ring) =
   measure_scale (inv(measure_value (ma:rsub_ad measure_space) (adelic_box
   (k:A ring) (w:num->A)))) (restrict_measure (ma:rsub_ad measure_space)
   (adelic_box (k:A ring) (w:num->A))) /\ continuous_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean) (ph:rsub_gl->complex) /\ (!(q:A^2^2)
   gx. q IN group_carrier(general_linear_group (k:A ring)) /\ gx IN
   group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) ==> (ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_matrix_map (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl))
   ((gx:rsub_gl)))) = (ph:rsub_gl->complex) gx) /\ borel_measurable_map
   (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring)),euclidean) (lift o (qr:rsub_ad#rsub_ad->real)) /\ (!p. &0 <=
   (qr:rsub_ad#rsub_ad->real) p) /\ measure_real_integrable (prod_measure
   (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))
   (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. (norm((ph:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) ==>
   measure_real_integrable (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl measure_space)))
   (\q. measure_real_integral ma (\x. if (x,q) IN (adelic_box (k:A ring)
   (w:num->A) CROSS measure_carrier (mi:rsub_ad measure_space) CROSS
   (dom:rsub_ad->bool) CROSS measure_carrier (mK:rsub_gl measure_space))
   then inv((idele_norm (k:A ring) (FST(SND(SND ((x,q))))))) *
   ((norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST ((x,q)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST(SND ((x,q)))):rsub_gl))))
   ((ring_mat2 (FST(SND(SND ((x,q))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))))
   rpow ((xr:real) - &1)) * (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND
   ((x,q)))))))$2$1,((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST ((x,q)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST(SND ((x,q)))):rsub_gl))))
   ((ring_mat2 (FST(SND(SND ((x,q))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))$2$2)) else &0)) /\
   measure_real_integral (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl measure_space)))
   (\q. measure_real_integral ma (\x. if (x,q) IN (adelic_box (k:A ring)
   (w:num->A) CROSS measure_carrier (mi:rsub_ad measure_space) CROSS
   (dom:rsub_ad->bool) CROSS measure_carrier (mK:rsub_gl measure_space))
   then inv((idele_norm (k:A ring) (FST(SND(SND ((x,q))))))) *
   ((norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST ((x,q)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST(SND ((x,q)))):rsub_gl))))
   ((ring_mat2 (FST(SND(SND ((x,q))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))))
   rpow ((xr:real) - &1)) * (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND
   ((x,q)))))))$2$1,((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST ((x,q)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST(SND ((x,q)))):rsub_gl))))
   ((ring_mat2 (FST(SND(SND ((x,q))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))$2$2)) else &0)) =
   measure_value ma (adelic_box (k:A ring) (w:num->A)) *
   measure_real_integral (prod_measure (cbd_box_measure (k:A ring))
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl
   measure_space)))) (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   (norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`;
                 `ph:rsub_gl->complex`; `qr:rsub_ad#rsub_ad->real`;
                 `xr:real`] RSUB_UNFOLDED_BOREL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bor")
   (CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "eqz"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
    RSUA_HAAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`; `ma:rsub_ad measure_space`]
    ADELIC_BOX_HAAR_MEASURE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "vp") THEN
  SUBGOAL_THEN
   `(adelic_box (k:A ring) (w:num->A)) IN measure_sets (ma:rsub_ad
   measure_space) /\ (dom:rsub_ad->bool) IN measure_sets (mi:rsub_ad
   measure_space)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                     `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
        RSUA_FACTOR_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`(adele_topology (k:A ring))`; `ma:rsub_ad
   measure_space`]
        BOREL_IN_IMP_MEASURE_SETS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [fundamental_domain])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (prod_measure (measure_scale (inv(measure_value
   (ma:rsub_ad measure_space) (adelic_box (k:A ring) (w:num->A))))
   (restrict_measure (ma:rsub_ad measure_space) (adelic_box (k:A ring)
   (w:num->A)))) (prod_measure (mi:rsub_ad measure_space) (prod_measure
   (restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool))
   (mK:rsub_gl measure_space)))) (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   inv((idele_norm (k:A ring) (FST(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2))) /\
   measure_real_integral (prod_measure (measure_scale (inv(measure_value
   (ma:rsub_ad measure_space) (adelic_box (k:A ring) (w:num->A))))
   (restrict_measure (ma:rsub_ad measure_space) (adelic_box (k:A ring)
   (w:num->A)))) (prod_measure (mi:rsub_ad measure_space) (prod_measure
   (restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool))
   (mK:rsub_gl measure_space)))) (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   inv((idele_norm (k:A ring) (FST(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2))) =
   measure_real_integral (prod_measure (measure_scale (inv(measure_value
   (ma:rsub_ad measure_space) (adelic_box (k:A ring) (w:num->A))))
   (restrict_measure (ma:rsub_ad measure_space) (adelic_box (k:A ring)
   (w:num->A)))) (prod_measure (mi:rsub_ad measure_space) (prod_measure
   (restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool))
   (mK:rsub_gl measure_space)))) (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   (norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`(prod_measure (measure_scale (inv(measure_value (ma:rsub_ad
   measure_space) (adelic_box (k:A ring) (w:num->A)))) (restrict_measure
   (ma:rsub_ad measure_space) (adelic_box (k:A ring) (w:num->A))))
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl
   measure_space))))`;
      `\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. inv((idele_norm (k:A ring)
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2))`;
      `\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. (norm((ph:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `p:rsub_ad#rsub_ad#rsub_ad#rsub_gl` THEN
      ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND] THEN
      ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; REAL_LT_INV_EQ;
                   RESTRICT_MEASURE] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "eqz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`ma:rsub_ad measure_space`; `(adelic_box (k:A ring)
   (w:num->A))`]
          MEASURE_SETS_SUBSET_CARRIER) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`mi:rsub_ad measure_space`; `dom:rsub_ad->bool`]
          MEASURE_SETS_SUBSET_CARRIER) THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`dom:rsub_ad->bool`;
    `\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. inv((idele_norm (k:A ring)
   (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2))`;
    `k:A ring`; `mK:rsub_gl measure_space`; `ma:rsub_ad measure_space`;
    `mi:rsub_ad measure_space`; `w:num->A`] RSUA_TRANSFER_X) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0i") (LABEL_TAC "g0v")) THEN
  MP_TAC(ISPECL
   [`ma:rsub_ad measure_space`; `(prod_measure (mi:rsub_ad measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl measure_space)))`;
    `\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. if p IN (adelic_box (k:A ring)
   (w:num->A) CROSS measure_carrier (mi:rsub_ad measure_space) CROSS
   (dom:rsub_ad->bool) CROSS measure_carrier (mK:rsub_gl measure_space))
   then inv((idele_norm (k:A ring) (FST(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) *
   ((norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))$2$2)) else &0`]
   PROD_FUBINI_POS_SWAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  REMOVE_THEN "g0v" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]));;

(* ------------------------------------------------------------------------- *)
(* The adelic box: measurable, of positive measure, inside the adeles.       *)
(* ------------------------------------------------------------------------- *)

let RSUB_BOX_FACTS = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (ma:rsub_ad measure_space)
   (mK:rsub_gl measure_space) w. number_field (k:A ring) /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   (ma:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ free_basis (integer_ring,ring_of_integers
   (k:A ring)) (ring_of_int (k:A ring)) (extension_degree
   (subfield_generated (k:A ring) {},(k:A ring)) I) (w:num->A) ==>
   (adelic_box (k:A ring) (w:num->A)) IN measure_sets ma /\ &0 <
   measure_value ma (adelic_box (k:A ring) (w:num->A)) /\ (!x. x IN
   (adelic_box (k:A ring) (w:num->A)) ==> x IN ring_carrier (adele_ring
   (k:A ring)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                   `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
      RSUA_FACTOR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(adele_topology (k:A ring))`; `ma:rsub_ad measure_space`]
      BOREL_IN_IMP_MEASURE_SETS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ADELIC_BOX_HAAR_MEASURE_POS THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
    MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                   `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
      RSUA_HAAR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The unfolded integrand at a point: a coefficient that does not depend on  *)
(* x times |ph(n(x) z(u) d(t) v)|^2.                                         *)
(* ------------------------------------------------------------------------- *)

let RSUB_FZ_POINT = prove
 (`!(k:A ring) x u t (v:rsub_gl) (ph:rsub_gl->complex)
   (qr:rsub_ad#rsub_ad->real) xr. number_field k /\ x IN ring_carrier
   (adele_ring (k:A ring)) /\ ring_unit (adele_ring (k:A ring))
   ((u:rsub_ad)) /\ ring_unit (adele_ring (k:A ring)) ((t:rsub_ad)) /\ v IN
   (adelic_maximal_compact (k:A ring)) ==> inv((idele_norm (k:A ring)
   ((t:rsub_ad)))) * ((norm((ph:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) ((x:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 ((u:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   ((u:rsub_ad)):rsub_gl)))) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) ((v:rsub_gl))))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring)))
   ((x:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl))))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) ((v:rsub_gl)))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl))))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) ((v:rsub_gl))))$2$1,((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring)))
   ((x:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl))))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) ((v:rsub_gl))))$2$2)) =
   ((qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring))
   ((u:rsub_ad)) (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A ring))
   ((u:rsub_ad)) (((v:rsub_gl))$2$2))) * ((idele_norm (k:A ring)
   ((u:rsub_ad))) rpow (&2 * xr - &2) * (idele_norm (k:A ring)
   ((t:rsub_ad))) rpow (xr - &2))) *
   norm((ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 ((u:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   ((u:rsub_ad)):rsub_gl)) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) ((v:rsub_gl))))))) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:rsub_ad`; `u:rsub_ad`; `t:rsub_ad`;
                 `v:rsub_gl`] RSUB_COORD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(idele_norm (k:A ring) ((u:rsub_ad)))`; `(idele_norm (k:A
   ring) ((t:rsub_ad)))`; `xr:real`] RSUB_WEIGHT_ARITH) THEN
  ASM_SIMP_TAC[IDELE_NORM_POS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[REAL_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The integral over x of the unfolded integrand on box x ideles x dom x     *)
(* KMAX at a point q = (u,t,v): the measure of the box times (for t in dom)  *)
(* the coefficient times the box integral of |ph(n(x) z(u) d(t) v)|^2.       *)
(* ------------------------------------------------------------------------- *)

let RSUB_BOX_SLICE = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (ma:rsub_ad measure_space)
   (mK:rsub_gl measure_space) dom w (ph:rsub_gl->complex)
   (qr:rsub_ad#rsub_ad->real) xr (q:rsub_ad#rsub_ad#rsub_gl). number_field
   (k:A ring) /\ haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\ haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   (ma:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ free_basis (integer_ring,ring_of_integers
   (k:A ring)) (ring_of_int (k:A ring)) (extension_degree
   (subfield_generated (k:A ring) {},(k:A ring)) I) (w:num->A) /\
   cbd_box_measure (k:A ring) = measure_scale (inv(measure_value
   (ma:rsub_ad measure_space) (adelic_box (k:A ring) (w:num->A))))
   (restrict_measure (ma:rsub_ad measure_space) (adelic_box (k:A ring)
   (w:num->A))) /\ ring_unit (adele_ring (k:A ring)) (FST q) /\ ring_unit
   (adele_ring (k:A ring)) (FST(SND q)) /\ SND(SND q) IN
   (adelic_maximal_compact (k:A ring)) ==> measure_real_integral ma (\x. if
   (x,q) IN (adelic_box (k:A ring) (w:num->A) CROSS measure_carrier
   (mi:rsub_ad measure_space) CROSS (dom:rsub_ad->bool) CROSS
   measure_carrier (mK:rsub_gl measure_space)) then inv((idele_norm (k:A
   ring) (FST(SND(SND ((x,q))))))) * ((norm((ph:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,q)))) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (FST(SND ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,q))))) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND
   ((x,q)))))))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST ((x,q)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST(SND ((x,q)))):rsub_gl))))
   ((ring_mat2 (FST(SND(SND ((x,q))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,q))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST ((x,q)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST(SND ((x,q)))):rsub_gl))))
   ((ring_mat2 (FST(SND(SND ((x,q))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))$2$1,((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND
   ((x,q)))))))$2$2)) else &0) = measure_value ma (adelic_box (k:A ring)
   (w:num->A)) * (if FST(SND q) IN dom then
   ((qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))) * measure_real_integral (cbd_box_measure k) (\x.
   norm((ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))))) pow 2)
   else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`;
                 `w:num->A`] RSUB_BOX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
    RSUA_HAAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `FST(SND(q:rsub_ad#rsub_ad#rsub_gl)) IN (dom:rsub_ad->bool)`
  THENL
   [SUBGOAL_THEN
     `!x:rsub_ad. (x,(q:rsub_ad#rsub_ad#rsub_gl)) IN (adelic_box (k:A ring)
   (w:num->A) CROSS measure_carrier (mi:rsub_ad measure_space) CROSS
   (dom:rsub_ad->bool) CROSS measure_carrier (mK:rsub_gl measure_space))
   <=> x IN (adelic_box (k:A ring) (w:num->A))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[IN_CROSS_FST_SND; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ma:rsub_ad measure_space`; `(adelic_box (k:A ring) (w:num->A))`;
      `\x:rsub_ad. inv((idele_norm (k:A ring) (FST(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))))) * ((norm((ph:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) (FST ((x,(q:rsub_ad#rsub_ad#rsub_gl))))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))))))
   pow 2 * (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) (FST ((x,(q:rsub_ad#rsub_ad#rsub_gl))))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))))))$2$1,((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))))))$2$2))`]
     MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_MEASURE_SCALE; REAL_LT_INV_EQ] THEN
    MP_TAC(REWRITE_RULE[] (ISPECL
     [`restrict_measure (ma:rsub_ad measure_space) (adelic_box (k:A ring)
   (w:num->A))`;
      `\x:rsub_ad. inv((idele_norm (k:A ring) (FST(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))))) * ((norm((ph:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) (FST ((x,(q:rsub_ad#rsub_ad#rsub_gl))))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))))))
   pow 2 * (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) (FST ((x,(q:rsub_ad#rsub_ad#rsub_gl))))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))))))$2$1,((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl)))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND
   ((x,(q:rsub_ad#rsub_ad#rsub_gl))))))))$2$2))`;
      `\x:rsub_ad. ((qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A
   ring)) (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))) * norm((ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))))) pow 2`]
     MEASURE_REAL_INTEGRAL_EQ_ON)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `x:rsub_ad` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RSUB_FZ_POINT THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_LMUL_ALL] THEN
    UNDISCH_TAC `&0 < measure_value (ma:rsub_ad measure_space) (adelic_box
   (k:A ring) (w:num->A))` THEN
    CONV_TAC REAL_FIELD;
    SUBGOAL_THEN
     `!x:rsub_ad. ~((x,(q:rsub_ad#rsub_ad#rsub_gl)) IN (adelic_box (k:A
   ring) (w:num->A) CROSS measure_carrier (mi:rsub_ad measure_space) CROSS
   (dom:rsub_ad->bool) CROSS measure_carrier (mK:rsub_gl measure_space)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[IN_CROSS_FST_SND; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication of the coordinate t by an idele preserves the measure nu,  *)
(* and the set ideles x dom x KMAX is measurable.                            *)
(* ------------------------------------------------------------------------- *)

let RSUB_TSCALE = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (ma:rsub_ad measure_space)
   (mK:rsub_gl measure_space) c. number_field (k:A ring) /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   (ma:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ ring_unit (adele_ring (k:A ring))
   ((c:rsub_ad)) ==> pushforward_measure (\q:rsub_ad#rsub_ad#rsub_gl. FST
   q,(ring_mul (adele_ring (k:A ring)) ((c:rsub_ad)) (FST(SND q))),SND(SND
   q)) (measure_carrier (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl measure_space))))
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mK:rsub_gl measure_space))) = (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl
   measure_space))) /\ (!q:rsub_ad#rsub_ad#rsub_gl. q IN measure_carrier
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mK:rsub_gl measure_space))) ==> (FST q,(ring_mul
   (adele_ring (k:A ring)) ((c:rsub_ad)) (FST(SND q))),SND(SND q)) IN
   measure_carrier (prod_measure (mi:rsub_ad measure_space) (prod_measure
   (mi:rsub_ad measure_space) (mK:rsub_gl measure_space))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
    RSUA_HAAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `pushforward_measure (ring_mul (adele_ring (k:A ring)) c)
      (measure_carrier (mi:rsub_ad measure_space)) mi = mi`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space)`) THEN
    REWRITE_TAC[haar_measure; left_invariant_measure; UNIT_GROUP;
                IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mi:rsub_ad measure_space`; `mK:rsub_gl measure_space`;
    `ring_mul (adele_ring (k:A ring)) (c:rsub_ad)`;
    `ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A ring))
   (c:rsub_ad))`;
    `\x:rsub_gl. x`; `\x:rsub_gl. x`] PROD_MEASURE_PUSHFORWARD_BIJ_BOTH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PUSHFORWARD_MEASURE_ID] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_ASSOC; RING_INV;
                 RING_UNIT_IN_CARRIER; RING_MUL_LINV; RING_MUL_RINV;
                 RING_MUL_LID];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`mi:rsub_ad measure_space`;
    `prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl measure_space)`;
    `\x:rsub_ad. x`; `\x:rsub_ad. x`;
    `\z:rsub_ad#rsub_gl. ring_mul (adele_ring (k:A ring)) (c:rsub_ad) (FST
   z), (\x:rsub_gl. x) (SND z)`;
    `\z:rsub_ad#rsub_gl. ring_mul (adele_ring (k:A ring)) (ring_inv
   (adele_ring (k:A ring)) (c:rsub_ad)) (FST z), (\x:rsub_gl. x) (SND z)`]
   PROD_MEASURE_PUSHFORWARD_BIJ_BOTH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PUSHFORWARD_MEASURE_ID; PROD_SIGMA_FINITE]; ALL_TAC] THEN
  REWRITE_TAC[] THEN SIMP_TAC[]);;

let RSUB_DSET_MEASURABLE = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (ma:rsub_ad measure_space)
   (mK:rsub_gl measure_space) dom. number_field (k:A ring) /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   (ma:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ dom IN measure_sets mi ==>
   (measure_carrier (mi:rsub_ad measure_space) CROSS (dom:rsub_ad->bool)
   CROSS measure_carrier (mK:rsub_gl measure_space)) IN measure_sets
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mK:rsub_gl measure_space)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
    RSUA_HAAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
  ASM_SIMP_TAC[PROD_SIGMA_FINITE; MEASURE_SETS_CARRIER] THEN
  MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
  ASM_REWRITE_TAC[MEASURE_SETS_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* For almost every (u,t,v) exactly one member of an enumeration of k^*      *)
(* moves t into the fundamental domain of the principal ideles by its        *)
(* inverse.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RSUB_AE_UNIQUE = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (ma:rsub_ad measure_space)
   (mK:rsub_gl measure_space) dom (en:num->A). number_field (k:A ring) /\
   haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology (k:A
   ring)) (mi:rsub_ad measure_space) /\ haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   (ma:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ fundamental_domain (principal_ideles (k:A
   ring)) (ring_mul (adele_ring (k:A ring))) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) /\ (ring_carrier (k:A ring) DELETE ring_0 (k:A
   ring)) = IMAGE en (:num) /\ (!m n. en m = en n ==> m = n) ==> measure_ae
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mK:rsub_gl measure_space))) (\q. ?!n. (FST q, (ring_mul
   (adele_ring (k:A ring)) (ring_inv (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (en n)))) (FST(SND q))), SND(SND q)) IN (measure_carrier
   (mi:rsub_ad measure_space) CROSS (dom:rsub_ad->bool) CROSS
   measure_carrier (mK:rsub_gl measure_space)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
    RSUA_HAAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (unit_group (adele_ring (k:A ring)))
   (principal_ideles (k:A ring))`;
    `ring_mul (adele_ring (k:A ring))`; `mi:rsub_ad measure_space`;
      `dom:rsub_ad->bool`]
   FUNDAMENTAL_DOMAIN_AE_UNIQUE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               PRINCIPAL_IDELES_SUBGROUP; COUNTABLE_PRINCIPAL_IDELES] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`unit_group (adele_ring (k:A ring))`; `principal_ideles
   (k:A ring)`]
      GROUP_ACTION_SUBGROUP_TRANSLATION) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `nt:rsub_ad->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "aet"))) THEN
  EXISTS_TAC
   `measure_carrier (mi:rsub_ad measure_space) CROSS
    ((nt:rsub_ad->bool) CROSS measure_carrier (mK:rsub_gl measure_space))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC PROD_MEASURE_NULL_CROSS_SND THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC PROD_MEASURE_NULL_CROSS_FST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q:rsub_ad#rsub_ad#rsub_gl` THEN
  ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS_FST_SND; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "aet" (MP_TAC o SPEC `FST(SND(q:rsub_ad#rsub_ad#rsub_gl))`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sub") THEN
  SUBGOAL_THEN
   `(!n. (adele_map (k:A ring) ((en:num->A) n)) IN principal_ideles k /\
   ring_unit (adele_ring (k:A ring)) ((adele_map (k:A ring) (en n)))) /\
   (!z. z IN principal_ideles (k:A ring) ==> ?n. z = (adele_map (k:A ring)
   ((en:num->A) n))) /\ (!m n. (adele_map (k:A ring) ((en:num->A) m)) =
   (adele_map (k:A ring) (en n)) ==> m = n)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(!c. ring_unit k c <=>
           c IN ring_carrier k /\ ~(c = ring_0 (k:A ring))) /\
      (!c d. c IN ring_carrier k /\ d IN ring_carrier k /\
             adele_map k c = adele_map k d ==> c = d)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
        ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (en:num->A) n IN ring_carrier k /\ ~(en n = ring_0 k)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(en:num->A) n IN (ring_carrier (k:A ring) DELETE ring_0
   (k:A ring))` MP_TAC THENL
       [ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
        REWRITE_TAC[IN_DELETE]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[RSUA_ADELE_MAP_FACTS]];
      REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `z:rsub_ad` THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(a:A) IN (ring_carrier (k:A ring) DELETE ring_0 (k:A
   ring))` MP_TAC THENL
       [REWRITE_TAC[IN_DELETE] THEN ASM_SMT_TAC[];
        ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN ASM_SMT_TAC[]];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN principal_ideles (k:A ring) ==> ring_inv (adele_ring (k:A
   ring)) z IN principal_ideles k /\ ring_unit (adele_ring (k:A ring))
   ((z:rsub_ad))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:rsub_ad` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`unit_group (adele_ring (k:A ring))`; `principal_ideles
   (k:A ring)`;
                   `z:rsub_ad`] IN_SUBGROUP_INV) THEN
    ASM_REWRITE_TAC[UNIT_GROUP] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `z0:rsub_ad` STRIP_ASSUME_TAC) (LABEL_TAC "zu")) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `?n. ring_inv (adele_ring (k:A ring)) z0 = (adele_map (k:A
   ring) ((en:num->A) n))`
    (X_CHOOSE_TAC `n0:num`) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `n0:num` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_INV_INV];
    MAP_EVERY X_GEN_TAC [`n1:num`; `n2:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `ring_inv (adele_ring (k:A ring)) ((adele_map (k:A ring) ((en:num->A)
   n1))) = ring_inv (adele_ring (k:A ring)) ((adele_map (k:A ring) (en
   n2)))`
    MP_TAC THENL
     [USE_THEN "zu" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o AP_TERM `ring_inv (adele_ring (k:A ring))`) THEN
      ASM_SIMP_TAC[RING_INV_INV]]]);;

(* ------------------------------------------------------------------------- *)
(* The target integrand of a form is measurable for nu.                      *)
(* ------------------------------------------------------------------------- *)

let RSUB_NORM_RPOW_CONTINUOUS = prove
 (`!(k:A ring) a. number_field k ==> continuous_map ((idele_topology (k:A
   ring)),euclideanreal) (\s. (idele_norm (k:A ring) ((s:rsub_ad))) rpow a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\s:real. s rpow a`]
    CONTINUOUS_MAP_IDELE_NORM_COMPOSE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN
  REWRITE_TAC[IN_ELIM_THM; REAL_LT_REFL]);;

let RSUB_HB_MEASURABLE = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (ma:rsub_ad measure_space)
   (mK:rsub_gl measure_space) (wf:rsub_gl->complex)
   (qr:rsub_ad#rsub_ad->real) xr. number_field (k:A ring) /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   (ma:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ continuous_map ((general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl
   topology),euclidean) (wf:rsub_gl->complex) /\ borel_measurable_map
   (prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring)),euclidean) (lift o (qr:rsub_ad#rsub_ad->real)) /\ (!p. &0 <=
   (qr:rsub_ad#rsub_ad->real) p) ==> measure_measurable (prod_measure
   (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad measure_space)
   (mK:rsub_gl measure_space))) (lift o (\q:rsub_ad#rsub_ad#rsub_gl.
   norm((wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
    RSUB_NU_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
   (LABEL_TAC "top") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (LABEL_TAC "opn") (CONJUNCTS_THEN2 (LABEL_TAC "czd")
   (CONJUNCTS_THEN2 (LABEL_TAC "cu") (LABEL_TAC "ct"))))))) THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
  EXISTS_TAC
   `lift o (\q:rsub_ad#rsub_ad#rsub_gl.
   (norm((wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))))$2$1,((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))$2$2)) *
   ((idele_norm (k:A ring) (FST q)) rpow (&2 * xr - &2) * (idele_norm (k:A
   ring) (FST(SND q))) rpow (xr - &2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_BOREL_MAP THEN EXISTS_TAC `(prod_topology
   (idele_topology (k:A ring)) (prod_topology (idele_topology (k:A ring))
   (subtopology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (adelic_maximal_compact
   (k:A ring)))))` THEN
    USE_THEN "top" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "opn" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`(prod_topology (idele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (subtopology (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring)))))`;
      `\q:rsub_ad#rsub_ad#rsub_gl.
   norm((wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))))$2$1,((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))$2$2)`;
      `\q:rsub_ad#rsub_ad#rsub_gl.
          (idele_norm (k:A ring) (FST q)) rpow (&2 * xr - &2) *
          (idele_norm (k:A ring) (FST(SND q))) rpow (xr - &2)`]
     BOREL_MEASURABLE_MAP_LIFT_O_MUL)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `lift o (\q:rsub_ad#rsub_ad#rsub_gl.
   norm((wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))))$2$1,((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))$2$2)) =
   (lift o (\gx:rsub_gl. norm((wf:rsub_gl->complex) gx) pow 2 *
   (qr:rsub_ad#rsub_ad->real)(gx$2$1,gx$2$2))) o
   (\q:rsub_ad#rsub_ad#rsub_gl. (ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`(general_linear_topology (adele_ring (k:A ring)) (adele_topology
   (k:A ring)):rsub_gl topology)`; `\gx:rsub_gl. norm((wf:rsub_gl->complex)
   gx) pow 2`;
        `\gx:rsub_gl. (qr:rsub_ad#rsub_ad->real)(gx$2$1,gx$2$2)`]
       BOREL_MEASURABLE_MAP_LIFT_O_MUL)) THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
        MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[ETA_AX];
        MP_TAC(BETA_RULE(ISPECL
         [`k:A ring`; `\gx:rsub_gl. &1`; `qr:rsub_ad#rsub_ad->real`]
         RSUA_H_FACTS)) THEN
        ASM_REWRITE_TAC[REAL_MUL_LID; REAL_POS; o_DEF] THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
          REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
          REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV];
          DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[o_DEF]];
        GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`(prod_topology (idele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (subtopology (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring)))))`; `(idele_topology (k:A ring))`;
     `euclideanreal`;
          `\q:rsub_ad#rsub_ad#rsub_gl. FST q`;
          `\s:rsub_ad. (idele_norm (k:A ring) ((s:rsub_ad))) rpow (&2 * xr
   - &2)`]
         CONTINUOUS_MAP_COMPOSE) THEN
        ASM_SIMP_TAC[RSUB_NORM_RPOW_CONTINUOUS; o_DEF];
        MP_TAC(ISPECL
         [`(prod_topology (idele_topology (k:A ring)) (prod_topology
   (idele_topology (k:A ring)) (subtopology (general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)
   (adelic_maximal_compact (k:A ring)))))`; `(idele_topology (k:A ring))`;
     `euclideanreal`;
          `\q:rsub_ad#rsub_ad#rsub_gl. FST(SND q)`;
          `\s:rsub_ad. (idele_norm (k:A ring) ((s:rsub_ad))) rpow (xr - &2)`]
         CONTINUOUS_MAP_COMPOSE) THEN
        ASM_SIMP_TAC[RSUB_NORM_RPOW_CONTINUOUS; o_DEF]];
      GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_POW_2; RPOW_POS_LE; IDELE_NORM_POS_LE]];
    X_GEN_TAC `q:rsub_ad#rsub_ad#rsub_gl` THEN
    USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_CROSS_FST_SND; IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(ring_0(adele_ring (k:A ring)))`;
       `FST(q:rsub_ad#rsub_ad#rsub_gl)`;
      `FST(SND(q:rsub_ad#rsub_ad#rsub_gl))`;
      `SND(SND(q:rsub_ad#rsub_ad#rsub_gl))`] RSUB_COORD_FACTS) THEN
    ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* The partial sums of the translates of the target integrand by the         *)
(* elements of k^* at a point q = (u,t,v) converge to the integral over the  *)
(* box of the unfolded integrand (divided by the measure of the box): for t  *)
(* in dom this is Parseval's formula of the form, off dom both are 0.        *)
(* ------------------------------------------------------------------------- *)

let RSUB_TRANSLATE_SUMS = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (ma:rsub_ad measure_space)
   (mK:rsub_gl measure_space) dom w (ph:rsub_gl->complex)
   (wf:rsub_gl->complex) (qr:rsub_ad#rsub_ad->real) xr (en:num->A)
   (q:rsub_ad#rsub_ad#rsub_gl). number_field (k:A ring) /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   (ma:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ free_basis (integer_ring,ring_of_integers
   (k:A ring)) (ring_of_int (k:A ring)) (extension_degree
   (subfield_generated (k:A ring) {},(k:A ring)) I) (w:num->A) /\
   cbd_box_measure (k:A ring) = measure_scale (inv(measure_value
   (ma:rsub_ad measure_space) (adelic_box (k:A ring) (w:num->A))))
   (restrict_measure (ma:rsub_ad measure_space) (adelic_box (k:A ring)
   (w:num->A))) /\ continuous_map ((general_linear_topology (adele_ring
   (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology),euclidean)
   ((ph:rsub_gl->complex):rsub_gl->complex) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group (k:A ring)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   (ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_map (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl))
   ((gx:rsub_gl)))) = (ph:rsub_gl->complex) gx) /\ continuous_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean)
   ((wf:rsub_gl->complex):rsub_gl->complex) /\ (!gx. gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==> ((\al.
   (wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((adele_map (k:A ring) ((al:A)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))) *
   cnj((wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((adele_map (k:A ring) ((al:A)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))))) family_sums measure_integral
   (cbd_box_measure (k:A ring)) (\x. (ph:rsub_gl->complex)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring)))
   ((x:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))) *
   cnj((ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl))))))) (ring_carrier (k:A ring) DELETE
   ring_0 (k:A ring))) /\ (ring_carrier (k:A ring) DELETE ring_0 (k:A
   ring)) = IMAGE en (:num) /\ (!m n. en m = en n ==> m = n) /\ ring_unit
   (adele_ring (k:A ring)) (FST q) /\ ring_unit (adele_ring (k:A ring))
   (FST(SND q)) /\ SND(SND q) IN (adelic_maximal_compact (k:A ring)) ==>
   ((\N. sum (0..N) (\n. if q IN (measure_carrier (mi:rsub_ad
   measure_space) CROSS (dom:rsub_ad->bool) CROSS measure_carrier
   (mK:rsub_gl measure_space)) then
   norm((wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (en n))) (FST(SND q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (en
   n))) (FST(SND q))))) rpow ((xr:real) - &2)) else &0)) --->
   inv(measure_value ma (adelic_box (k:A ring) (w:num->A))) *
   measure_real_integral ma (\x. if (x,q) IN (adelic_box (k:A ring)
   (w:num->A) CROSS measure_carrier (mi:rsub_ad measure_space) CROSS
   (dom:rsub_ad->bool) CROSS measure_carrier (mK:rsub_gl measure_space))
   then inv((idele_norm (k:A ring) (FST(SND(SND ((x,q))))))) *
   ((norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST ((x,q)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST(SND ((x,q)))):rsub_gl))))
   ((ring_mat2 (FST(SND(SND ((x,q))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))))
   rpow ((xr:real) - &1)) * (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND
   ((x,q)))))))$2$1,((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST ((x,q)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST(SND ((x,q)))):rsub_gl))))
   ((ring_mat2 (FST(SND(SND ((x,q))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))$2$2)) else &0))
   sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN rsub_boxeq_tac THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `ma:rsub_ad measure_space`;
    `mK:rsub_gl measure_space`; `dom:rsub_ad->bool`; `w:num->A`;
    `ph:rsub_gl->complex`; `qr:rsub_ad#rsub_ad->real`; `xr:real`;
    `q:rsub_ad#rsub_ad#rsub_gl`] RSUB_BOX_SLICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`;
                 `w:num->A`] RSUB_BOX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!r. inv(measure_value (ma:rsub_ad measure_space) (adelic_box (k:A ring)
   (w:num->A))) * measure_value ma (adelic_box (k:A ring) (w:num->A)) * r =
   r`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    UNDISCH_TAC `&0 < measure_value (ma:rsub_ad measure_space) (adelic_box
   (k:A ring) (w:num->A))` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
    RSUA_HAAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_CROSS_FST_SND; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN REWRITE_TAC[SUM_0; REALLIM_CONST] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(ring_0(adele_ring (k:A ring)))`;
     `FST(q:rsub_ad#rsub_ad#rsub_gl)`;
    `FST(SND(q:rsub_ad#rsub_ad#rsub_gl))`;
    `SND(SND(q:rsub_ad#rsub_ad#rsub_gl))`] RSUB_COORD_FACTS) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    LABEL_TAC "al" (last(CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!n. (en:num->A) n IN ring_carrier k /\ ~(en n = ring_0 k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(en:num->A) n IN (ring_carrier (k:A ring) DELETE ring_0
   (k:A ring))` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
      REWRITE_TAC[IN_DELETE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. norm((wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) ((en:num->A) n)))
   (FST(SND q)))) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring)
   ((en:num->A) n))) (FST(SND q))))) rpow ((xr:real) - &2)) =
   ((qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))) * norm((wf:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_mat2 ((adele_map (k:A ring) (en n))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))))) pow 2`
  (fun th -> REWRITE_TAC[th; SUM_LMUL]) THENL
   [GEN_TAC THEN
    REMOVE_THEN "al" (MP_TAC o SPEC `(en:num->A) n`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_MUL_AC];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_LMUL THEN
  MP_TAC(ISPECL
   [`en:num->A`; `(ring_carrier (k:A ring) DELETE ring_0 (k:A ring))`;
    `\al:A. norm((wf:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_mat2 ((adele_map (k:A ring) ((al:A)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))))) pow 2`;
    `measure_real_integral (cbd_box_measure (k:A ring)) (\x.
   norm((ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))))) pow 2)`]
   FAMILY_SUMS_ENUMERATION_REALLIM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RSUB_FORM_PARSEVAL_REAL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The unfolded chain. For a form (ph,wf) whose unfolded integrand is        *)
(* integrable on box x ideles x dom x KMAX, the target integrand is          *)
(* integrable on ideles x ideles x KMAX, with the same integral.             *)
(* ------------------------------------------------------------------------- *)

let RSUB_UNFOLDED_CHAIN = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (ma:rsub_ad measure_space)
   (mK:rsub_gl measure_space) dom w (ph:rsub_gl->complex)
   (wf:rsub_gl->complex) (qr:rsub_ad#rsub_ad->real) xr. number_field (k:A
   ring) /\ haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\ haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   (ma:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ fundamental_domain (principal_ideles (k:A
   ring)) (ring_mul (adele_ring (k:A ring))) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) /\ free_basis (integer_ring,ring_of_integers (k:A
   ring)) (ring_of_int (k:A ring)) (extension_degree (subfield_generated
   (k:A ring) {},(k:A ring)) I) (w:num->A) /\ cbd_box_measure (k:A ring) =
   measure_scale (inv(measure_value (ma:rsub_ad measure_space) (adelic_box
   (k:A ring) (w:num->A)))) (restrict_measure (ma:rsub_ad measure_space)
   (adelic_box (k:A ring) (w:num->A))) /\ continuous_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean)
   ((ph:rsub_gl->complex):rsub_gl->complex) /\ (!(q:A^2^2) gx. q IN
   group_carrier(general_linear_group (k:A ring)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   (ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_map (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl))
   ((gx:rsub_gl)))) = (ph:rsub_gl->complex) gx) /\ continuous_map
   ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology),euclidean)
   ((wf:rsub_gl->complex):rsub_gl->complex) /\ (!gx. gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==> ((\al.
   (wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((adele_map (k:A ring) ((al:A)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))) *
   cnj((wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((adele_map (k:A ring) ((al:A)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))))) family_sums measure_integral
   (cbd_box_measure (k:A ring)) (\x. (ph:rsub_gl->complex)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring)))
   ((x:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl)))) *
   cnj((ph:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (ring_1(adele_ring (k:A ring))) ((x:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((gx:rsub_gl))))))) (ring_carrier (k:A ring) DELETE
   ring_0 (k:A ring))) /\ borel_measurable_map (prod_topology
   (adele_topology (k:A ring)) (adele_topology (k:A ring)),euclidean) (lift
   o (qr:rsub_ad#rsub_ad->real)) /\ (!p. &0 <= (qr:rsub_ad#rsub_ad->real)
   p) /\ measure_real_integrable (prod_measure (cbd_box_measure (k:A ring))
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl
   measure_space)))) (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   (norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) ==>
   measure_real_integrable (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl measure_space)))
   (\q:rsub_ad#rsub_ad#rsub_gl. norm((wf:rsub_gl->complex)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))) /\ measure_real_integral (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl measure_space)))
   (\q:rsub_ad#rsub_ad#rsub_gl. norm((wf:rsub_gl->complex)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))) = measure_real_integral (prod_measure (cbd_box_measure (k:A ring))
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl
   measure_space)))) (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   (norm((ph:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN rsub_boxeq_tac THEN
  SUBGOAL_THEN
   `?en:num->A. (ring_carrier (k:A ring) DELETE ring_0 (k:A ring)) = IMAGE
   en (:num) /\ (!m n. en m = en n ==> m = n)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC COUNTABLE_AS_INJECTIVE_IMAGE THEN
    REWRITE_TAC[INFINITE; FINITE_DELETE; COUNTABLE_DELETE] THEN
    REWRITE_TAC[GSYM INFINITE] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_CARRIER_COUNTABLE;
                 RSUA_NUMBER_FIELD_INFINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_unit (adele_ring (k:A ring)) ((adele_map (k:A ring)
   ((en:num->A) n))) /\ ring_unit (adele_ring (k:A ring)) (ring_inv
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (en n))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
    REWRITE_TAC[RING_UNIT_INV] THEN
    SUBGOAL_THEN `(en:num->A) n IN (ring_carrier (k:A ring) DELETE ring_0
   (k:A ring))` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
      REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
      ASM_SMT_TAC[RSUA_ADELE_MAP_FACTS]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [fundamental_domain]) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                 `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`;
                 `w:num->A`] RSUB_BOX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `ma:rsub_ad measure_space`;
    `mK:rsub_gl measure_space`; `dom:rsub_ad->bool`; `w:num->A`;
    `ph:rsub_gl->complex`; `qr:rsub_ad#rsub_ad->real`; `xr:real`]
   RSUB_UNFOLDED_FUBINI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vi") (LABEL_TAC "vv")) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`(prod_measure (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mK:rsub_gl measure_space)))`;
    `\(n:num) (q:rsub_ad#rsub_ad#rsub_gl). FST q,(ring_mul (adele_ring (k:A
   ring)) (ring_inv (adele_ring (k:A ring)) ((adele_map (k:A ring)
   ((en:num->A) n)))) (FST(SND q))), SND(SND q)`;
    `\(n:num) (q:rsub_ad#rsub_ad#rsub_gl). FST q,(ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) ((en:num->A) n))) (FST(SND q))),SND(SND q)`;
    `(measure_carrier (mi:rsub_ad measure_space) CROSS (dom:rsub_ad->bool)
   CROSS measure_carrier (mK:rsub_gl measure_space))`;
    `\q:rsub_ad#rsub_ad#rsub_gl.
   norm((wf:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   (qr:rsub_ad#rsub_ad->real)((ring_mul (adele_ring (k:A ring)) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))`;
    `\q:rsub_ad#rsub_ad#rsub_gl. inv(measure_value ma (adelic_box (k:A
   ring) (w:num->A))) * measure_real_integral ma (\x. if (x,q) IN
   (adelic_box (k:A ring) (w:num->A) CROSS measure_carrier (mi:rsub_ad
   measure_space) CROSS (dom:rsub_ad->bool) CROSS measure_carrier
   (mK:rsub_gl measure_space)) then inv((idele_norm (k:A ring) (FST(SND(SND
   ((x,q))))))) * ((norm((ph:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND ((x,q))))))))
   pow 2 * (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,q)))) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (FST(SND ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,q))))) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND
   ((x,q))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST ((x,q)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST(SND ((x,q)))):rsub_gl))))
   ((ring_mat2 (FST(SND(SND ((x,q))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))$2$1,((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND
   ((x,q)))))))$2$2)) else &0)`]
   MEASURE_REAL_INTEGRABLE_UNFOLD_SEQUENCE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `mi:rsub_ad measure_space`; `ma:rsub_ad measure_space`;
        `mK:rsub_gl measure_space`;
        `ring_inv (adele_ring (k:A ring)) ((adele_map (k:A ring)
   ((en:num->A) n)))`] RSUB_TSCALE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `mi:rsub_ad measure_space`; `ma:rsub_ad measure_space`;
        `mK:rsub_gl measure_space`; `(adele_map (k:A ring) ((en:num->A) n))`]
          RSUB_TSCALE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
      MAP_EVERY X_GEN_TAC [`n:num`; `q:rsub_ad#rsub_ad#rsub_gl`] THEN
      MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                     `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
        RSUB_NU_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      REWRITE_TAC[IN_CROSS_FST_SND; IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID; RING_INV;
                   RING_UNIT_IN_CARRIER] THEN
      REWRITE_TAC[PAIR];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `mi:rsub_ad measure_space`; `ma:rsub_ad measure_space`;
        `mK:rsub_gl measure_space`;
        `ring_inv (adele_ring (k:A ring)) ((adele_map (k:A ring)
   ((en:num->A) n)))`] RSUB_TSCALE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      MATCH_MP_TAC RSUB_DSET_MEASURABLE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `ma:rsub_ad measure_space`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RSUB_HB_MEASURABLE THEN
      EXISTS_TAC `ma:rsub_ad measure_space` THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_LE_POW_2; RPOW_POS_LE; IDELE_NORM_POS_LE];
      MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC
       `\q:rsub_ad#rsub_ad#rsub_gl. ?!n. (FST q, (ring_mul (adele_ring (k:A
   ring)) (ring_inv (adele_ring (k:A ring)) ((adele_map (k:A ring)
   ((en:num->A) n)))) (FST(SND q))), SND(SND q)) IN (measure_carrier
   (mi:rsub_ad measure_space) CROSS (dom:rsub_ad->bool) CROSS
   measure_carrier (mK:rsub_gl measure_space))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RSUB_AE_UNIQUE THEN
        EXISTS_TAC `ma:rsub_ad measure_space` THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      MP_TAC(ISPECL
       [`(prod_measure (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mK:rsub_gl measure_space)))`;
        `\q:rsub_ad#rsub_ad#rsub_gl. measure_real_integral ma (\x. if (x,q)
   IN (adelic_box (k:A ring) (w:num->A) CROSS measure_carrier (mi:rsub_ad
   measure_space) CROSS (dom:rsub_ad->bool) CROSS measure_carrier
   (mK:rsub_gl measure_space)) then inv((idele_norm (k:A ring) (FST(SND(SND
   ((x,q))))))) * ((norm((ph:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND ((x,q))))))))
   pow 2 * (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,q)))) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (FST(SND ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,q))))) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND
   ((x,q))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST ((x,q)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST(SND ((x,q)))):rsub_gl))))
   ((ring_mat2 (FST(SND(SND ((x,q))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))$2$1,((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND
   ((x,q)))))))$2$2)) else &0)`;
        `inv(measure_value (ma:rsub_ad measure_space) (adelic_box (k:A
   ring) (w:num->A)))`]
       MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]);
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      X_GEN_TAC `q:rsub_ad#rsub_ad#rsub_gl` THEN
      MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`;
                     `ma:rsub_ad measure_space`; `mK:rsub_gl measure_space`]
        RSUB_NU_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      REWRITE_TAC[IN_CROSS_FST_SND; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `mi:rsub_ad measure_space`; `ma:rsub_ad measure_space`;
        `mK:rsub_gl measure_space`; `dom:rsub_ad->bool`; `w:num->A`;
        `ph:rsub_gl->complex`; `wf:rsub_gl->complex`;
        `qr:rsub_ad#rsub_ad->real`; `xr:real`; `en:num->A`;
        `q:rsub_ad#rsub_ad#rsub_gl`] RSUB_TRANSLATE_SUMS) THEN
      ASM_REWRITE_TAC[IN_CROSS_FST_SND; IN_ELIM_THM]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(prod_measure (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mK:rsub_gl measure_space)))`;
    `\q:rsub_ad#rsub_ad#rsub_gl. measure_real_integral ma (\x. if (x,q) IN
   (adelic_box (k:A ring) (w:num->A) CROSS measure_carrier (mi:rsub_ad
   measure_space) CROSS (dom:rsub_ad->bool) CROSS measure_carrier
   (mK:rsub_gl measure_space)) then inv((idele_norm (k:A ring) (FST(SND(SND
   ((x,q))))))) * ((norm((ph:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND ((x,q))))))))
   pow 2 * (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (ring_1(adele_ring (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND
   ((x,q)))) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (FST(SND ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND
   ((x,q))))) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND
   ((x,q))))))))) rpow ((xr:real) - &1)) *
   (qr:rsub_ad#rsub_ad->real)(((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (ring_1(adele_ring (k:A ring))) (FST ((x,q)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q)))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST(SND ((x,q)))):rsub_gl))))
   ((ring_mat2 (FST(SND(SND ((x,q))))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND(SND ((x,q)))))))$2$1,((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring
   (k:A ring))) (FST ((x,q))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)) ((ring_mat2 (FST(SND ((x,q))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((x,q)))):rsub_gl)))) ((ring_mat2 (FST(SND(SND ((x,q)))))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) (SND(SND(SND
   ((x,q)))))))$2$2)) else &0)`;
    `inv(measure_value (ma:rsub_ad measure_space) (adelic_box (k:A ring)
   (w:num->A)))`]
   MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  UNDISCH_TAC `&0 < measure_value (ma:rsub_ad measure_space) (adelic_box
   (k:A ring) (w:num->A))` THEN
  CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* The tensor: the function Re(cbd_rs_tensor k c d v1 v2 p) of a pair of     *)
(* adeles is Borel and nonnegative, and the tensor is its image in the       *)
(* complex numbers.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A coset v + d * (integral finite adeles), d a finite idele, is open.      *)
(* ------------------------------------------------------------------------- *)

let RSUB_COSET_OPEN = prove
 (`!(k:A ring) d v. number_field k /\ ring_unit
   (finite_adele_ring(ring_of_integers (k:A ring))) d /\ v IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) ==> open_in
   (finite_adele_topology (ring_of_integers k)) {y | ?z. z IN
   (integral_finite_adeles(ring_of_integers (k:A ring))) /\ y = ring_add
   (finite_adele_ring(ring_of_integers (k:A ring))) v (ring_mul
   (finite_adele_ring(ring_of_integers (k:A ring))) d z)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_INTEGRAL_FINITE_ADELES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPSPACE_FINITE_ADELE_TOPOLOGY) THEN
  SUBGOAL_THEN `(integral_finite_adeles(ring_of_integers (k:A ring)))
   SUBSET ring_carrier (finite_adele_ring(ring_of_integers (k:A ring)))`
     ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC OPEN_IN_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | ?z. z IN (integral_finite_adeles(ring_of_integers (k:A ring))) /\
   y = ring_add (finite_adele_ring(ring_of_integers (k:A ring))) v
   (ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) d z)} = {y |
   y IN topspace(finite_adele_topology (ring_of_integers (k:A ring))) /\
   (\y. ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
   (finite_adele_ring(ring_of_integers (k:A ring))) d) (ring_sub
   (finite_adele_ring(ring_of_integers (k:A ring))) y v)) y IN
   (integral_finite_adeles(ring_of_integers (k:A ring)))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_AFFINE_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* One factor of the tensor: the Gaussian of the infinite part times the     *)
(* indicator of a coset of the finite part.                                  *)
(* ------------------------------------------------------------------------- *)

let RSUB_GT_BOREL = prove
 (`!(k:A ring) c d v. number_field k /\ ring_unit
   (finite_adele_ring(ring_of_integers (k:A ring))) d /\ v IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) ==>
   borel_measurable_map ((adele_topology (k:A ring)),euclidean) (lift o
   (\x:rsub_ad. exp(--c * sum (complex_embeddings k) (\e. norm(FST x e) pow
   2)) * (if ?z. z IN (integral_finite_adeles(ring_of_integers (k:A ring)))
   /\ SND x = ring_add (finite_adele_ring(ring_of_integers (k:A ring))) v
   (ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) d z) then &1
   else &0)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_EQ THEN
  EXISTS_TAC
   `lift o (\x:rsub_ad. if x IN {x | x IN topspace (adele_topology (k:A
   ring)) /\ SND x IN {y | ?z. z IN
   (integral_finite_adeles(ring_of_integers (k:A ring))) /\ y = ring_add
   (finite_adele_ring(ring_of_integers (k:A ring))) v (ring_mul
   (finite_adele_ring(ring_of_integers (k:A ring))) d z)}} then exp(--c *
   sum (complex_embeddings (k:A ring)) (\e. norm(FST x e) pow 2)) else &0)`
     THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_THM; IN_ELIM_THM] THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_CASES_ZERO THEN CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))` THEN
    ASM_SIMP_TAC[RSUB_COSET_OPEN] THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
  REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
  SUBGOAL_THEN
   `(\x:rsub_ad. exp(--c * sum (complex_embeddings (k:A ring))
                                (\e. norm(FST x e) pow 2))) =
    exp o (\x. --c * sum (complex_embeddings k) (\e. norm(FST x e) pow 2))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `euclideanreal` THEN
  REWRITE_TAC[CONTINUOUS_MAP_REAL_EXP] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
  MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
  MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
  SUBGOAL_THEN
   `(\x:rsub_ad. FST x (e:A->complex)) = (\z. z e) o FST`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
  REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST] THEN
  REWRITE_TAC[infinite_adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
  MP_TAC(ISPECL
   [`\em:A->complex. euclidean:(complex)topology`;
    `complex_embeddings (k:A ring)`; `e:A->complex`]
   CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tensor.                                                               *)
(* ------------------------------------------------------------------------- *)

let RSUB_TENSOR_FACTS = prove
 (`!(k:A ring) c d v1 v2. number_field k /\ &0 < (c:real) /\ ring_unit
   (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) ==>
   borel_measurable_map (prod_topology (adele_topology (k:A ring))
   (adele_topology (k:A ring)),euclidean) (lift o (\p. Re(cbd_rs_tensor k c
   d v1 v2 p))) /\ (!p. &0 <= Re(cbd_rs_tensor k c d v1 v2 p)) /\ (!p.
   cbd_rs_tensor k c d v1 v2 p = Cx(Re(cbd_rs_tensor k c d v1 v2 p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. cbd_rs_tensor (k:A ring) c d v1 v2 p = Cx((exp(--c * sum
   (complex_embeddings k) (\e. norm(FST(FST p) e) pow 2)) * (if ?z. z IN
   (integral_finite_adeles(ring_of_integers (k:A ring))) /\ SND(FST p) =
   ring_add (finite_adele_ring(ring_of_integers (k:A ring))) v1 (ring_mul
   (finite_adele_ring(ring_of_integers (k:A ring))) d z) then &1 else &0))
   * (exp(--c * sum (complex_embeddings k) (\e. norm(FST(SND p) e) pow 2))
   * (if ?z. z IN (integral_finite_adeles(ring_of_integers (k:A ring))) /\
   SND(SND p) = ring_add (finite_adele_ring(ring_of_integers (k:A ring)))
   v2 (ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) d z) then
   &1 else &0)))`
  (fun th -> REWRITE_TAC[th; RE_CX]) THENL
   [GEN_TAC THEN REWRITE_TAC[cbd_rs_tensor; CX_MUL] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))`;
      `\p:rsub_ad#rsub_ad. exp(--c * sum (complex_embeddings (k:A ring))
   (\e. norm(FST(FST p) e) pow 2)) * (if ?z. z IN
   (integral_finite_adeles(ring_of_integers (k:A ring))) /\ SND(FST p) =
   ring_add (finite_adele_ring(ring_of_integers (k:A ring))) v1 (ring_mul
   (finite_adele_ring(ring_of_integers (k:A ring))) d z) then &1 else &0)`;
      `\p:rsub_ad#rsub_ad. exp(--c * sum (complex_embeddings (k:A ring))
   (\e. norm(FST(SND p) e) pow 2)) * (if ?z. z IN
   (integral_finite_adeles(ring_of_integers (k:A ring))) /\ SND(SND p) =
   ring_add (finite_adele_ring(ring_of_integers (k:A ring))) v2 (ring_mul
   (finite_adele_ring(ring_of_integers (k:A ring))) d z) then &1 else &0)`]
     BOREL_MEASURABLE_MAP_LIFT_O_MUL)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))`; `(adele_topology (k:A ring))`; `euclidean:(real^1)topology`;
        `FST:rsub_ad#rsub_ad->rsub_ad`;
        `lift o (\x:rsub_ad. exp(--c * sum (complex_embeddings (k:A ring))
   (\e. norm(FST x e) pow 2)) * (if ?z. z IN
   (integral_finite_adeles(ring_of_integers (k:A ring))) /\ SND x =
   ring_add (finite_adele_ring(ring_of_integers (k:A ring))) v1 (ring_mul
   (finite_adele_ring(ring_of_integers (k:A ring))) d z) then &1 else &0))`]
       BOREL_MEASURABLE_MAP_COMPOSE) THEN
      ASM_SIMP_TAC[RSUB_GT_BOREL; CONTINUOUS_IMP_BOREL_MEASURABLE_MAP;
                   CONTINUOUS_MAP_FST] THEN
      REWRITE_TAC[o_DEF];
      MP_TAC(ISPECL
       [`prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))`; `(adele_topology (k:A ring))`; `euclidean:(real^1)topology`;
        `SND:rsub_ad#rsub_ad->rsub_ad`;
        `lift o (\x:rsub_ad. exp(--c * sum (complex_embeddings (k:A ring))
   (\e. norm(FST x e) pow 2)) * (if ?z. z IN
   (integral_finite_adeles(ring_of_integers (k:A ring))) /\ SND x =
   ring_add (finite_adele_ring(ring_of_integers (k:A ring))) v2 (ring_mul
   (finite_adele_ring(ring_of_integers (k:A ring))) d z) then &1 else &0))`]
       BOREL_MEASURABLE_MAP_COMPOSE) THEN
      ASM_SIMP_TAC[RSUB_GT_BOREL; CONTINUOUS_IMP_BOREL_MEASURABLE_MAP;
                   CONTINUOUS_MAP_SND] THEN
      REWRITE_TAC[o_DEF];
      GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_POS]];
    GEN_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_POS]]);;

(* ========================================================================= *)
(* The member case: the unfolded integrand of a member of a class space      *)
(* (central character of modulus 1) for the tensor is integrable.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The theta sum of the tensor is the image of a real unordered sum.         *)
(* ------------------------------------------------------------------------- *)

let RSUB_THETA_REAL = prove
 (`!(k:A ring) c d v1 v2 t (gx:rsub_gl). number_field k /\ &0 < (c:real) /\
   ring_unit (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\ ring_unit
   (adele_ring (k:A ring)) ((t:rsub_ad)) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   family_summable ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2))))))))))) /\ (!ab. &0 <=
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))) /\ &0 <=
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))))) /\ cbd_rs_theta k
   (cbd_rs_tensor (k:A ring) c d v1 v2) t gx = Cx(drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2)))))))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`;
                 `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                 `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                 `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    RSUB_TENSOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun tf ->
   let cx = CONJUNCT2(CONJUNCT2 tf) in
   ASSUME_TAC(CONJUNCT1(CONJUNCT2 tf)) THEN
  MP_TAC(CONV_RULE(DEPTH_CONV rsub_unpair_conv) (ISPECL
   [`k:A ring`; `c:real`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `t:rsub_ad`; `gx:rsub_gl`] RS_THETA_SUMMABLE)) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [cx] THEN
  REWRITE_TAC[FAMILY_SUMMABLE_CX] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE
   (ring_0 (k:A ring),ring_0 (k:A ring)))`;
      `\ab:A#A. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul
   (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2))))))))))`;
      `family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab:A#A.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))))`]
     FAMILY_SUMS_DROP_POS) THEN
    ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM; LIFT_DROP];
    DISCH_THEN(K ALL_TAC)] THEN
  REWRITE_TAC[cbd_rs_theta] THEN
  CONV_TAC(DEPTH_CONV rsub_unpair_conv) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [cx] THEN
  MATCH_MP_TAC FAMILY_SUM_CX THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The character xc * cnj xc * |.|^-2 of a character xc of modulus 1 is 1 on *)
(* the ideles; the invariant function of a member scales by |t|^(2x) under   *)
(* the centre.                                                               *)
(* ------------------------------------------------------------------------- *)

let RSUB_ET_ONE = prove
 (`!(k:A ring) (xc:rsub_ad->complex) t. number_field k /\ has_modulus k xc
   (&1) /\ ring_unit (adele_ring (k:A ring)) ((t:rsub_ad)) ==> xc t *
   cnj(xc t) * Cx((idele_norm (k:A ring) ((t:rsub_ad))) rpow (-- &2)) =
   Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:rsub_ad` o
    GEN_REWRITE_RULE I [has_modulus]) THEN
  ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ] THEN
  ASM_REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; CX_INJ; RPOW_NEG; RPOW_POW] THEN
  MATCH_MP_TAC REAL_MUL_RINV THEN REWRITE_TAC[REAL_POW_EQ_0] THEN
  ASM_MESON_TAC[IDELE_NORM_POS; REAL_LT_IMP_NZ]);;

let RSUB_SCALE_ARITH = prove
 (`!a n D xr:real.
        &0 < a
        ==> (a * n) pow 2 * (a pow 2 * D) rpow (xr - &1) =
            a rpow (&2 * xr) * (n pow 2 * D rpow (xr - &1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a rpow (&2 * xr) = a pow 2 * (a pow 2) rpow (xr - &1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE; GSYM RPOW_ADD] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_MUL; RPOW_MUL; REAL_MUL_AC]]);;

let RSUB_MEMBER_SCALE = prove
 (`!(k:A ring) s0 xc U s chis tb (y:rsub_gl->complex) xr t (gx:rsub_gl).
   number_field k /\ has_modulus k xc (&1) /\ y IN cbd_class_space k s0 xc
   U s chis tb /\ ring_unit (adele_ring (k:A ring)) ((t:rsub_ad)) /\ gx IN
   group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) ==> (ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   ((t:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) ((t:rsub_ad)):rsub_gl)) ((gx:rsub_gl))) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) /\
   (norm((y:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl))))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))))) rpow ((xr:real) - &1)) = (idele_norm (k:A ring)
   ((t:rsub_ad))) rpow (&2 * xr) * (norm((y:rsub_gl->complex)
   ((gx:rsub_gl))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow ((xr:real) - &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o MATCH_MP RSWA_MEMBER_FACTS) THEN
  DISCH_THEN(MP_TAC o SPECL [`t:rsub_ad`; `gx:rsub_gl`]) THEN
  ASM_REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` ASSUME_TAC
     THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_CLOSED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl)`;
     `gx:rsub_gl`]
    IDELE_NORM_DET_RING_MATRIX_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:rsub_ad`]
    IDELE_NORM_RING_MATRIX_DET_SCALAR) THEN
  ASM_REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:rsub_ad` o
    GEN_REWRITE_RULE I [has_modulus]) THEN
  ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1; COMPLEX_NORM_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RSUB_SCALE_ARITH THEN
  MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein series of the tensor for the character xc * cnj xc *       *)
(* |.|^-2 (xc of modulus 1) is the image of a real function: |det gx|^x      *)
(* times the integral over dom of the real theta sum times |t|^(2x).         *)
(* ------------------------------------------------------------------------- *)

let RSUB_EIS_REAL = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) dom c d v1 v2 xc xr (gx:rsub_gl).
   number_field k /\ haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\ &0 <
   (c:real) /\ ring_unit (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\ hecke_character k xc
   /\ has_modulus k xc (&1) /\ &1 < xr /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   measure_real_integrable (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool)) (\t. drop(family_sum ((ring_carrier (k:A ring)
   CROSS ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A
   ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul
   (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A
   ring) ((t:rsub_ad))) rpow (&2 * xr)) /\ &0 <= measure_real_integral
   (restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (\t.
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A
   ring) ((t:rsub_ad))) rpow (&2 * (xr:real))) /\ cbd_rs_eis (k:A ring)
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool) (cbd_rs_tensor (k:A ring)
   c d v1 v2) (\u:rsub_ad. (xc:rsub_ad->complex) u * cnj(xc u) *
   Cx(idele_norm (k:A ring) u rpow (-- &2))) (xr:real) ((gx:rsub_gl)) =
   Cx((idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl)))) rpow xr * measure_real_integral (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (\t. drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A ring) ((t:rsub_ad)))
   rpow (&2 * (xr:real))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:rsub_ad->complex`; `xc:rsub_ad->complex`]
    RS_PAIR_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`; `c:real`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `(\u:rsub_ad. (xc:rsub_ad->complex) u * cnj(xc u) * Cx(idele_norm (k:A
   ring) u rpow (-- &2)))`; `xr:real`; `gx:rsub_gl`] RS_EIS_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(dom:rsub_ad->bool) IN measure_sets (mi:rsub_ad measure_space) /\
    (!t. t IN dom ==> ring_unit (adele_ring (k:A ring)) ((t:rsub_ad)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [fundamental_domain]);
      DISCH_THEN(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
      MP_TAC(ASSUME `haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space)`) THEN
      REWRITE_TAC[haar_measure; left_invariant_measure; UNIT_GROUP] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN measure_carrier (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool)) ==> cbd_rs_theta k (cbd_rs_tensor (k:A ring) c d v1
   v2) t (gx:rsub_gl) * ((xc:rsub_ad->complex) ((t:rsub_ad)) * cnj(xc
   ((t:rsub_ad))) * Cx((idele_norm (k:A ring) ((t:rsub_ad))) rpow (-- &2)))
   * Cx((idele_norm (k:A ring) ((t:rsub_ad))) rpow (&2 * xr)) =
   Cx(drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A
   ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A
   ring) ((t:rsub_ad))) rpow (&2 * xr))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `t:rsub_ad` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:real`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:rsub_ad`; `gx:rsub_gl`] RSUB_THETA_REAL) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `xc:rsub_ad->complex`; `t:rsub_ad`]
      RSUB_ET_ONE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CX_MUL; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool))`;
    `\t:rsub_ad. cbd_rs_theta k (cbd_rs_tensor (k:A ring) c d v1 v2) t
   (gx:rsub_gl) * ((xc:rsub_ad->complex) ((t:rsub_ad)) * cnj(xc
   ((t:rsub_ad))) * Cx((idele_norm (k:A ring) ((t:rsub_ad))) rpow (-- &2)))
   * Cx((idele_norm (k:A ring) ((t:rsub_ad))) rpow (&2 * xr))`;
    `\t:rsub_ad. Cx(drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A
   ring) ((t:rsub_ad))) rpow (&2 * xr))`]
   MEASURE_INTEGRAL_AE_EQ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) =
        "measure_integrable")) THEN
      REWRITE_TAC[];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[] THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[RSUB_MEASURE_INTEGRABLE_CX; MEASURE_INTEGRAL_CX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `t:rsub_ad` THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[RPOW_POS_LE; IDELE_NORM_POS_LE] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:real`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:rsub_ad`; `gx:rsub_gl`] RSUB_THETA_REAL) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(K ALL_TAC)] THEN
  ASM_REWRITE_TAC[cbd_rs_eis; CX_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental domain of the principal ideles: measurable, made of       *)
(* ideles, and the carrier of the restricted measure.                        *)
(* ------------------------------------------------------------------------- *)

let RSUB_DOM_FACTS = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) dom. haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ fundamental_domain (principal_ideles (k:A
   ring)) (ring_mul (adele_ring (k:A ring))) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) ==> dom IN measure_sets mi /\ (!t. t IN dom ==>
   ring_unit (adele_ring (k:A ring)) ((t:rsub_ad))) /\ measure_carrier
   (restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) = dom`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(dom:rsub_ad->bool) IN measure_sets (mi:rsub_ad
   measure_space)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [fundamental_domain]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  MP_TAC(ASSUME `haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space)`) THEN
  REWRITE_TAC[haar_measure; left_invariant_measure; UNIT_GROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The section in t of the folded integrand of a member at gx: integrable    *)
(* on dom, with integral (the invariant function at gx) times (the integral  *)
(* of the real theta sum times |t|^(2x)).                                    *)
(* ------------------------------------------------------------------------- *)

let RSUB_MEMBER_SECTION = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) dom s0 xc U s chis tb
   (y:rsub_gl->complex) c d v1 v2 xr (gx:rsub_gl). number_field k /\
   haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology (k:A
   ring)) (mi:rsub_ad measure_space) /\ fundamental_domain
   (principal_ideles (k:A ring)) (ring_mul (adele_ring (k:A ring)))
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\ &0 < (c:real) /\
   ring_unit (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\ hecke_character k xc
   /\ has_modulus k xc (&1) /\ y IN cbd_class_space k s0 xc U s chis tb /\
   &1 < xr /\ gx IN group_carrier (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) ==> measure_real_integrable (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (\t.
   (norm((y:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl))))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2))))))))))))) /\ measure_real_integral
   (restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (\t.
   (norm((y:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl))))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2))))))))))))) = (norm((y:rsub_gl->complex)
   ((gx:rsub_gl))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow ((xr:real) - &1)) *
   measure_real_integral (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool)) (\t. drop(family_sum ((ring_carrier (k:A ring)
   CROSS ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A
   ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul
   (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A
   ring) ((t:rsub_ad))) rpow (&2 * (xr:real)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`; `c:real`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `xc:rsub_ad->complex`; `xr:real`; `gx:rsub_gl`] RSUB_EIS_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`]
    RSUB_DOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool))`;
    `\t:rsub_ad. drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A
   ring) ((t:rsub_ad))) rpow (&2 * xr)`;
    `(norm((y:rsub_gl->complex) ((gx:rsub_gl))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow
   ((xr:real) - &1))`]
   MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[] (ISPECL
   [`(restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool))`;
    `\t:rsub_ad. (norm((y:rsub_gl->complex) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl))))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2))))))))))))`;
    `\t:rsub_ad. (norm((y:rsub_gl->complex) ((gx:rsub_gl))) pow 2 *
   (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl)))) rpow ((xr:real) - &1)) * (drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A ring) ((t:rsub_ad)))
   rpow (&2 * xr))`]
   MEASURE_REAL_INTEGRAL_EQ_ON)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:rsub_ad` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s0:rsub_gl->bool`; `xc:rsub_ad->complex`;
      `U:rsub_gl->bool`; `s:(A->bool)->bool`;
      `chis:((A->real)->complex^2^2->complex)->bool`;
      `tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
          ((A->real)->complex^2^2->complex)#
          ((((A->complex)->complex)^2^2->complex)->complex)`;
      `y:rsub_gl->complex`; `xr:real`; `t:rsub_ad`; `gx:rsub_gl`]
     RSUB_MEMBER_SCALE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[REAL_MUL_AC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bound of the integrand on a Siegel union in the slab: from the decay  *)
(* of the member (exponents 0 and r/2), the bound of the Eisenstein series   *)
(* with exponent r and the bounds of the norm of the determinant.            *)
(* ------------------------------------------------------------------------- *)

let RSUB_BOUND_ARITH = prove
 (`!an D N h r C0 C1 vp bd al be x.
        &0 <= an /\ an <= C0 /\ an * h rpow (r / &2) <= C1 /\ &0 < h /\
        &0 < al /\ al <= D /\ D <= be /\ &1 < x /\ &0 <= N /\
        N <= abs vp * D rpow (x - &1) / (&2 * x - &2) + bd * h rpow r
        ==> an pow 2 * (inv D * N) <=
            inv al *
            (C0 pow 2 * (abs vp * be rpow (x - &1) / (&2 * x - &2)) +
             abs bd * C1 pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `h rpow r = (h rpow (r / &2)) pow 2 /\ &0 <= h rpow (r / &2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM RPOW_POW] THEN
      ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `N <= abs vp * D rpow (x - &1) / (&2 * x - &2) + bd * h rpow r` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&0 <= abs vp * D rpow (x - &1) / (&2 * x - &2) /\
    abs vp * D rpow (x - &1) / (&2 * x - &2) <=
    abs vp * be rpow (x - &1) / (&2 * x - &2)`
  MP_TAC THENL
   [SUBGOAL_THEN `&0 < &2 * x - &2 /\ &0 <= x - &1 /\ &0 <= D`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC RPOW_LE2 THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `Hh = h rpow (r / &2)` THEN
  ABBREV_TAC `P = abs vp * D rpow (x - &1) / (&2 * x - &2)` THEN
  ABBREV_TAC `P' = abs vp * be rpow (x - &1) / (&2 * x - &2)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `bd * Hh pow 2 <= abs bd * Hh pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_ABS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `an pow 2 * (inv al * (P' + abs bd * Hh pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `an pow 2 * (inv al * (P' + abs bd * Hh pow 2)) =
    inv al * (an pow 2 * P' + abs bd * (an * Hh) pow 2)`
  SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The function gx |-> |y gx|^2 |det gx|^-1 |EIS gx| (y a member, EIS the    *)
(* Eisenstein series of the tensor for xc * cnj xc * |.|^-2) is continuous,  *)
(* nonnegative and left invariant under GL2(k).                              *)
(* ------------------------------------------------------------------------- *)

let RSUB_SLAB_FT = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) dom s0 xc U s chis tb
   (y:rsub_gl->complex) c d v1 v2 xr. number_field k /\ haar_measure
   (unit_group(adele_ring (k:A ring))) (idele_topology (k:A ring))
   (mi:rsub_ad measure_space) /\ fundamental_domain (principal_ideles (k:A
   ring)) (ring_mul (adele_ring (k:A ring))) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) /\ &0 < (c:real) /\ ring_unit
   (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\ hecke_character k xc
   /\ has_modulus k xc (&1) /\ y IN cbd_class_space k s0 xc U s chis tb /\
   &1 < xr ==> borel_measurable_map ((general_linear_topology (adele_ring
   (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology),euclidean)
   (lift o (\gx. norm(y gx) pow 2 * (inv((idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl))))) *
   norm(cbd_rs_eis (k:A ring) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) (cbd_rs_tensor (k:A ring) c d v1 v2) (\u:rsub_ad.
   (xc:rsub_ad->complex) u * cnj(xc u) * Cx(idele_norm (k:A ring) u rpow
   (-- &2))) (xr:real) ((gx:rsub_gl)))))) /\ (!gx. &0 <= norm(y gx) pow 2 *
   (inv((idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl))))) * norm(cbd_rs_eis (k:A ring) (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool) (cbd_rs_tensor (k:A ring) c d v1 v2)
   (\u:rsub_ad. (xc:rsub_ad->complex) u * cnj(xc u) * Cx(idele_norm (k:A
   ring) u rpow (-- &2))) (xr:real) ((gx:rsub_gl))))) /\ (!(q:A^2^2) gx. q
   IN group_carrier(general_linear_group k) /\ gx IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group) ==>
   norm(y((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_map
   (adele_map (k:A ring)) ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl))))) pow 2 *
   (inv((idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_map (adele_map
   (k:A ring)) ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl))))))) * norm(cbd_rs_eis
   (k:A ring) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) (cbd_rs_tensor
   (k:A ring) c d v1 v2) (\u:rsub_ad. (xc:rsub_ad->complex) u * cnj(xc u) *
   Cx(idele_norm (k:A ring) u rpow (-- &2))) (xr:real) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_map (adele_map (k:A ring))
   ((q:A^2^2)):rsub_gl)) ((gx:rsub_gl)))))) = norm(y gx) pow 2 *
   (inv((idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl))))) * norm(cbd_rs_eis (k:A ring) (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool) (cbd_rs_tensor (k:A ring) c d v1 v2)
   (\u:rsub_ad. (xc:rsub_ad->complex) u * cnj(xc u) * Cx(idele_norm (k:A
   ring) u rpow (-- &2))) (xr:real) ((gx:rsub_gl)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:rsub_ad->complex`; `xc:rsub_ad->complex`]
    RS_PAIR_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_MEMBER_FACTS) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET] THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                  IN_GENERAL_LINEAR_GROUP] THEN
      X_GEN_TAC `gx:rsub_gl` THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `(ring_matrix_det (adele_ring (k:A ring))
   (gx:rsub_gl))`] IDELE_NORM_POS) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC RS_EIS_CONTINUOUS THEN ASM_REWRITE_TAC[]];
    GEN_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_LE_INV_EQ; IDELE_NORM_POS_LE;
                NORM_POS_LE];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A^2^2`; `gx:rsub_gl`]
      RSUA_GLOBAL_MUL_DET_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`; `c:real`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `(\u:rsub_ad. (xc:rsub_ad->complex) u * cnj(xc u) * Cx(idele_norm
   (k:A ring) u rpow (-- &2)))`; `xr:real`; `q:A^2^2`; `gx:rsub_gl`]
     RS_EIS_LEFT_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integral over dom of the folded integrand of a member, as a function  *)
(* of gx, is integrable over the slab fundamental domain (ms1 X5).           *)
(* ------------------------------------------------------------------------- *)

let RSUB_MEMBER_SLAB_INTEGRABLE = prove
 (`!(k:A ring) alpha beta s0 (mi:rsub_ad measure_space) dom xc U s ev chi
   ac (y:rsub_gl->complex) c d v1 v2 xr. number_field k /\
   is_slab_fundamental_domain (k:A ring) (alpha:real) (beta:real)
   (s0:rsub_gl->bool) /\ haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\ &0 <
   (c:real) /\ ring_unit (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\ hecke_character k xc
   /\ has_modulus k xc (&1) /\ cbd_level k s U /\ chi IN (cbd_ktypes (k:A
   ring)) /\ y IN cbd_class_space (k:A ring) (s0:rsub_gl->bool) (xc) (U)
   (s) (cbd_ktypes (k:A ring)) ((ev,chi,ac)) /\ &1 < xr /\ xr <= &2 ==>
   measure_real_integrable (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (\gx.
   (norm((y:rsub_gl->complex) ((gx:rsub_gl))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow
   ((xr:real) - &1)) * measure_real_integral (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (\t. drop(family_sum ((ring_carrier
   (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0 (k:A
   ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1
   v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A ring) ((t:rsub_ad)))
   rpow (&2 * (xr:real))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
                 `&1`] SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s0m") (CONJUNCTS_THEN2
   (LABEL_TAC "s0c") (CONJUNCTS_THEN2 (LABEL_TAC "s0g") (K ALL_TAC)))) THEN
  SUBGOAL_THEN `&0 < alpha /\ alpha < beta` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `s0:rsub_gl->bool`; `xc:rsub_ad->complex`; `U:rsub_gl->bool`;
    `s:(A->bool)->bool`; `(cbd_ktypes (k:A ring))`;
    `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
     (chi:(A->real)->complex^2^2->complex),
     (ac:(((A->complex)->complex)^2^2->complex)->complex)`;
    `y:rsub_gl->complex`; `c:real`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `xr:real`]
   RSUB_SLAB_FT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fb")
   (CONJUNCTS_THEN2 (LABEL_TAC "fp") (LABEL_TAC "fi"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`]
    RS_SLAB_INTEGRAL_SIEGEL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`ts:rsub_gl->bool`; `c0:real`; `u0:real`; `d1:real`; `d2:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "sb")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:rsub_ad->complex`; `xc:rsub_ad->complex`]
    RS_PAIR_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`; `c:real`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `(\u:rsub_ad. (xc:rsub_ad->complex) u * cnj(xc u) * Cx(idele_norm (k:A
   ring) u rpow (-- &2)))`; `ts:rsub_gl->bool`; `c0:real`; `u0:real`;
     `d1:real`; `d2:real`]
   RS_EIS_BOUND_POLAR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:rsub_ad` THEN DISCH_TAC THEN
    MATCH_MP_TAC RSUB_ET_ONE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`vp:real`; `bd:real`; `r:real`] THEN
  DISCH_THEN(LABEL_TAC "eb") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `xc:rsub_ad->complex`; `&1`; `U:rsub_gl->bool`; `s:(A->bool)->bool`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `ac:(((A->complex)->complex)^2^2->complex)->complex`;
    `y:rsub_gl->complex`; `ts:rsub_gl->bool`; `c0:real`; `u0:real`;
    `d1:real`; `d2:real`; `&0`] GPS_DECAY) THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (LABEL_TAC "g0")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `xc:rsub_ad->complex`; `&1`; `U:rsub_gl->bool`; `s:(A->bool)->bool`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `ac:(((A->complex)->complex)^2^2->complex)->complex`;
    `y:rsub_gl->complex`; `ts:rsub_gl->bool`; `c0:real`; `u0:real`;
    `d1:real`; `d2:real`; `r / &2`] GPS_DECAY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (LABEL_TAC "g1")) THEN
  ABBREV_TAC
   `sgs = siegel_union (k:A ring) ts c0 u0 d1 d2 INTER
        det_norm_slab k alpha beta` THEN
  MP_TAC(ISPEC `k:A ring` RSUA_GL2_HAAR_SELECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(GEN_REWRITE_RULE I [haar_measure] th)) THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
  REWRITE_TAC[radon_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gc")
   (CONJUNCTS_THEN2 (LABEL_TAC "gb") (K ALL_TAC))) THEN
  USE_THEN "fin" (ASSUME_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
  SUBGOAL_THEN
   `measure_real_integrable (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (\gx.
   norm((y:rsub_gl->complex) gx) pow 2 * (inv((idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl))))) *
   norm(cbd_rs_eis (k:A ring) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) (cbd_rs_tensor (k:A ring) c d v1 v2) (\u:rsub_ad.
   (xc:rsub_ad->complex) u * cnj(xc u) * Cx(idele_norm (k:A ring) u rpow
   (-- &2))) (xr:real) ((gx:rsub_gl)))))`
  ASSUME_TAC THENL
   [USE_THEN "sb" (MP_TAC o SPEC
     `\gx:rsub_gl. norm((y:rsub_gl->complex) gx) pow 2 * (inv((idele_norm
   (k:A ring) (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl))))) *
   norm(cbd_rs_eis (k:A ring) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) (cbd_rs_tensor (k:A ring) c d v1 v2) (\u:rsub_ad.
   (xc:rsub_ad->complex) u * cnj(xc u) * Cx(idele_norm (k:A ring) u rpow
   (-- &2))) (xr:real) ((gx:rsub_gl))))`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_BOUNDED THEN
    EXISTS_TAC
     `inv alpha *
      (C0 pow 2 * (abs vp * beta rpow (xr - &1) / (&2 * xr - &2)) +
       abs bd * C1 pow 2)` THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL];
      MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_BOREL_MAP THEN
      EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)` THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN USE_THEN "gb" MATCH_MP_TAC THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `gx:rsub_gl` THEN EXPAND_TAC "sgs" THEN
      REWRITE_TAC[IN_INTER; det_norm_slab; IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= b ==> abs x <= b`) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RSUB_BOUND_ARITH THEN
      MAP_EVERY EXISTS_TAC [`adelic_height (k:A ring) gx`; `r:real`] THEN
      ASM_SIMP_TAC[NORM_POS_LE; ADELIC_HEIGHT_POS] THEN
      USE_THEN "eb" (MP_TAC o SPECL [`gx:rsub_gl`; `xr:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(NORM_ARITH
       `norm(w:complex) = a
        ==> norm(z - w) <= b ==> norm z <= a + b`) THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_DIV;
                  REAL_ABS_RPOW] THEN
      SUBGOAL_THEN
       `abs((idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   (gx:rsub_gl)))) = (idele_norm (k:A ring) (ring_matrix_det (adele_ring
   (k:A ring)) ((gx:rsub_gl)))) /\ abs(&2 * xr - &2) = &2 * xr - &2`
      (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_ABS_REFL; IDELE_NORM_POS_LE] THEN
      UNDISCH_TAC `&1 < xr` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[] (ISPECL
   [`(restrict_measure (@m. haar_measure (general_linear_group(adele_ring
   (k:A ring)):rsub_gl group) (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology) m)
   (s0:rsub_gl->bool))`;
    `\gx:rsub_gl. norm((y:rsub_gl->complex) gx) pow 2 * (inv((idele_norm
   (k:A ring) (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl))))) *
   norm(cbd_rs_eis (k:A ring) (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool) (cbd_rs_tensor (k:A ring) c d v1 v2) (\u:rsub_ad.
   (xc:rsub_ad->complex) u * cnj(xc u) * Cx(idele_norm (k:A ring) u rpow
   (-- &2))) (xr:real) ((gx:rsub_gl))))`;
    `\gx:rsub_gl. (norm((y:rsub_gl->complex) ((gx:rsub_gl))) pow 2 *
   (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl)))) rpow ((xr:real) - &1)) * measure_real_integral
   (restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (\t.
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A
   ring) ((t:rsub_ad))) rpow (&2 * (xr:real)))`]
   MEASURE_REAL_INTEGRAL_EQ_ON)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:rsub_gl` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(gx:rsub_gl) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` ASSUME_TAC
     THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`; `c:real`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `xc:rsub_ad->complex`; `xr:real`; `gx:rsub_gl`] RSUB_EIS_REAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `(ring_matrix_det (adele_ring (k:A ring))
   (gx:rsub_gl))`] IDELE_NORM_POS) THEN
    UNDISCH_TAC `(gx:rsub_gl) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_RPOW] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`;
                 REAL_ARITH `&0 <= x ==> abs x = x`; RPOW_SUB;
                 RPOW_POW; REAL_POW_1] THEN
    UNDISCH_TAC `&0 < (idele_norm (k:A ring) (ring_matrix_det (adele_ring
   (k:A ring)) (gx:rsub_gl)))` THEN CONV_TAC REAL_FIELD;
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* ------------------------------------------------------------------------- *)
(* The space mu0 = (slab domain) x dom of the folded side: its carrier, and  *)
(* Borel functions on GL2(adeles) x ideles are measurable for it.            *)
(* ------------------------------------------------------------------------- *)

let RSUB_MU0_FACTS = prove
 (`!(k:A ring) alpha beta s0 (mi:rsub_ad measure_space) dom. number_field k
   /\ is_slab_fundamental_domain (k:A ring) (alpha:real) (beta:real)
   (s0:rsub_gl->bool) /\ haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) ==>
   measure_carrier (prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) = s0 CROSS dom /\ s0
   SUBSET group_carrier (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) /\ (!t. t IN dom ==> ring_unit (adele_ring (k:A
   ring)) ((t:rsub_ad))) /\ sigma_finite_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) /\ sigma_finite_measure
   (restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) /\
   (!f:rsub_gl#rsub_ad->real^1. borel_measurable_map (prod_topology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (idele_topology (k:A ring)),euclidean) f ==>
   measure_measurable (prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
                 `&1`] SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`]
    RSUB_DOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A ring)):rsub_gl
   group)`; `(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)`; `(@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m)`] HAAR_MEASURE_BOREL_FACTS) THEN
  ASM_SIMP_TAC[RSUA_GL2_HAAR_SELECT;
               SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`unit_group (adele_ring (k:A ring))`; `(idele_topology
   (k:A ring))`; `mi:rsub_ad measure_space`]
    HAAR_MEASURE_BOREL_FACTS) THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PROD_MEASURE_CARRIER; SIGMA_FINITE_MEASURE_RESTRICT] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PROD_RESTRICT_MEASURABLE_BOREL THEN
  MAP_EVERY EXISTS_TAC [`(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)`; `(idele_topology (k:A
   ring))`] THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY;
               SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* The maps (gx,t) |-> z(t) gx and (gx,t) |-> t (a1,a2) gx are continuous.   *)
(* ------------------------------------------------------------------------- *)

let RSUB_FOLD_CONTINUOUS = prove
 (`!(k:A ring). number_field k ==> continuous_map (prod_topology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (idele_topology (k:A
   ring)),(general_linear_topology (adele_ring (k:A ring)) (adele_topology
   (k:A ring)):rsub_gl topology)) (\z:rsub_gl#rsub_ad. (ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))) /\
   (!a1 a2. a1 IN ring_carrier k /\ a2 IN ring_carrier k ==> continuous_map
   (prod_topology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (idele_topology (k:A
   ring)),prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))) (\z:rsub_gl#rsub_ad. ((ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) ((a1:A)))) ((FST z)$1$1))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) ((a2:A)))) ((FST
   z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) ((a1:A)))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) ((a2:A)))) ((FST z)$2$2)))))))))`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):rsub_gl group)`;
       `(general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)`;
     `prod_topology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (idele_topology (k:A ring))`;
      `\z:rsub_gl#rsub_ad. (ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)`;
     `\z:rsub_gl#rsub_ad.
   FST z`]
     CONTINUOUS_MAP_GROUP_MUL) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; SV_GL_MUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN
    MP_TAC(ISPECL
     [`prod_topology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (idele_topology (k:A
   ring))`; `(idele_topology (k:A ring))`; `(general_linear_topology
   (adele_ring (k:A ring)) (adele_topology (k:A ring)):rsub_gl topology)`;
      `SND:rsub_gl#rsub_ad->rsub_ad`; `\t:rsub_ad. (ring_mat2 ((t:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   ((t:rsub_ad)):rsub_gl)`]
     CONTINUOUS_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_SND; RSUA_SCALAR_CONTINUOUS; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> continuous_map
   (prod_topology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (idele_topology (k:A
   ring)),(adele_topology (k:A ring))) (\z:rsub_gl#rsub_ad. (FST z)$i$j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`prod_topology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (idele_topology (k:A
   ring))`; `(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)`; `(adele_topology (k:A
   ring))`;
      `FST:rsub_gl#rsub_ad->rsub_gl`; `\gy:rsub_gl. gy$i$j`]
     CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `(adele_topology (k:A ring))`;
      `i:num`; `j:num`]
     (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology) (idele_topology
   (k:A ring)),(adele_topology (k:A ring))) (SND:rsub_gl#rsub_ad->rsub_ad)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`prod_topology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (idele_topology (k:A
   ring))`; `(idele_topology (k:A ring))`; `(adele_topology (k:A ring))`;
      `SND:rsub_gl#rsub_ad->rsub_ad`; `\x:rsub_ad. x`]
     CONTINUOUS_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_SND; CONTINUOUS_MAP_IDELE_INCLUSION; o_DEF;
                 ETA_AX];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; CONTINUOUS_MAP_CONST;
               TOPSPACE_ADELE_TOPOLOGY; APSB_ADELE_MAP_CARRIER; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The folded integrand is measurable for mu0: an increasing limit of        *)
(* finite sums of Borel functions.                                           *)
(* ------------------------------------------------------------------------- *)

let RSUB_FOLDED_MEASURABLE = prove
 (`!(k:A ring) alpha beta s0 (mi:rsub_ad measure_space) dom
   (ft:rsub_gl->real) (qr:rsub_ad#rsub_ad->real). number_field k /\
   is_slab_fundamental_domain (k:A ring) (alpha:real) (beta:real)
   (s0:rsub_gl->bool) /\ haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\
   borel_measurable_map ((general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology),euclidean) (lift o ft) /\
   (!gx. &0 <= ft gx) /\ borel_measurable_map (prod_topology
   (adele_topology (k:A ring)) (adele_topology (k:A ring)),euclidean) (lift
   o (qr:rsub_ad#rsub_ad->real)) /\ (!p. &0 <= (qr:rsub_ad#rsub_ad->real)
   p) /\ (!t gx. ring_unit (adele_ring (k:A ring)) ((t:rsub_ad)) /\ gx IN
   group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) ==> family_summable ((ring_carrier (k:A ring) CROSS ring_carrier
   (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift((qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2))))))))))) ==> measure_measurable (prod_measure
   (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
   (k:A ring)):rsub_gl group) (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology) m)
   (s0:rsub_gl->bool)) (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool))) (lift o (\z:rsub_gl#rsub_ad. ft((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift((qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A ring)) (SND
   z) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2)))))))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
                 `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`]
    RSUB_MU0_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
   (LABEL_TAC "s0g") (CONJUNCTS_THEN2 (LABEL_TAC "did")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (LABEL_TAC "bor")))))) THEN
  MP_TAC(ISPEC `k:A ring` RSUB_FOLD_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cm") (LABEL_TAC "cr")) THEN
  MP_TAC(ISPEC `k:A ring` RSUA_ROW_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rw:num->A#A` (X_CHOOSE_THEN `rr:num->rsub_gl`
   (fun th -> LABEL_TAC "inj" (CONJUNCT1 th) THEN
              LABEL_TAC "img" (CONJUNCT1(CONJUNCT2 th))))) THEN
  SUBGOAL_THEN
   `!n. FST((rw:num->A#A) n) IN ring_carrier k /\
        SND(rw n) IN ring_carrier k`
  (LABEL_TAC "rwc") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(rw:num->A#A) n IN ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))`
     MP_TAC THENL
     [USE_THEN "img" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
      REWRITE_TAC[IN_DELETE; IN_CROSS_FST_SND] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_REAL_INCREASING_LIMIT THEN
  EXISTS_TAC
   `\(N:num) (z:rsub_gl#rsub_ad). sum (0..N) (\n.
   (ft:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (SND z):rsub_gl)) (FST z))) * (qr:rsub_ad#rsub_ad->real)(((ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring)
   (FST((rw:num->A#A) n)))) ((FST z)$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND(rw n)))) ((FST z)$2$1)))))),(ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring)
   (FST((rw:num->A#A) n)))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND(rw n)))) ((FST z)$2$2)))))))))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `N:num` THEN
    SUBGOAL_THEN
     `lift o (\z:rsub_gl#rsub_ad. sum (0..N) (\n.
   (ft:rsub_gl->real)((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (SND z):rsub_gl)) (FST z))) * (qr:rsub_ad#rsub_ad->real)(((ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring)
   (FST((rw:num->A#A) n)))) ((FST z)$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND(rw n)))) ((FST z)$2$1)))))),(ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring)
   (FST((rw:num->A#A) n)))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND(rw n)))) ((FST z)$2$2)))))))))) =
   (\z. vsum (0..N) (\n. lift((ft:rsub_gl->real)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))) *
   (qr:rsub_ad#rsub_ad->real)(((ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST((rw:num->A#A) n)))) ((FST z)$1$1)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND(rw n))))
   ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST((rw:num->A#A) n)))) ((FST z)$1$2))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND(rw n)))) ((FST
   z)$2$2)))))))))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_SUM; o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "bor" MATCH_MP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`prod_topology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (idele_topology (k:A
   ring))`;
      `\z:rsub_gl#rsub_ad. (ft:rsub_gl->real)((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z)))`;
      `\z:rsub_gl#rsub_ad. (qr:rsub_ad#rsub_ad->real)(((ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring)
   (FST((rw:num->A#A) n)))) ((FST z)$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND(rw n)))) ((FST z)$2$1)))))),(ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring)
   (FST((rw:num->A#A) n)))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND(rw n)))) ((FST z)$2$2))))))))`]
     BOREL_MEASURABLE_MAP_LIFT_O_MUL)) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`prod_topology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (idele_topology (k:A
   ring))`; `(general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology)`;
     `euclidean:(real^1)topology`;
        `\z:rsub_gl#rsub_ad. (ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))`;
        `lift o (ft:rsub_gl->real)`] BOREL_MEASURABLE_MAP_COMPOSE) THEN
      ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP] THEN
      REWRITE_TAC[o_DEF];
      MP_TAC(ISPECL
       [`prod_topology (general_linear_topology (adele_ring (k:A ring))
   (adele_topology (k:A ring)):rsub_gl topology) (idele_topology (k:A
   ring))`; `prod_topology (adele_topology (k:A ring)) (adele_topology (k:A
   ring))`;
        `euclidean:(real^1)topology`;
        `\z:rsub_gl#rsub_ad. ((ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST((rw:num->A#A) n)))) ((FST z)$1$1)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND(rw n))))
   ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST((rw:num->A#A) n)))) ((FST z)$1$2))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND(rw n)))) ((FST
   z)$2$2)))))))`;
        `lift o (qr:rsub_ad#rsub_ad->real)`]
       BOREL_MEASURABLE_MAP_COMPOSE) THEN
      ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP] THEN
      REWRITE_TAC[o_DEF]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
    REWRITE_TAC[REAL_LE_ADDR] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:rsub_gl#rsub_ad` THEN
    USE_THEN "car" (fun th -> REWRITE_TAC[th; IN_CROSS_FST_SND]) THEN
    STRIP_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
    MATCH_MP_TAC REALLIM_LMUL THEN
    MP_TAC(ISPECL
     [`rw:num->A#A`; `((ring_carrier (k:A ring) CROSS ring_carrier (k:A
   ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))`;
      `\ab:A#A. (qr:rsub_ad#rsub_ad->real) (((ring_mul (adele_ring (k:A
   ring)) (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$2))))))))`;
      `drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A
   ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift((qr:rsub_ad#rsub_ad->real) (((ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring))
   (SND(z:rsub_gl#rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$2)))))))))))`]
     FAMILY_SUMS_ENUMERATION_REALLIM) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "inj" ACCEPT_TAC;
      USE_THEN "img" ACCEPT_TAC;
      REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "did" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM SET_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The unfolded integrand of a member for the tensor is integrable: the      *)
(* folded integrand is integrable by Tonelli, and the converse of the        *)
(* mirabolic unfolding applies.                                              *)
(* ------------------------------------------------------------------------- *)

let RSUB_MEMBER_UNFOLDED = prove
 (`!(k:A ring) alpha beta s0 (mi:rsub_ad measure_space) dom (mK:rsub_gl
   measure_space) xc U s ev chi ac (y:rsub_gl->complex) c d v1 v2 xr.
   number_field k /\ is_slab_fundamental_domain (k:A ring) (alpha:real)
   (beta:real) (s0:rsub_gl->bool) /\ haar_measure (unit_group(adele_ring
   (k:A ring))) (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\
   haar_measure (subgroup_generated (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ &0 < (c:real) /\ ring_unit
   (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\ hecke_character k xc
   /\ has_modulus k xc (&1) /\ cbd_level k s U /\ chi IN (cbd_ktypes (k:A
   ring)) /\ y IN cbd_class_space (k:A ring) (s0:rsub_gl->bool) (xc) (U)
   (s) (cbd_ktypes (k:A ring)) ((ev,chi,ac)) /\ &1 < xr /\ xr <= &2 ==>
   measure_real_integrable (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1)) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2)))))))))))))
   /\ measure_real_integrable (prod_measure (cbd_box_measure (k:A ring))
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl
   measure_space)))) (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl.
   (norm((y:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2)))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWA_MEMBER_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `y:rsub_gl->complex`; `xr:real`]
    RSUB_FT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fb")
   (CONJUNCTS_THEN2 (LABEL_TAC "fp") (LABEL_TAC "fi"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`;
                 `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                 `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                 `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    RSUB_TENSOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "tb" (CONJUNCT1 th) THEN
    LABEL_TAC "tp" (CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
                 `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`]
    RSUB_MU0_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
   (LABEL_TAC "s0g") (CONJUNCTS_THEN2 (LABEL_TAC "did")
   (CONJUNCTS_THEN2 (LABEL_TAC "sf1") (CONJUNCTS_THEN2 (LABEL_TAC "sf2")
   (K ALL_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
                 `&1`] SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "s0c" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!t (gx:rsub_gl). ring_unit (adele_ring (k:A ring)) ((t:rsub_ad)) /\ gx
   IN group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) ==> family_summable ((ring_carrier (k:A ring) CROSS ring_carrier
   (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2))))))))))) /\ &0 <=
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2))))))))))))`
  (LABEL_TAC "sm") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:real`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:rsub_ad`; `gx:rsub_gl`] RSUB_THETA_REAL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gx:rsub_gl. gx IN s0 ==> measure_real_integrable (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (\t.
   (norm((y:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl))))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2))))))))))))) /\ measure_real_integral
   (restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (\t.
   (norm((y:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl))))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2))))))))))))) = (norm((y:rsub_gl->complex)
   ((gx:rsub_gl))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow ((xr:real) - &1)) *
   measure_real_integral (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool)) (\t. drop(family_sum ((ring_carrier (k:A ring)
   CROSS ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A
   ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul
   (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A
   ring) ((t:rsub_ad))) rpow (&2 * (xr:real)))`
  (LABEL_TAC "sec") THENL
   [X_GEN_TAC `gx:rsub_gl` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
      `s0:rsub_gl->bool`; `xc:rsub_ad->complex`; `U:rsub_gl->bool`;
      `s:(A->bool)->bool`; `(cbd_ktypes (k:A ring))`;
      `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
       (chi:(A->real)->complex^2^2->complex),
       (ac:(((A->complex)->complex)^2^2->complex)->complex)`;
      `y:rsub_gl->complex`; `c:real`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
          `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
            `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `xr:real`; `gx:rsub_gl`] RSUB_MEMBER_SECTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "s0g" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1)) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2)))))))))))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
        `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
        `\gx:rsub_gl. (norm((y:rsub_gl->complex) ((gx:rsub_gl))) pow 2 *
   (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl)))) rpow ((xr:real) - &1))`; `(\p. Re(cbd_rs_tensor (k:A
   ring) c d v1 v2 p))`]
       RSUB_FOLDED_MEASURABLE)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT STRIP_TAC THEN USE_THEN "sm" (MP_TAC o SPECL
       [`t:rsub_ad`; `gx:rsub_gl`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `z:rsub_gl#rsub_ad` THEN
      REWRITE_TAC[IN_CROSS_FST_SND] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sm" (MP_TAC o SPECL
       [`SND(z:rsub_gl#rsub_ad)`; `FST(z:rsub_gl#rsub_ad)`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "did" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM SET_TAC[]];
        SIMP_TAC[]];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      MP_TAC(REWRITE_RULE[] (ISPECL
       [`(restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool))`;
        `\gx:rsub_gl. measure_real_integral (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (\t. (norm((y:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 ((t:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   ((t:rsub_ad)):rsub_gl)) ((gx:rsub_gl))))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2)))))))))))))`;
        `\gx:rsub_gl. (norm((y:rsub_gl->complex) ((gx:rsub_gl))) pow 2 *
   (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl)))) rpow ((xr:real) - &1)) * measure_real_integral
   (restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool)) (\t.
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2)))))))))))) * (idele_norm (k:A
   ring) ((t:rsub_ad))) rpow (&2 * (xr:real)))`]
       MEASURE_REAL_INTEGRAL_EQ_ON)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      MATCH_MP_TAC RSUB_MEMBER_SLAB_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC
       [`alpha:real`; `beta:real`; `xc:rsub_ad->complex`; `U:rsub_gl->bool`;
        `s:(A->bool)->bool`;
        `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
        `chi:(A->real)->complex^2^2->complex`;
        `ac:(((A->complex)->complex)^2^2->complex)->complex`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`]
   (CONV_RULE(DEPTH_CONV rsub_unpair_conv) RS_MIRABOLIC_UNFOLD_CONVERSE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o ISPECL
   [`\gx:rsub_gl. (norm((y:rsub_gl->complex) ((gx:rsub_gl))) pow 2 *
   (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl)))) rpow ((xr:real) - &1))`; `(\p. Re(cbd_rs_tensor (k:A
   ring) c d v1 v2 p))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "sm" (MP_TAC o SPECL [`t:rsub_ad`; `gx:rsub_gl`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The end: the pair by polarization, and RS_UNFOLD.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The folded and the unfolded integrand of y1 + e y2 (norm e = 1) for the   *)
(* tensor are integrable: the folded one is measurable and at most twice the *)
(* sum of those of y1 and y2; then the converse of the unfolding.            *)
(* ------------------------------------------------------------------------- *)

let RSUB_NORM_PAIR_BOUND = prove
 (`!a b e:complex.
        norm e = &1
        ==> norm(a + e * b) pow 2 <= &2 * norm a pow 2 + &2 * norm b pow 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(norm(a:complex) + norm(b:complex)) pow 2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(y:complex) = n ==> norm(x + y) <= norm x + n`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID];
    REWRITE_TAC[REAL_ARITH
     `(s + t) pow 2 <= &2 * s pow 2 + &2 * t pow 2 <=>
      &0 <= (s - t) pow 2`; REAL_LE_POW_2]]);;

let RSUB_PAIR_UNFOLDED = prove
 (`!(k:A ring) alpha beta s0 (mi:rsub_ad measure_space) dom (mK:rsub_gl
   measure_space) xc1 xc2 U1 s1 U2 s2 ev1 chi1 ac1 ev2 chi2 ac2
   (y1:rsub_gl->complex) (y2:rsub_gl->complex) c d v1 v2 xr e. number_field
   k /\ is_slab_fundamental_domain (k:A ring) (alpha:real) (beta:real)
   (s0:rsub_gl->bool) /\ haar_measure (unit_group(adele_ring (k:A ring)))
   (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\
   haar_measure (subgroup_generated (general_linear_group(adele_ring (k:A
   ring)):rsub_gl group) (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ &0 < (c:real) /\ ring_unit
   (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\ hecke_character k
   xc1 /\ has_modulus k xc1 (&1) /\ hecke_character k xc2 /\ has_modulus k
   xc2 (&1) /\ cbd_level k s1 U1 /\ cbd_level k s2 U2 /\ chi1 IN
   (cbd_ktypes (k:A ring)) /\ chi2 IN (cbd_ktypes (k:A ring)) /\
   (y1:rsub_gl->complex) IN cbd_class_space (k:A ring) (s0:rsub_gl->bool)
   (xc1) (U1) (s1) (cbd_ktypes (k:A ring)) ((ev1,chi1,ac1)) /\
   (y2:rsub_gl->complex) IN cbd_class_space (k:A ring) (s0:rsub_gl->bool)
   (xc2) (U2) (s2) (cbd_ktypes (k:A ring)) ((ev2,chi2,ac2)) /\ &1 < xr /\
   xr <= &2 /\ norm e = &1 ==> measure_real_integrable (prod_measure
   (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
   (k:A ring)):rsub_gl group) (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology) m)
   (s0:rsub_gl->bool)) (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad. (norm((y1:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z))) + e * (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow
   2 * (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$2))))))))))))) /\ measure_real_integrable
   (prod_measure (cbd_box_measure (k:A ring)) (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (restrict_measure (mi:rsub_ad
   measure_space) (dom:rsub_ad->bool)) (mK:rsub_gl measure_space))))
   (\p:rsub_ad#rsub_ad#rsub_ad#rsub_gl. (norm((y1:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))) + e * (y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))))) pow 2 * (idele_norm (k:A
   ring) (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul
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
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))) rpow ((xr:real) - &1)) *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$1),ring_mul (adele_ring (k:A
   ring)) (FST(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))) ((SND(SND(SND
   ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl)))))$2$2)))) * inv((idele_norm (k:A
   ring) (FST(SND(SND ((p:rsub_ad#rsub_ad#rsub_ad#rsub_gl))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`; `xc1:rsub_ad->complex`; `U1:rsub_gl->bool`;
    `s1:(A->bool)->bool`;
    `ev1:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:rsub_gl->complex`; `c:real`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
          `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `xr:real`] RSUB_MEMBER_UNFOLDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "f1" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`; `xc2:rsub_ad->complex`; `U2:rsub_gl->bool`;
    `s2:(A->bool)->bool`;
    `ev2:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi2:(A->real)->complex^2^2->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `y2:rsub_gl->complex`; `c:real`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
          `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `xr:real`] RSUB_MEMBER_UNFOLDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "f2" o CONJUNCT1) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `xc1:rsub_ad->complex`; `xc2:rsub_ad->complex`; `U1:rsub_gl->bool`;
    `s1:(A->bool)->bool`; `U2:rsub_gl->bool`; `s2:(A->bool)->bool`;
      `(cbd_ktypes
   (k:A ring))`;
    `((ev1:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
   (chi1:(A->real)->complex^2^2->complex),
   (ac1:(((A->complex)->complex)^2^2->complex)->complex))`;
     `((ev2:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
   (chi2:(A->real)->complex^2^2->complex),
   (ac2:(((A->complex)->complex)^2^2->complex)->complex))`;
     `y1:rsub_gl->complex`; `y2:rsub_gl->complex`;
    `e:complex`] RSUB_PAIR_FORM)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pc")
   (CONJUNCTS_THEN2 (LABEL_TAC "pi") (K ALL_TAC))) THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `(\gx:rsub_gl. (y1:rsub_gl->complex)
   gx + e * (y2:rsub_gl->complex) gx)`; `xr:real`] RSUB_FT_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fb")
   (CONJUNCTS_THEN2 (LABEL_TAC "fp") (LABEL_TAC "fi"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    RSUB_TENSOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "tb" (CONJUNCT1 th) THEN
    LABEL_TAC "tp" (CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
                 `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`]
    RSUB_MU0_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
   (LABEL_TAC "s0g") (CONJUNCTS_THEN2 (LABEL_TAC "did") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!t (gx:rsub_gl). ring_unit (adele_ring (k:A ring)) ((t:rsub_ad)) /\ gx
   IN group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) ==> family_summable ((ring_carrier (k:A ring) CROSS ring_carrier
   (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2))))))))))) /\ &0 <=
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring
   (k:A ring)) ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   (((gx:rsub_gl))$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (SND ab))) (((gx:rsub_gl))$2$2))))))))))))`
  (LABEL_TAC "sm") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:real`; `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
       `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
         `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:rsub_ad`; `gx:rsub_gl`] RSUB_THETA_REAL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) + e * (y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2)))))))))))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_DOMINATED THEN
    EXISTS_TAC
     `\z:rsub_gl#rsub_ad. &2 * (norm((y1:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2)))))))))))) + &2 *
   (norm((y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1)) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
        `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
        `\gx:rsub_gl. (norm((y1:rsub_gl->complex) ((gx:rsub_gl)) + e *
   (y2:rsub_gl->complex) ((gx:rsub_gl))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow
   ((xr:real) - &1))`; `(\p. Re(cbd_rs_tensor (k:A ring) c d v1 v2 p))`]
     RSUB_FOLDED_MEASURABLE)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT STRIP_TAC THEN USE_THEN "sm" (MP_TAC o SPECL
       [`t:rsub_ad`; `gx:rsub_gl`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      MP_TAC(ISPECL
       [`(prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)))`;
        `\z:rsub_gl#rsub_ad. (norm((y1:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow
   2 * (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$2))))))))))))`;
        `&2`] MEASURE_REAL_INTEGRAL_LMUL) THEN
      MP_TAC(ISPECL
       [`(prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)))`;
        `\z:rsub_gl#rsub_ad. (norm((y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow
   2 * (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$2))))))))))))`;
        `&2`] MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL
       [`(prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)))`;
        `\z:rsub_gl#rsub_ad. &2 * (norm((y1:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))`;
        `\z:rsub_gl#rsub_ad. &2 * (norm((y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))`]
       MEASURE_REAL_INTEGRAL_ADD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      X_GEN_TAC `z:rsub_gl#rsub_ad` THEN
      USE_THEN "car" (fun th -> REWRITE_TAC[th; IN_CROSS_FST_SND]) THEN
      STRIP_TAC THEN
      USE_THEN "sm" (MP_TAC o SPECL
       [`SND(z:rsub_gl#rsub_ad)`; `FST(z:rsub_gl#rsub_ad)`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "did" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM SET_TAC[]];
        DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH
       `&2 * (p * r) * th + &2 * (q * r) * th =
        ((&2 * p + &2 * q) * r) * th`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[RSUB_NORM_PAIR_BOUND; RPOW_POS_LE; IDELE_NORM_POS_LE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`]
   (CONV_RULE(DEPTH_CONV rsub_unpair_conv) RS_MIRABOLIC_UNFOLD_CONVERSE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o ISPECL [`\gx:rsub_gl.
   (norm((y1:rsub_gl->complex) ((gx:rsub_gl)) + e * (y2:rsub_gl->complex)
   ((gx:rsub_gl))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow ((xr:real) - &1))`; `(\p.
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 p))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "sm" (MP_TAC o SPECL [`t:rsub_ad`; `gx:rsub_gl`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the pairing at gx is the integral over dom of the        *)
(* complex folded integrand of the pair.                                     *)
(* ------------------------------------------------------------------------- *)

let RSUB_T_ARITH = prove
 (`!a xr:real.
        &0 < a
        ==> (a pow 2) rpow (xr - &1) = a rpow (-- &2) * a rpow (&2 * xr)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN
  ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE; GSYM RPOW_ADD] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let RSUB_PAIRING_SECTION = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) dom s0 xc1 xc2 U1 s1 U2 s2 chis
   tb1 tb2 (y1:rsub_gl->complex) (y2:rsub_gl->complex) c d v1 v2 xr
   (gx:rsub_gl). number_field k /\ haar_measure (unit_group(adele_ring (k:A
   ring))) (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\ &0 <
   (c:real) /\ ring_unit (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (y1:rsub_gl->complex) IN cbd_class_space k s0 xc1 U1 s1 chis tb1 /\
   (y2:rsub_gl->complex) IN cbd_class_space k s0 xc2 U2 s2 chis tb2 /\ gx
   IN group_carrier (general_linear_group(adele_ring (k:A ring)):rsub_gl
   group) ==> ((y1:rsub_gl->complex) gx * cbd_rs_eis k mi dom
   (cbd_rs_tensor (k:A ring) c d v1 v2) (\u:rsub_ad. (xc1:rsub_ad->complex)
   u * cnj((xc2:rsub_ad->complex) u) * Cx(idele_norm (k:A ring) u rpow (--
   &2))) xr gx) * cnj((y2:rsub_gl->complex) gx) * Cx((idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow (-- &1))
   = measure_integral (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool)) (\t. ((y1:rsub_gl->complex)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))) * cnj((y2:rsub_gl->complex)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))))) * Cx((idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))))) rpow ((xr:real) - &1) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2))))))))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`]
    RSUB_DOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(ring_matrix_det (adele_ring (k:A ring))
   (gx:rsub_gl))`] IDELE_NORM_POS) THEN
  UNDISCH_TAC `(gx:rsub_gl) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP] th)) THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[CONJUNCT2 th]) THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[] (ISPECL
   [`(restrict_measure (mi:rsub_ad measure_space) (dom:rsub_ad->bool))`;
    `\t:rsub_ad. ((y1:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl)) ((gx:rsub_gl))))
   * cnj((y2:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))))) * Cx((idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl))
   ((gx:rsub_gl)))))) rpow ((xr:real) - &1) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) ((t:rsub_ad)) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) (((gx:rsub_gl))$1$1))) ((ring_mul (adele_ring (k:A
   ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$1)))))),(ring_mul (adele_ring (k:A ring))
   ((t:rsub_ad)) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) (((gx:rsub_gl))$1$2)))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab)))
   (((gx:rsub_gl))$2$2)))))))))))))`;
    `\t:rsub_ad. ((y1:rsub_gl->complex) gx * cnj((y2:rsub_gl->complex) gx)
   * Cx((idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl)))) rpow (xr - &1))) * (cbd_rs_theta k (cbd_rs_tensor (k:A
   ring) c d v1 v2) t (gx:rsub_gl) * ((xc1:rsub_ad->complex) t *
   cnj((xc2:rsub_ad->complex) t) * Cx((idele_norm (k:A ring) ((t:rsub_ad)))
   rpow (-- &2))) * Cx((idele_norm (k:A ring) ((t:rsub_ad))) rpow (&2 *
   xr)))`]
   RSO_INTEGRAL_EQ_ON)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:rsub_ad` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) ((t:rsub_ad))` ASSUME_TAC
      THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:real`; `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
       `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
         `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:rsub_ad`; `gx:rsub_gl`] RSUB_THETA_REAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
    UNDISCH_TAC
     `(y1:rsub_gl->complex) IN cbd_class_space k s0 xc1 U1 s1 chis tb1` THEN
    DISCH_THEN(MP_TAC o SPECL [`t:rsub_ad`; `gx:rsub_gl`] o last o
      CONJUNCTS o MATCH_MP RSWA_MEMBER_FACTS) THEN
    UNDISCH_TAC
     `(y2:rsub_gl->complex) IN cbd_class_space k s0 xc2 U2 s2 chis tb2` THEN
    DISCH_THEN(MP_TAC o SPECL [`t:rsub_ad`; `gx:rsub_gl`] o last o
      CONJUNCTS o MATCH_MP RSWA_MEMBER_FACTS) THEN
    ASM_REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` ASSUME_TAC
     THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(ring_mat2 ((t:rsub_ad)) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) ((t:rsub_ad)):rsub_gl)`;
     `gx:rsub_gl`]
      IDELE_NORM_DET_RING_MATRIX_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `t:rsub_ad`]
      IDELE_NORM_RING_MATRIX_DET_SCALAR) THEN
    ASM_REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`(idele_norm (k:A ring) ((t:rsub_ad)))`; `xr:real`]
      RSUB_T_ARITH) THEN
    ASM_SIMP_TAC[IDELE_NORM_POS] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RPOW_MUL; CX_MUL; CNJ_MUL] THEN
    CONV_TAC COMPLEX_RING;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  ASM_REWRITE_TAC[cbd_rs_eis] THEN
  SUBGOAL_THEN
   `Cx((idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   (gx:rsub_gl))) rpow (xr - &1)) = Cx((idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow xr) *
   Cx((idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((gx:rsub_gl)))) rpow (-- &1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ; real_sub] THEN
    MATCH_MP_TAC RPOW_ADD THEN ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The real identity for the pair y1 + e y2 (norm e = 1): the integral of    *)
(* its folded integrand is c0 times the integral of its target integrand,    *)
(* with the constant c0 of the mirabolic unfolding.                          *)
(* ------------------------------------------------------------------------- *)

let RSUB_PAIR_IDENTITY = prove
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
   (mK:rsub_gl measure_space) ==> ?c0. &0 < c0 /\ !xc1 xc2 U1 s1 U2 s2 ev1
   chi1 ac1 ev2 chi2 ac2 (y1:rsub_gl->complex) (y2:rsub_gl->complex) c d v1
   v2 xr e. &0 < (c:real) /\ ring_unit (finite_adele_ring(ring_of_integers
   (k:A ring))) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\ hecke_character k
   xc1 /\ has_modulus k xc1 (&1) /\ hecke_character k xc2 /\ has_modulus k
   xc2 (&1) /\ cbd_level k s1 U1 /\ cbd_level k s2 U2 /\ chi1 IN
   (cbd_ktypes (k:A ring)) /\ chi2 IN (cbd_ktypes (k:A ring)) /\
   (y1:rsub_gl->complex) IN cbd_class_space (k:A ring) (s0:rsub_gl->bool)
   (xc1) (U1) (s1) (cbd_ktypes (k:A ring)) ((ev1,chi1,ac1)) /\
   (y2:rsub_gl->complex) IN cbd_class_space (k:A ring) (s0:rsub_gl->bool)
   (xc2) (U2) (s2) (cbd_ktypes (k:A ring)) ((ev2,chi2,ac2)) /\ &1 < xr /\
   xr <= &2 /\ norm e = &1 ==> measure_real_integrable (prod_measure
   (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
   (k:A ring)):rsub_gl group) (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology) m)
   (s0:rsub_gl->bool)) (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad. (norm((y1:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z))) + e * (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow
   2 * (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$2))))))))))))) /\ measure_real_integrable
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mK:rsub_gl measure_space))) (\q:rsub_ad#rsub_ad#rsub_gl.
   norm(cbd_whittaker (k:A ring) (y1:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) + e *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))) /\ measure_real_integral (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) + e * (y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))) = c0 *
   measure_real_integral (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl measure_space)))
   (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) + e *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`]
   (CONV_RULE(DEPTH_CONV rsub_unpair_conv) RS_MIRABOLIC_UNFOLD)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bb"))) THEN
  EXISTS_TAC `c0:real` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`; `xc1:rsub_ad->complex`;
    `xc2:rsub_ad->complex`; `U1:rsub_gl->bool`; `s1:(A->bool)->bool`;
    `U2:rsub_gl->bool`; `s2:(A->bool)->bool`;
    `ev1:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `ev2:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi2:(A->real)->complex^2^2->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:rsub_gl->complex`; `y2:rsub_gl->complex`; `c:real`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `xr:real`;
        `e:complex`] RSUB_PAIR_UNFOLDED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `xc1:rsub_ad->complex`; `xc2:rsub_ad->complex`; `U1:rsub_gl->bool`;
    `s1:(A->bool)->bool`; `U2:rsub_gl->bool`; `s2:(A->bool)->bool`;
    `(cbd_ktypes (k:A ring))`;
      `((ev1:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
   (chi1:(A->real)->complex^2^2->complex),
   (ac1:(((A->complex)->complex)^2^2->complex)->complex))`;
     `((ev2:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
   (chi2:(A->real)->complex^2^2->complex),
   (ac2:(((A->complex)->complex)^2^2->complex)->complex))`;
     `y1:rsub_gl->complex`; `y2:rsub_gl->complex`;
    `e:complex`] RSUB_PAIR_FORM)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    RSUB_TENSOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun tf -> ASSUME_TAC(CONJUNCT1 tf) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 tf))) THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `(\gx:rsub_gl. (y1:rsub_gl->complex)
   gx + e * (y2:rsub_gl->complex) gx)`; `xr:real`]
    RSUB_FT_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "bb" (MP_TAC o BETA_RULE o
    ISPECL [`\gx:rsub_gl. (norm((y1:rsub_gl->complex) ((gx:rsub_gl)) + e *
   (y2:rsub_gl->complex) ((gx:rsub_gl))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((gx:rsub_gl)))) rpow
   ((xr:real) - &1))`; `(\p. Re(cbd_rs_tensor (k:A ring) c d v1 v2 p))`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RSWA_BOX_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `(@m. haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   m)`;
    `mK:rsub_gl measure_space`; `dom:rsub_ad->bool`; `(@(w:num->A).
   free_basis (integer_ring,ring_of_integers (k:A ring)) (ring_of_int (k:A
   ring)) (extension_degree (subfield_generated (k:A ring) {},(k:A ring))
   I) (w:num->A))`;
    `(\gx:rsub_gl. (y1:rsub_gl->complex) gx + e * (y2:rsub_gl->complex) gx)`;
      `(\gx:rsub_gl.
   cbd_whittaker (k:A ring) (y1:rsub_gl->complex) gx + e * cbd_whittaker
   (k:A ring) (y2:rsub_gl->complex) gx)`; `(\p. Re(cbd_rs_tensor (k:A ring)
   c d v1 v2 p))`; `xr:real`] RSUB_UNFOLDED_CHAIN)) THEN
  ASM_REWRITE_TAC[GSYM cbd_box_measure] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Polarization on the folded side: the complex folded integrand of          *)
(* (y1,y2) is the combination of the folded integrands of y1 + e y2 for      *)
(* e = 1, -1, i, -i.                                                         *)
(* ------------------------------------------------------------------------- *)

let RSUB_FOLDED_POLARIZATION = prove
 (`!(k:A ring) s0 (mi:rsub_ad measure_space) dom (y1:rsub_gl->complex)
   (y2:rsub_gl->complex) c d v1 v2 xr. measure_real_integrable
   (prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) + (Cx(&1)) *
   (y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1)) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2)))))))))))))
   /\ measure_real_integrable (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) + (--Cx(&1)) *
   (y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1)) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2)))))))))))))
   /\ measure_real_integrable (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) + (ii) * (y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))) /\
   measure_real_integrable (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) + (--ii) *
   (y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1)) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2)))))))))))))
   ==> measure_integrable (prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   ((y1:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) *
   cnj((y2:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) * Cx((idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))))
   /\ measure_integral (prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   ((y1:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) *
   cnj((y2:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) * Cx((idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))))
   = (Cx(measure_real_integral (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) + (Cx(&1)) *
   (y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1)) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))))
   - Cx(measure_real_integral (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) + (--Cx(&1)) *
   (y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1)) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))))
   + ii * Cx(measure_real_integral (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) + (ii) * (y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2)))))))))))))) - ii *
   Cx(measure_real_integral (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) + (--ii) *
   (y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1)) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   z)$2$2))))))))))))))) / Cx(&4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`(prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool)))`;
    `\z:rsub_gl#rsub_ad. (norm((y1:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))) +
   (Cx(&1)) * (y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 *
   (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$2))))))))))))`;
    `\z:rsub_gl#rsub_ad. (norm((y1:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))) +
   (--Cx(&1)) * (y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 *
   (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$2))))))))))))`;
    `\z:rsub_gl#rsub_ad. (norm((y1:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))) +
   (ii) * (y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1)) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))`;
    `\z:rsub_gl#rsub_ad. (norm((y1:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))) +
   (--ii) * (y2:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1)) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))`;
    `\z:rsub_gl#rsub_ad. ((y1:rsub_gl->complex)((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))) *
   cnj((y2:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) * Cx((idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2)))))))))))))`]
   MEASURE_INTEGRAL_POLARIZATION)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `z:rsub_gl#rsub_ad` THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`(y1:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND(z:rsub_gl#rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND(z:rsub_gl#rsub_ad)):rsub_gl)) (FST
   z)))`;
    `(y2:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND(z:rsub_gl#rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND(z:rsub_gl#rsub_ad)):rsub_gl)) (FST
   z)))`]
   COMPLEX_POLARIZATION_NORM) THEN
  REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Polarization on the unfolded side, with the reordering of the factors     *)
(* (u,t,v) -> (v,u,t): the complex target integrand of (y1,y2) is            *)
(* integrable on mK x (mi x mi), with integral the combination of the        *)
(* integrals over mi x (mi x mK) of the target integrands of y1 + e y2.      *)
(* ------------------------------------------------------------------------- *)

let RSUB_TARGET_POLARIZATION = prove
 (`!(k:A ring) (mi:rsub_ad measure_space) (mK:rsub_gl measure_space)
   (y1:rsub_gl->complex) (y2:rsub_gl->complex) c d v1 v2 xr. number_field k
   /\ haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology (k:A
   ring)) (mi:rsub_ad measure_space) /\ haar_measure (subgroup_generated
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (adelic_maximal_compact (k:A ring))) (subtopology
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) (adelic_maximal_compact (k:A ring)))
   (mK:rsub_gl measure_space) /\ &0 < (c:real) /\ ring_unit
   (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   measure_real_integrable (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl measure_space)))
   (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) +
   (Cx(&1)) * cbd_whittaker (k:A ring) (y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl)))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))) /\ measure_real_integrable (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl
   measure_space))) (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A
   ring) (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) +
   (--Cx(&1)) * cbd_whittaker (k:A ring) (y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl)))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))) /\ measure_real_integrable (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl
   measure_space))) (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A
   ring) (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) + (ii) *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))) /\ measure_real_integrable (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl
   measure_space))) (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A
   ring) (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) + (--ii)
   * cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))) ==> measure_integrable (prod_measure (mK:rsub_gl measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mi:rsub_ad measure_space)))
   (\m:rsub_gl#rsub_ad#rsub_ad. cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad))))) *
   cnj(cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))) *
   cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$1),ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$2))) * Cx((idele_norm (k:A ring)
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow (&2 * (xr:real) - &2) *
   (idele_norm (k:A ring) (SND(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow
   ((xr:real) - &2))) /\ measure_integral (prod_measure (mK:rsub_gl
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mi:rsub_ad
   measure_space))) (\m:rsub_gl#rsub_ad#rsub_ad. cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad))))) *
   cnj(cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))) *
   cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$1),ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$2))) * Cx((idele_norm (k:A ring)
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow (&2 * (xr:real) - &2) *
   (idele_norm (k:A ring) (SND(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow
   ((xr:real) - &2))) = (Cx(measure_real_integral (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl
   measure_space))) (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A
   ring) (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) +
   (Cx(&1)) * cbd_whittaker (k:A ring) (y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl)))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2)))) - Cx(measure_real_integral (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl
   measure_space))) (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A
   ring) (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) +
   (--Cx(&1)) * cbd_whittaker (k:A ring) (y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl)))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2)))) + ii * Cx(measure_real_integral (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl
   measure_space))) (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A
   ring) (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) + (ii) *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2)))) - ii * Cx(measure_real_integral (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl
   measure_space))) (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A
   ring) (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) + (--ii)
   * cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))))) / Cx(&4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RSWA_BOX_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:rsub_ad measure_space`; `(@m. haar_measure
   (ring_additive_group(adele_ring (k:A ring))) (adele_topology (k:A ring))
   m)`;
                 `mK:rsub_gl measure_space`] RSUA_HAAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN
   `!e. (measure_real_integrable (prod_measure (mK:rsub_gl measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mi:rsub_ad measure_space)))
   (\m:rsub_gl#rsub_ad#rsub_ad. norm(cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad))))) + (e) *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$1),ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$2)))) * ((idele_norm (k:A ring)
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow (&2 * (xr:real) - &2) *
   (idele_norm (k:A ring) (SND(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow
   ((xr:real) - &2))) <=> measure_real_integrable (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl
   measure_space))) (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A
   ring) (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) + (e) *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2)))) /\ measure_real_integral (prod_measure (mK:rsub_gl measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mi:rsub_ad measure_space)))
   (\m:rsub_gl#rsub_ad#rsub_ad. norm(cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad))))) + (e) *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$1),ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$2)))) * ((idele_norm (k:A ring)
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow (&2 * (xr:real) - &2) *
   (idele_norm (k:A ring) (SND(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow
   ((xr:real) - &2))) = measure_real_integral (prod_measure (mi:rsub_ad
   measure_space) (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl
   measure_space))) (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A
   ring) (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) + (e) *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(REWRITE_RULE[] (ISPECL
     [`mi:rsub_ad measure_space`; `mi:rsub_ad measure_space`;
      `mK:rsub_gl measure_space`;
      `\m:rsub_gl#rsub_ad#rsub_ad. norm(cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad))))) + (e) *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$1),ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$2)))) * ((idele_norm (k:A ring)
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow (&2 * (xr:real) - &2) *
   (idele_norm (k:A ring) (SND(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow
   ((xr:real) - &2))`]
     PROD_MEASURE_ROTATE_INTEGRAL)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`(prod_measure (mK:rsub_gl measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mi:rsub_ad measure_space)))`;
    `\m:rsub_gl#rsub_ad#rsub_ad. norm(cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad))))) + (Cx(&1)) *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$1),ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$2)))) * ((idele_norm (k:A ring)
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow (&2 * (xr:real) - &2) *
   (idele_norm (k:A ring) (SND(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow
   ((xr:real) - &2))`;
    `\m:rsub_gl#rsub_ad#rsub_ad. norm(cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad))))) + (--Cx(&1)) *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$1),ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$2)))) * ((idele_norm (k:A ring)
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow (&2 * (xr:real) - &2) *
   (idele_norm (k:A ring) (SND(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow
   ((xr:real) - &2))`;
    `\m:rsub_gl#rsub_ad#rsub_ad. norm(cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad))))) + (ii) *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$1),ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$2)))) * ((idele_norm (k:A ring)
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow (&2 * (xr:real) - &2) *
   (idele_norm (k:A ring) (SND(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow
   ((xr:real) - &2))`;
    `\m:rsub_gl#rsub_ad#rsub_ad. norm(cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad))))) + (--ii) *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$1),ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$2)))) * ((idele_norm (k:A ring)
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow (&2 * (xr:real) - &2) *
   (idele_norm (k:A ring) (SND(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow
   ((xr:real) - &2))`;
    `\m:rsub_gl#rsub_ad#rsub_ad. cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad))))) *
   cnj(cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))) *
   cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$1),ring_mul (adele_ring (k:A ring))
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) ((FST
   ((m:rsub_gl#rsub_ad#rsub_ad)))$2$2))) * Cx((idele_norm (k:A ring)
   (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow (&2 * (xr:real) - &2) *
   (idele_norm (k:A ring) (SND(SND ((m:rsub_gl#rsub_ad#rsub_ad))))) rpow
   ((xr:real) - &2))`]
   MEASURE_INTEGRAL_POLARIZATION)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `m:rsub_gl#rsub_ad#rsub_ad` THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    RSUB_TENSOR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun tf -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
    [CONJUNCT2(CONJUNCT2 tf)]) THEN
  MP_TAC(ISPECL
   [`cbd_whittaker (k:A ring) (y1:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))`;
    `cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST(SND ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring
   (k:A ring))) (ring_0(adele_ring (k:A ring))) (FST(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))):rsub_gl)) ((ring_mat2 (SND(SND
   ((m:rsub_gl#rsub_ad#rsub_ad)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (FST ((m:rsub_gl#rsub_ad#rsub_ad)))))`]
   COMPLEX_POLARIZATION_NORM) THEN
  REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The pairing of y1 * (Eisenstein series) with y2 is the integral of the    *)
(* complex folded integrand over (slab domain) x dom (Fubini).               *)
(* ------------------------------------------------------------------------- *)

let RSUB_PAIRING_FUBINI = prove
 (`!(k:A ring) alpha beta s0 (mi:rsub_ad measure_space) dom xc1 xc2 U1 s1
   U2 s2 chis tb1 tb2 (y1:rsub_gl->complex) (y2:rsub_gl->complex) c d v1 v2
   xr. number_field k /\ is_slab_fundamental_domain (k:A ring) (alpha:real)
   (beta:real) (s0:rsub_gl->bool) /\ haar_measure (unit_group(adele_ring
   (k:A ring))) (idele_topology (k:A ring)) (mi:rsub_ad measure_space) /\
   fundamental_domain (principal_ideles (k:A ring)) (ring_mul (adele_ring
   (k:A ring))) (mi:rsub_ad measure_space) (dom:rsub_ad->bool) /\ &0 <
   (c:real) /\ ring_unit (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (y1:rsub_gl->complex) IN cbd_class_space k s0 xc1 U1 s1 chis tb1 /\
   (y2:rsub_gl->complex) IN cbd_class_space k s0 xc2 U2 s2 chis tb2 /\
   measure_integrable (prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   ((y1:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) *
   cnj((y2:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) * Cx((idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))))
   ==> spectrum_pairing k s0 (&1) (\gx. (y1:rsub_gl->complex) gx *
   cbd_rs_eis k mi dom (cbd_rs_tensor (k:A ring) c d v1 v2) (\u:rsub_ad.
   (xc1:rsub_ad->complex) u * cnj((xc2:rsub_ad->complex) u) * Cx(idele_norm
   (k:A ring) u rpow (-- &2))) xr gx) (y2:rsub_gl->complex) =
   measure_integral (prod_measure (restrict_measure (@m. haar_measure
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   ((y1:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) *
   cnj((y2:rsub_gl->complex)((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) * Cx((idele_norm (k:A ring)
   (ring_matrix_det (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow
   ((xr:real) - &1) * drop(family_sum ((ring_carrier (k:A ring) CROSS
   ring_carrier (k:A ring)) DELETE (ring_0 (k:A ring),ring_0 (k:A ring)))
   (\ab. lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring
   (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST
   z)$1$1))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND
   ab))) ((FST z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z)
   ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
                 `&1`] SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[] o
    MATCH_MP PROD_FUBINI_VECTOR) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[spectrum_pairing] THEN
  MATCH_MP_TAC RSO_INTEGRAL_EQ_ON THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:rsub_gl` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(gx:rsub_gl) IN group_carrier
   (general_linear_group(adele_ring (k:A ring)):rsub_gl group)` ASSUME_TAC
     THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `s0:rsub_gl->bool`; `xc1:rsub_ad->complex`; `xc2:rsub_ad->complex`;
    `U1:rsub_gl->bool`; `s1:(A->bool)->bool`; `U2:rsub_gl->bool`;
    `s2:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `tb1:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
         ((A->real)->complex^2^2->complex)#
         ((((A->complex)->complex)^2^2->complex)->complex)`;
    `tb2:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
         ((A->real)->complex^2^2->complex)#
         ((((A->complex)->complex)^2^2->complex)->complex)`;
    `y1:rsub_gl->complex`; `y2:rsub_gl->complex`; `c:real`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `xr:real`;
        `gx:rsub_gl`]
   RSUB_PAIRING_SECTION) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* RS_UNFOLD: the unfolded Rankin-Selberg integral.                          *)
(* ========================================================================= *)

let RS_UNFOLD = prove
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
   (mK:rsub_gl measure_space) ==> ?c0. &0 < c0 /\ !xc1 xc2 U1 s1 U2 s2 ev1
   chi1 ac1 ev2 chi2 ac2 (y1:rsub_gl->complex) (y2:rsub_gl->complex) c d v1
   v2 x. hecke_character k xc1 /\ has_modulus k xc1 (&1) /\ hecke_character
   k xc2 /\ has_modulus k xc2 (&1) /\ cbd_level k s1 U1 /\ cbd_level k s2
   U2 /\ chi1 IN (cbd_ktypes (k:A ring)) /\ chi2 IN (cbd_ktypes (k:A ring))
   /\ (y1:rsub_gl->complex) IN cbd_class_space (k:A ring)
   (s0:rsub_gl->bool) (xc1) (U1) (s1) (cbd_ktypes (k:A ring))
   ((ev1,chi1,ac1)) /\ (y2:rsub_gl->complex) IN cbd_class_space (k:A ring)
   (s0:rsub_gl->bool) (xc2) (U2) (s2) (cbd_ktypes (k:A ring))
   ((ev2,chi2,ac2)) /\ &0 < (c:real) /\ ring_unit
   (finite_adele_ring(ring_of_integers (k:A ring)))
   (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
   (v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\
   (v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
   (finite_adele_ring(ring_of_integers (k:A ring))) /\ &1 < x /\ x <= &2
   ==> measure_integrable (prod_measure (mK:rsub_gl measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mi:rsub_ad measure_space)))
   (\(v,u,t). cbd_whittaker (k:A ring) ((y1:rsub_gl->complex))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring
   (k:A ring)) ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl)) ((ring_mat2
   ((t:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl)))) *
   cnj(cbd_whittaker (k:A ring) ((y2:rsub_gl->complex)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl)) ((ring_mat2
   ((t:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl))))) *
   cbd_rs_tensor k c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   ((u:rsub_ad)) (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A ring))
   ((u:rsub_ad)) (((v:rsub_gl))$2$2))) * Cx((idele_norm (k:A ring)
   ((u:rsub_ad))) rpow (&2 * x - &2) * (idele_norm (k:A ring)
   ((t:rsub_ad))) rpow (x - &2))) /\ spectrum_pairing k s0 (&1) (\gx.
   (y1:rsub_gl->complex) gx * cbd_rs_eis k mi dom (cbd_rs_tensor (k:A ring)
   c d v1 v2) (\u:rsub_ad. (xc1:rsub_ad->complex) u *
   cnj((xc2:rsub_ad->complex) u) * Cx(idele_norm (k:A ring) u rpow (--
   &2))) x gx) (y2:rsub_gl->complex) = Cx c0 * measure_integral
   (prod_measure (mK:rsub_gl measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mi:rsub_ad measure_space))) (\(v,u,t). cbd_whittaker
   (k:A ring) ((y1:rsub_gl->complex)) ((ring_matrix_mul (adele_ring (k:A
   ring)) ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
   ((u:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) ((u:rsub_ad)):rsub_gl)) ((ring_mat2 ((t:rsub_ad))
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring)))
   (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl)))) *
   cnj(cbd_whittaker (k:A ring) ((y2:rsub_gl->complex)) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 ((u:rsub_ad)) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) ((u:rsub_ad)):rsub_gl)) ((ring_mat2
   ((t:rsub_ad)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A
   ring))) (ring_1(adele_ring (k:A ring))):rsub_gl)))) ((v:rsub_gl))))) *
   cbd_rs_tensor k c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   ((u:rsub_ad)) (((v:rsub_gl))$2$1),ring_mul (adele_ring (k:A ring))
   ((u:rsub_ad)) (((v:rsub_gl))$2$2))) * Cx((idele_norm (k:A ring)
   ((u:rsub_ad))) rpow (&2 * x - &2) * (idele_norm (k:A ring)
   ((t:rsub_ad))) rpow (x - &2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(DEPTH_CONV rsub_unpair_conv) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `mK:rsub_gl measure_space`] RSUB_PAIR_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "id"))) THEN
  EXISTS_TAC `c0:real` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPLICATE_TAC 18 GEN_TAC THEN X_GEN_TAC `xr:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e. norm e = &1 ==> measure_real_integrable (prod_measure
   (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
   (k:A ring)):rsub_gl group) (general_linear_topology (adele_ring (k:A
   ring)) (adele_topology (k:A ring)):rsub_gl topology) m)
   (s0:rsub_gl->bool)) (restrict_measure (mi:rsub_ad measure_space)
   (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad. (norm((y1:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z))) + e * (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_mat2 (SND z) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (SND z):rsub_gl)) (FST z)))) pow
   2 * (idele_norm (k:A ring) (ring_matrix_det (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) * drop(family_sum
   ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring)) DELETE (ring_0
   (k:A ring),ring_0 (k:A ring))) (\ab. lift(Re(cbd_rs_tensor (k:A ring) c
   d v1 v2 (((ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$1)))))),(ring_mul
   (adele_ring (k:A ring)) (SND z) ((ring_add (adele_ring (k:A ring))
   ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A ring) (FST ab)))
   ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring)) ((adele_map (k:A
   ring) (SND ab))) ((FST z)$2$2))))))))))))) /\ measure_real_integrable
   (prod_measure (mi:rsub_ad measure_space) (prod_measure (mi:rsub_ad
   measure_space) (mK:rsub_gl measure_space))) (\q:rsub_ad#rsub_ad#rsub_gl.
   norm(cbd_whittaker (k:A ring) (y1:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) + e *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2))) /\ measure_real_integral (prod_measure (restrict_measure (@m.
   haar_measure (general_linear_group(adele_ring (k:A ring)):rsub_gl group)
   (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
   ring)):rsub_gl topology) m) (s0:rsub_gl->bool)) (restrict_measure
   (mi:rsub_ad measure_space) (dom:rsub_ad->bool))) (\z:rsub_gl#rsub_ad.
   (norm((y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))) + e * (y2:rsub_gl->complex)
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (SND z)
   (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring (k:A ring))) (SND
   z):rsub_gl)) (FST z)))) pow 2 * (idele_norm (k:A ring) (ring_matrix_det
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (SND z) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring
   (k:A ring))) (SND z):rsub_gl)) (FST z))))) rpow ((xr:real) - &1)) *
   drop(family_sum ((ring_carrier (k:A ring) CROSS ring_carrier (k:A ring))
   DELETE (ring_0 (k:A ring),ring_0 (k:A ring))) (\ab.
   lift(Re(cbd_rs_tensor (k:A ring) c d v1 v2 (((ring_mul (adele_ring (k:A
   ring)) (SND z) ((ring_add (adele_ring (k:A ring)) ((ring_mul (adele_ring
   (k:A ring)) ((adele_map (k:A ring) (FST ab))) ((FST z)$1$1))) ((ring_mul
   (adele_ring (k:A ring)) ((adele_map (k:A ring) (SND ab))) ((FST
   z)$2$1)))))),(ring_mul (adele_ring (k:A ring)) (SND z) ((ring_add
   (adele_ring (k:A ring)) ((ring_mul (adele_ring (k:A ring)) ((adele_map
   (k:A ring) (FST ab))) ((FST z)$1$2))) ((ring_mul (adele_ring (k:A ring))
   ((adele_map (k:A ring) (SND ab))) ((FST z)$2$2))))))))))))) = c0 *
   measure_real_integral (prod_measure (mi:rsub_ad measure_space)
   (prod_measure (mi:rsub_ad measure_space) (mK:rsub_gl measure_space)))
   (\q:rsub_ad#rsub_ad#rsub_gl. norm(cbd_whittaker (k:A ring)
   (y1:rsub_gl->complex) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl)))))) + e *
   cbd_whittaker (k:A ring) (y2:rsub_gl->complex) ((ring_matrix_mul
   (adele_ring (k:A ring)) ((ring_matrix_mul (adele_ring (k:A ring))
   ((ring_mat2 (FST ((q:rsub_ad#rsub_ad#rsub_gl))) (ring_0(adele_ring (k:A
   ring))) (ring_0(adele_ring (k:A ring))) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl))):rsub_gl)) ((ring_mat2 (FST(SND
   ((q:rsub_ad#rsub_ad#rsub_gl)))) (ring_0(adele_ring (k:A ring)))
   (ring_0(adele_ring (k:A ring))) (ring_1(adele_ring (k:A
   ring))):rsub_gl)))) (SND(SND ((q:rsub_ad#rsub_ad#rsub_gl))))))) pow 2 *
   Re(cbd_rs_tensor (k:A ring) c d v1 v2 ((ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$1),ring_mul (adele_ring (k:A ring))
   (FST ((q:rsub_ad#rsub_ad#rsub_gl))) ((SND(SND
   ((q:rsub_ad#rsub_ad#rsub_gl))))$2$2)))) * ((idele_norm (k:A ring) (FST
   ((q:rsub_ad#rsub_ad#rsub_gl)))) rpow (&2 * (xr:real) - &2) * (idele_norm
   (k:A ring) (FST(SND ((q:rsub_ad#rsub_ad#rsub_gl))))) rpow ((xr:real) -
   &2)))`
  (LABEL_TAC "ide") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "id" (MP_TAC o SPECL
     [`xc1:rsub_ad->complex`; `xc2:rsub_ad->complex`; `U1:rsub_gl->bool`;
      `s1:(A->bool)->bool`; `U2:rsub_gl->bool`; `s2:(A->bool)->bool`;
      `ev1:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
      `chi1:(A->real)->complex^2^2->complex`;
      `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
      `ev2:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
      `chi2:(A->real)->complex^2^2->complex`;
      `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
      `y1:rsub_gl->complex`; `y2:rsub_gl->complex`; `c:real`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `xr:real`;
          `e:complex`]) THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "id" (K ALL_TAC)] THEN
  USE_THEN "ide" (MP_TAC o SPEC `Cx(&1)`) THEN
  USE_THEN "ide" (MP_TAC o SPEC `--Cx(&1)`) THEN
  USE_THEN "ide" (MP_TAC o SPEC `ii`) THEN
  REMOVE_THEN "ide" (MP_TAC o SPEC `--ii`) THEN
  REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; COMPLEX_NORM_II; REAL_ABS_NUM] THEN
  REPLICATE_TAC 4 STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:rsub_gl->bool`; `mi:rsub_ad measure_space`;
    `dom:rsub_ad->bool`; `y1:rsub_gl->complex`; `y2:rsub_gl->complex`;
    `c:real`; `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `xr:real`]
   RSUB_FOLDED_POLARIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:rsub_ad measure_space`; `mK:rsub_gl measure_space`;
    `y1:rsub_gl->complex`; `y2:rsub_gl->complex`;
    `c:real`; `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `xr:real`]
   RSUB_TARGET_POLARIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:rsub_gl->bool`;
    `mi:rsub_ad measure_space`; `dom:rsub_ad->bool`;
    `xc1:rsub_ad->complex`; `xc2:rsub_ad->complex`; `U1:rsub_gl->bool`;
    `s1:(A->bool)->bool`; `U2:rsub_gl->bool`; `s2:(A->bool)->bool`;
    `(cbd_ktypes (k:A ring))`;
      `((ev1:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
   (chi1:(A->real)->complex^2^2->complex),
   (ac1:(((A->complex)->complex)^2^2->complex)->complex))`;
     `((ev2:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
   (chi2:(A->real)->complex^2^2->complex),
   (ac2:(((A->complex)->complex)^2^2->complex)->complex))`;
     `y1:rsub_gl->complex`; `y2:rsub_gl->complex`;
    `c:real`; `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `v2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `xr:real`]
   RSUB_PAIRING_FUBINI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;

remove_type_abbrev "rsub_ad";;
remove_type_abbrev "rsub_gl";;
the_interface := cbd_rs_zeta_saved_interface;;
type_invention_error := cbd_rs_zeta_saved_tie;;
