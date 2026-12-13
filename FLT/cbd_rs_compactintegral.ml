(* ========================================================================= *)
(* The integral over the maximal compact subgroup in the Euler factorization *)
(* of the Rankin-Selberg integral (Langlands-Tunnell; one half of the        *)
(* analytic block of RS_ZETA_EULER).                                         *)
(*                                                                           *)
(*   RS_ZETA_COMPACT_INTEGRAL   for members y1, y2 of two spherical class    *)
(*       spaces at a level Ub that contains the principal congruence         *)
(*       subgroup of the integral finite idele d: if the integrand F of      *)
(*       RS_UNFOLD for the tensor (c,d,0,1) is integrable on mK x (mi x mi)  *)
(*       (mK a Haar measure of the adelic maximal compact subgroup, mi of    *)
(*       the ideles), then its value at the identity, the product            *)
(*       A(u) * B(t), is integrable on mi x mi and the integral of F is      *)
(*       Cx kap times the integral of A(u) * B(t), with a constant kap > 0   *)
(*       that depends only on k, d and mK.                                   *)
(*                                                                           *)
(* Route. E is the set of the v in the maximal compact subgroup whose lower  *)
(* left entry has finite part in d * OHAT (OHAT the integral finite adeles), *)
(* and kap is its measure. E is open in the compact group and contains the   *)
(* identity, so 0 < kap. Off E the tensor vanishes at (0,u) v for every      *)
(* idele u (ring algebra). On E, v = n(x0) z(p) d(q) w with ideles p, q of   *)
(* norm 1 and w in the stabilizer of the tensor: the lower right entry is a  *)
(* unit modulo d and is lifted to a unit of OHAT (the local integers are     *)
(* local rings); so F(v,u,t) = A(p u) * B(q t) by the laws of the Whittaker  *)
(* function (unipotent, centre, right invariance under the level and under   *)
(* the unitary group at infinity), the stabilizer of the tensor and          *)
(* norm(standard character) = 1. Fubini over mK and the invariance of        *)
(* mi x mi under translations give the two claims. Of the hypotheses on d    *)
(* only "d is a finite idele with nonnegative valuations" is used (not the   *)
(* valuations at the primes of sb and outside sb).                           *)
(*                                                                           *)
(* The laws of the Whittaker function (RS_WHITTAKER_UNIPOTENT, _CENTRE,      *)
(* _TRANSLATE, _INVARIANT) are theorems of FLT/cbd_rs_whittaker.ml. The      *)
(* file uses RS_TENSOR_STABILIZER (FLT/cbd_rs_eisenstein.ml);                *)
(* RS_MEMBER_SPHERICAL (FLT/cbd_rs_arch.ml). Numeral priorities are pinned   *)
(* for the text and the interface is restored at the end;                    *)
(* type_invention_error is on for the text. The first section holds general  *)
(* lemmas.                                                                   *)
(* ========================================================================= *)

let cbd_rs_compactintegral_saved_tie = !type_invention_error;;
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
(* The laws of the Whittaker function and the lemma RSWA_PINS_BOX.           *)
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker.ml";;
(* RSO_GL_MUL (its file is loaded by the line above already).                *)
type_invention_error := false;;
needs "FLT/cbd_rs_orthtranslates.ml";;
(* RS_TENSOR_STABILIZER (rsea).                                              *)
type_invention_error := false;;
needs "FLT/cbd_rs_eisenstein.ml";;
(* RS_MEMBER_SPHERICAL.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_rs_arch.ml";;
type_invention_error := true;;

let cbd_rs_compactintegral_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The adele ring as a product: the two components of the ring operations,   *)
(* the carrier, the units.                                                   *)
(* ------------------------------------------------------------------------- *)

let ADELE_RING_PROJECTIONS = prove
 (`(!k:A ring. FST((ring_0(adele_ring k))) = (ring_0(infinite_adele_ring k)))
   /\
   (!k:A ring. SND((ring_0(adele_ring k))) =
     (ring_0(finite_adele_ring(ring_of_integers k)))) /\
   (!k:A ring. FST((ring_1(adele_ring k))) = (ring_1(infinite_adele_ring k)))
     /\
   (!k:A ring. SND((ring_1(adele_ring k))) =
     (ring_1(finite_adele_ring(ring_of_integers k)))) /\
   (!(k:A ring) x. FST(ring_neg (adele_ring k) x) = ring_neg
     (infinite_adele_ring k) (FST x)) /\
   (!(k:A ring) x. SND(ring_neg (adele_ring k) x) = ring_neg
     (finite_adele_ring(ring_of_integers k)) (SND x)) /\
   (!(k:A ring) x y.
        FST(ring_add (adele_ring k) x y) = ring_add (infinite_adele_ring k)
          (FST x) (FST y)) /\
   (!(k:A ring) x y.
        SND(ring_add (adele_ring k) x y) = ring_add
          (finite_adele_ring(ring_of_integers k)) (SND x) (SND y)) /\
   (!(k:A ring) x y.
        FST(ring_sub (adele_ring k) x y) = ring_sub (infinite_adele_ring k)
          (FST x) (FST y)) /\
   (!(k:A ring) x y.
        SND(ring_sub (adele_ring k) x y) = ring_sub
          (finite_adele_ring(ring_of_integers k)) (SND x) (SND y)) /\
   (!(k:A ring) x y.
        FST(ring_mul (adele_ring k) x y) = ring_mul (infinite_adele_ring k)
          (FST x) (FST y)) /\
   (!(k:A ring) x y.
        SND(ring_mul (adele_ring k) x y) = ring_mul
          (finite_adele_ring(ring_of_integers k)) (SND x) (SND y))`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; ring_sub] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND]);;

let IN_ADELE_RING_CARRIER = prove
 (`!(k:A ring)
   (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool)).
        x IN ring_carrier (adele_ring k) <=>
        FST x IN ring_carrier (infinite_adele_ring k) /\ SND x IN ring_carrier
          (finite_adele_ring(ring_of_integers k))`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS; FST; SND]);;

let RING_UNIT_ADELE_RING = prove
 (`!(k:A ring)
   (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool)).
        ring_unit (adele_ring k) x <=>
        ring_unit (infinite_adele_ring k) (FST x) /\ ring_unit
          (finite_adele_ring(ring_of_integers k)) (SND x)`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING; FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* The integral finite adeles: membership place by place; an idele with      *)
(* nonnegative valuations is integral.                                       *)
(* ------------------------------------------------------------------------- *)

let IN_INTEGRAL_FINITE_ADELES = prove
 (`!(r:A ring) x.
        x IN integral_finite_adeles r <=>
        EXTENSIONAL {P | prime_ideal r P /\ ~(P = {ring_0 r})} x /\
        !P. prime_ideal r P /\ ~(P = {ring_0 r}) ==> x P IN (IMAGE
          (ring_fractionate (adic_completion_ring r P) {a | ring_regular
          (adic_completion_ring r P) a}) (ring_carrier(adic_completion_ring r
          P)))`,
  REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM]);;

let INTEGRAL_FINITE_ADELES_SUBSET_CARRIER = prove
 (`!(r:A ring) x.
        x IN integral_finite_adeles r ==> x IN ring_carrier (finite_adele_ring
          r)`,
  SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of; SUBSET]);;

let RING_UNIT_INTEGRAL_FINITE_ADELES_INVERSE = prove
 (`!(r:A ring) x.
        ring_unit (subring_generated (finite_adele_ring r)
          (integral_finite_adeles r)) x <=>
        x IN integral_finite_adeles r /\
        ?y. y IN integral_finite_adeles r /\
            ring_mul (finite_adele_ring r) x y = ring_1 (finite_adele_ring r)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
  SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; INTEGRAL_FINITE_ADELES_SUBRING;
           CONJUNCT2 SUBRING_GENERATED]);;

let FINITE_ADELE_VALUATION_NONNEG_INTEGRAL = prove
 (`!(r:A ring) d.
        dedekind_domain r /\ d IN ring_carrier (finite_adele_ring r) /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> &0 <= finite_adele_valuation r P d)
        ==> d IN integral_finite_adeles r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_INTEGRAL_FINITE_ADELES] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
                 ring_carrier (finite_adele_ring (r:A ring))` THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `P:A->bool`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     FINITE_ADELE_VALUATION_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISJ2_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The local integers at a nonzero prime of a Dedekind domain form a local   *)
(* ring (the isomorphic image of the completion, a discrete valuation ring). *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RING_ADIC_COMPLETION_INTEGERS = prove
 (`!(r:A ring) P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> local_ring (subring_generated (fraction_ring(adic_completion_ring r
          P)) (IMAGE (ring_fractionate (adic_completion_ring r P) {a |
          ring_regular (adic_completion_ring r P) a})
          (ring_carrier(adic_completion_ring r P))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_fractionate (adic_completion_ring (r:A ring) P) {a | ring_regular
     (adic_completion_ring r P) a}`;
    `(adic_completion_ring (r:A ring) P)`; `(fraction_ring(adic_completion_ring
      (r:A ring) P))`]
   RING_ISOMORPHISM_ONTO_IMAGE) THEN
  REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE; ring_image] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC) THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_RING_LOCALITY) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[DVR]);;

(* ------------------------------------------------------------------------- *)
(* Unit lifting: an integral finite adele u that is a unit modulo an         *)
(* integral finite adele d (u * m = 1 + d * z) is congruent modulo d to a    *)
(* unit of the integral finite adeles. (At the primes where d is a local     *)
(* unit take 1, at the others u itself, which is a unit there because the    *)
(* local integers are a local ring.)                                         *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_FINITE_ADELES_UNIT_LIFT =
  let lemma = prove
   (`!(r:B ring) d i u.
        d IN ring_carrier r /\ i IN ring_carrier r /\ u IN ring_carrier r /\
        ring_mul r d i = ring_1 r
        ==> ring_1 r =
            ring_add r u (ring_mul r d (ring_mul r i
                           (ring_sub r (ring_1 r) u)))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  prove
 (`!(r:A ring) d u m z.
        dedekind_domain r /\
        d IN integral_finite_adeles r /\ u IN integral_finite_adeles r /\
        m IN integral_finite_adeles r /\ z IN integral_finite_adeles r /\
        ring_mul (finite_adele_ring r) u m =
        ring_add (finite_adele_ring r) (ring_1 (finite_adele_ring r)) (ring_mul
          (finite_adele_ring r) d z)
        ==> ?e y. ring_unit (subring_generated (finite_adele_ring r)
          (integral_finite_adeles r)) e /\
                  y IN integral_finite_adeles r /\
                  e = ring_add (finite_adele_ring r) u (ring_mul
          (finite_adele_ring r) d y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "d") (CONJUNCTS_THEN2 (LABEL_TAC "u")
     (CONJUNCTS_THEN2 (LABEL_TAC "m") (CONJUNCTS_THEN2 (LABEL_TAC "z")
       (LABEL_TAC "eq")))))) THEN
  SUBGOAL_THEN
   `!P. prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})
        ==> (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN (IMAGE
          (ring_fractionate (adic_completion_ring r P) {a | ring_regular
          (adic_completion_ring r P) a}) (ring_carrier(adic_completion_ring r
          P))) /\ (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
          (IMAGE (ring_fractionate (adic_completion_ring r P) {a | ring_regular
          (adic_completion_ring r P) a}) (ring_carrier(adic_completion_ring r
          P))) /\
            (m:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN (IMAGE
          (ring_fractionate (adic_completion_ring r P) {a | ring_regular
          (adic_completion_ring r P) a}) (ring_carrier(adic_completion_ring r
          P))) /\ (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
          (IMAGE (ring_fractionate (adic_completion_ring r P) {a | ring_regular
          (adic_completion_ring r P) a}) (ring_carrier(adic_completion_ring r
          P)))`
  (LABEL_TAC "loc") THENL
   [MAP_EVERY (fun l -> USE_THEN l (ASSUME_TAC o CONJUNCT2 o
       GEN_REWRITE_RULE I [IN_INTEGRAL_FINITE_ADELES]))
     ["d"; "u"; "m"; "z"] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})
        ==> ring_mul (fraction_ring(adic_completion_ring r P))
          ((u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) (m P) =
            ring_add (fraction_ring(adic_completion_ring r P)) (ring_1
          (fraction_ring(adic_completion_ring r P)))
                     (ring_mul (fraction_ring(adic_completion_ring r P))
          ((d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) (z P))`
  (LABEL_TAC "leq") THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    USE_THEN "eq" (MP_TAC o C AP_THM `P:A->bool`) THEN
    REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 (r:A ring)})}
      (\P. if ring_unit (subring_generated (fraction_ring(adic_completion_ring
        r P)) (IMAGE (ring_fractionate (adic_completion_ring r P) {a |
        ring_regular (adic_completion_ring r P) a})
        (ring_carrier(adic_completion_ring r P))))
        ((d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)
           then ring_1 (fraction_ring(adic_completion_ring r P)) else
          (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)` THEN
  EXISTS_TAC
   `RESTRICTION {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 (r:A ring)})}
      (\P. if ring_unit (subring_generated (fraction_ring(adic_completion_ring
        r P)) (IMAGE (ring_fractionate (adic_completion_ring r P) {a |
        ring_regular (adic_completion_ring r P) a})
        (ring_carrier(adic_completion_ring r P))))
        ((d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)
           then ring_mul (fraction_ring(adic_completion_ring r P)) (ring_inv
          (fraction_ring(adic_completion_ring r P)) (d P))
                  (ring_sub (fraction_ring(adic_completion_ring r P)) (ring_1
          (fraction_ring(adic_completion_ring r P)))
          ((u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P))
           else ring_0 (fraction_ring(adic_completion_ring r P)))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THENL
     [MP_TAC(ISPEC `(subring_generated (fraction_ring(adic_completion_ring (r:A
       ring) P)) (IMAGE (ring_fractionate (adic_completion_ring (r:A ring) P)
       {a | ring_regular (adic_completion_ring (r:A ring) P) a})
       (ring_carrier(adic_completion_ring (r:A ring) P))))` RING_UNIT_1) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    USE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "leq" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      LOCAL_RING_ADIC_COMPLETION_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (r:A ring) P))`;
      `(IMAGE (ring_fractionate (adic_completion_ring (r:A ring) P) {a |
      ring_regular (adic_completion_ring (r:A ring) P) a})
      (ring_carrier(adic_completion_ring (r:A ring) P)))`]
      CARRIER_SUBRING_GENERATED_SUBRING) THEN
    REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (subring_generated (fraction_ring(adic_completion_ring (r:A
       ring) P)) (IMAGE (ring_fractionate (adic_completion_ring r P) {a |
       ring_regular (adic_completion_ring r P) a})
       (ring_carrier(adic_completion_ring r P)))) (ring_mul (subring_generated
       (fraction_ring(adic_completion_ring r P)) (IMAGE (ring_fractionate
       (adic_completion_ring r P) {a | ring_regular (adic_completion_ring r P)
       a}) (ring_carrier(adic_completion_ring r P))))
       ((u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) (m P))`
    MP_TAC THENL
     [REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`(subring_generated (fraction_ring(adic_completion_ring (r:A ring) P))
         (IMAGE (ring_fractionate (adic_completion_ring (r:A ring) P) {a |
         ring_regular (adic_completion_ring (r:A ring) P) a})
         (ring_carrier(adic_completion_ring (r:A ring) P))))`;
        `ring_mul (fraction_ring(adic_completion_ring (r:A ring) P))
          ((d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) (z P)`]
       LOCAL_RING_UNIT_ADD_NONUNIT) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_MUL THEN
        ASM_REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS];
        MP_TAC(ISPECL
         [`(subring_generated (fraction_ring(adic_completion_ring (r:A ring)
          P)) (IMAGE (ring_fractionate (adic_completion_ring (r:A ring) P) {a |
          ring_regular (adic_completion_ring (r:A ring) P) a})
          (ring_carrier(adic_completion_ring (r:A ring) P))))`;
          `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
          `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`]
         RING_UNIT_MUL_EQ) THEN
        REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN ASM_REWRITE_TAC[] THEN
        TRY(SIMP_TAC[])];
      ASM_SIMP_TAC[RING_UNIT_MUL_EQ] THEN SIMP_TAC[]];
    REWRITE_TAC[integral_finite_adeles; RESTRICTION_IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    COND_CASES_TAC THENL
     [MP_TAC(ISPECL
       [`(fraction_ring(adic_completion_ring (r:A ring) P))`; `(IMAGE
         (ring_fractionate (adic_completion_ring (r:A ring) P) {a |
         ring_regular (adic_completion_ring (r:A ring) P) a})
         (ring_carrier(adic_completion_ring (r:A ring) P)))`;
         `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`]
       RING_UNIT_SUBRING_GENERATED) THEN
      ASM_REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS] THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS] THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_SIMP_TAC[SUBRING_ADIC_COMPLETION_INTEGERS; IN_SUBRING_1];
      MATCH_MP_TAC IN_SUBRING_0 THEN
      REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS]];
    REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    USE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      SUBRING_ADIC_COMPLETION_INTEGERS) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    COND_CASES_TAC THENL
     [MP_TAC(ISPECL
       [`(fraction_ring(adic_completion_ring (r:A ring) P))`; `(IMAGE
         (ring_fractionate (adic_completion_ring (r:A ring) P) {a |
         ring_regular (adic_completion_ring (r:A ring) P) a})
         (ring_carrier(adic_completion_ring (r:A ring) P)))`;
         `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`]
       RING_UNIT_SUBRING_GENERATED) THEN
      ASM_REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS] THEN STRIP_TAC THEN
      MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[RING_MUL_RINV];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* The standard character of the adeles has norm 1.                          *)
(* ------------------------------------------------------------------------- *)

let STANDARD_ADELIC_CHARACTER_NORM = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier(adele_ring k)
        ==> norm(standard_adelic_character k x) = &1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
  EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_STANDARD]);;

(* ------------------------------------------------------------------------- *)
(* Integrals of vector valued functions for a left invariant measure (the    *)
(* vector form of LEFT_INVARIANT_MEASURE_REAL_INTEGRAL).                     *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_VECTOR_INTEGRAL = prove
 (`!G (m:A measure_space) a (h:A->real^N).
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
             measure_integrable m h) /\
            measure_integral m (\x. h(group_mul G a x)) =
            measure_integral m h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (measure_real_integrable m
           (\x. (h:A->real^N)(group_mul G a x)$i) <=>
         measure_real_integrable m (\x. h x$i)) /\
        measure_real_integral m (\x. (h:A->real^N)(group_mul G a x)$i) =
        measure_real_integral m (\x. h x$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                   `\x. (h:A->real^N) x$i`]
      LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[measure_integral; measure_integrable]]);;

(* ------------------------------------------------------------------------- *)
(* Fubini for an integrable function on a product whose sections vanish off  *)
(* a set e of finite positive measure and have, over e, the integral and     *)
(* the integrability of one function h: then h is integrable and the         *)
(* integral is the measure of e times the integral of h.                     *)
(* ------------------------------------------------------------------------- *)

let PROD_FUBINI_VECTOR_SECTIONS = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A#B->real^N) e
    (h:B->real^N).
        measure_integrable (prod_measure m1 m2) f /\
        e IN measure_finite m1 /\ ~(measure_null m1 e) /\
        (!x y. x IN measure_carrier m1 /\ ~(x IN e) /\
               y IN measure_carrier m2
               ==> f(x,y) = vec 0) /\
        (!x. x IN e
             ==> (measure_integrable m2 (\y. f(x,y)) <=>
                  measure_integrable m2 h) /\
                 measure_integral m2 (\y. f(x,y)) = measure_integral m2 h)
        ==> measure_integrable m2 h /\
            measure_integral (prod_measure m1 m2) f =
            measure_value m1 e % measure_integral m2 h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "off")
     (LABEL_TAC "on"))))) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `f:A#B->real^N`] PROD_FUBINI_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ae")
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [USE_THEN "ae" (X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC o
      REWRITE_RULE[measure_ae]) THEN
    SUBGOAL_THEN `?x:A. x IN e /\ ~(x IN n)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `~((e:A->bool) SUBSET n) ==> ?x. x IN e /\ ~(x IN n)`) THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~measure_null (m1:A measure_space) e` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
      EXISTS_TAC `n:A->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN measure_carrier m1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m1:A measure_space`; `e:A->bool`]
        MEASURE_FINITE_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "on" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `e:A->bool`;
                   `measure_integral (m2:B measure_space) (h:B->real^N)`]
      MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`m1:A measure_space`;
      `\x:A. measure_integral (m2:B measure_space)
               (\y. (f:A#B->real^N)(x,y))`;
      `\x:A. if x IN e then measure_integral (m2:B measure_space)
                              (h:B->real^N)
             else vec 0`] MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [USE_THEN "on" (MP_TAC o SPEC `x:A`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        MP_TAC(ISPECL [`m2:B measure_space`; `\y:B. (f:A#B->real^N)(x,y)`]
          MEASURE_INTEGRAL_ZERO_ON) THEN
        ANTS_TAC THENL
         [X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          USE_THEN "off" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          SIMP_TAC[]]];
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The adelic maximal compact subgroup in terms of the entries of a 2 x 2    *)
(* matrix of adeles: the finite parts are integral with a determinant that   *)
(* is a unit of the integral finite adeles, and the infinite parts are row   *)
(* isometries at every complex embedding.                                    *)
(* ------------------------------------------------------------------------- *)

let ADELIC_MAXIMAL_COMPACT_MAT2_IMP = prove
 (`!(k:A ring)
   (a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))
   b c d.
        ring_mat2 a b c d IN adelic_maximal_compact k
        ==> ring_mat2 a b c d IN group_carrier(general_linear_group(adele_ring
          k)) /\
            SND a IN (integral_finite_adeles(ring_of_integers k)) /\ SND b IN
          (integral_finite_adeles(ring_of_integers k)) /\
            SND c IN (integral_finite_adeles(ring_of_integers k)) /\ SND d IN
          (integral_finite_adeles(ring_of_integers k)) /\
            ring_unit (subring_generated (finite_adele_ring(ring_of_integers
          k)) (integral_finite_adeles(ring_of_integers k))) ((ring_sub
          (finite_adele_ring(ring_of_integers k)) ((ring_mul
          (finite_adele_ring(ring_of_integers k)) (SND a) (SND d))) ((ring_mul
          (finite_adele_ring(ring_of_integers k)) (SND b) (SND c))))) /\
            ring_mat2 (SND a) (SND b) (SND c) (SND d) IN
            finite_level_zero (ring_of_integers k)
                              (ring_carrier(ring_of_integers k)) /\
            (!s. s IN complex_embeddings k
                 ==> complex_row_isometry
                      (ring_mat2 (FST a s) (FST b s) (FST c s) (FST d s)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adelic_maximal_compact; adelic_level_zero; IN_ELIM_THM;
              MATRIX_LAMBDA_SND_RING_MAT2; MATRIX_LAMBDA_FST_MAT2;
              RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_LEVEL_ZERO_DET_INTEGRAL_UNIT) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [finite_level_zero]) THEN
  REWRITE_TAC[IN_ELIM_THM; finite_level_zero_matrix; FORALL_1_2_2;
              RING_MAT2_COMPONENT; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET_MAT2]);;

let IN_ADELIC_MAXIMAL_COMPACT_MAT2 = prove
 (`!(k:A ring)
   (a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))
   b c d.
        number_field k /\
        ring_mat2 a b c d IN group_carrier(general_linear_group(adele_ring k))
          /\
        SND a IN (integral_finite_adeles(ring_of_integers k)) /\ SND b IN
          (integral_finite_adeles(ring_of_integers k)) /\
        SND c IN (integral_finite_adeles(ring_of_integers k)) /\ SND d IN
          (integral_finite_adeles(ring_of_integers k)) /\
        ring_unit (subring_generated (finite_adele_ring(ring_of_integers k))
          (integral_finite_adeles(ring_of_integers k))) ((ring_sub
          (finite_adele_ring(ring_of_integers k)) ((ring_mul
          (finite_adele_ring(ring_of_integers k)) (SND a) (SND d))) ((ring_mul
          (finite_adele_ring(ring_of_integers k)) (SND b) (SND c))))) /\
        (!s. s IN complex_embeddings k
             ==> complex_row_isometry
                  (ring_mat2 (FST a s) (FST b s) (FST c s) (FST d s)))
        ==> ring_mat2 a b c d IN adelic_maximal_compact k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ga")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "u") (LABEL_TAC "iso")))))))) THEN
  REWRITE_TAC[adelic_maximal_compact; IN_ELIM_THM; MATRIX_LAMBDA_FST_MAT2;
              RING_MAT2_COMPONENT] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "iso" ACCEPT_TAC] THEN
  ASM_SIMP_TAC[ADELIC_LEVEL_ZERO_CARRIER_ENTRIES; IN_ELIM_THM] THEN
  USE_THEN "ga" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2] THEN
  REWRITE_TAC[FORALL_1_2_2; RING_MAT2_COMPONENT; ADELE_RING_PROJECTIONS] THEN
  SUBGOAL_THEN
   `SND(ring_inv (adele_ring (k:A ring)) (ring_sub (adele_ring k) (ring_mul
     (adele_ring k)
     (a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) d)
                                      (ring_mul (adele_ring k) b c))) IN
          (integral_finite_adeles(ring_of_integers k))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC
     `ring_sub (adele_ring (k:A ring)) (ring_mul (adele_ring k)
       (a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) d) (ring_mul (adele_ring k) b c)`
     (MATCH_MP RING_HOMOMORPHISM_INV
       (CONJUNCT1(CONJUNCT2(SPEC `k:A ring` ADELE_RING_FST_SND))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ADELE_RING_PROJECTIONS] THEN
    USE_THEN "u" MP_TAC THEN
    SIMP_TAC[RING_UNIT_SUBRING_GENERATED; INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_NEG;
               INTEGRAL_FINITE_ADELES_SUBRING]);;

(* ------------------------------------------------------------------------- *)
(* The multiples d * z, z integral, of a finite idele d form an open set of  *)
(* the finite adeles (the preimage of the integral finite adeles under the   *)
(* multiplication by the inverse of d).                                      *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_FINITE_ADELE_UNIT_MULTIPLES =
  let lemma1 = prove
   (`!(r:B ring) d di z.
        d IN ring_carrier r /\ di IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r di d = ring_1 r
        ==> ring_mul r di (ring_mul r d z) = z`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma2 = prove
   (`!(r:B ring) d di x.
        d IN ring_carrier r /\ di IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r di d = ring_1 r
        ==> x = ring_mul r d (ring_mul r di x)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  prove
 (`!(r:A ring) d.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) d
        ==> open_in (finite_adele_topology r)
              {x | ?z. z IN integral_finite_adeles r /\
                       x = ring_mul (finite_adele_ring r) d z}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `{x | ?z. z IN integral_finite_adeles (r:A ring) /\
             x = ring_mul (finite_adele_ring r) d z} =
    {x | x IN topspace(finite_adele_topology r) /\
         ring_mul (finite_adele_ring r) (ring_inv (finite_adele_ring r) d) x IN
          integral_finite_adeles r}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN
       `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      SUBGOAL_THEN `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier (finite_adele_ring (r:A ring))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBSET_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      SUBGOAL_THEN
       `ring_mul (finite_adele_ring (r:A ring)) (ring_inv (finite_adele_ring r)
         d) (ring_mul (finite_adele_ring r) d z) = z`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[RING_MUL_LINV; RING_INV];
      STRIP_TAC THEN
      EXISTS_TAC `ring_mul (finite_adele_ring (r:A ring)) (ring_inv
        (finite_adele_ring r) d)
        (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC lemma2 THEN ASM_SIMP_TAC[RING_MUL_LINV; RING_INV]];
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `finite_adele_topology (r:A ring)` THEN
    ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES] THEN
    REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL
     [`(finite_adele_ring (r:A ring))`; `finite_adele_topology (r:A ring)`;
       `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     TOPOLOGICAL_RING_UNIT_MUL_HOMEOMORPHIC_MAPS) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; homeomorphic_maps]]);;

(* ========================================================================= *)
(* The proof of RS_ZETA_COMPACT_INTEGRAL.                                    *)
(* ========================================================================= *)

(* The hypotheses of a statement as assumptions, split at conjunctions only  *)
(* (quantified and existential hypotheses stay as they are).                 *)

let RSZC_ASSUME_TAC : tactic =
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* The first n universal quantifiers of a theorem, specialized to their own  *)
(* variables.                                                                *)

let RSZC_OWN n th =
  funpow n (fun th -> SPEC (fst(dest_forall(concl th))) th) th;;

(* The simplifier with the assumptions, proving side conditions to the depth *)
(* n (ASM_SIMP_TAC stops at depth 3: nested carrier memberships need more).  *)

let RSZC_ASM_SIMP_TAC n =
  ASM (fun thl ->
    CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) n thl));;

(* ------------------------------------------------------------------------- *)
(* GL2 of the adeles as a group; the matrices z(u), d(t), n(x). (The         *)
(* multiplication of the group is the matrix product: RSO_GL_MUL of          *)
(* FLT/cbd_rs_orthtranslates.ml.)                                            *)
(* ------------------------------------------------------------------------- *)

let RSZC_GA_MUL = prove
 (`!(r:A ring) (x:A^N^N) y.
        x IN group_carrier(general_linear_group r) /\
        y IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r x y IN group_carrier(general_linear_group r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^N^N)group`;
                 `x:A^N^N`; `y:A^N^N`] GROUP_MUL) THEN
  ASM_REWRITE_TAC[RSO_GL_MUL]);;

let RSZC_GA_ASSOC = prove
 (`!(r:A ring) (x:A^N^N) y z.
        x IN group_carrier(general_linear_group r) /\
        y IN group_carrier(general_linear_group r) /\
        z IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r (ring_matrix_mul r x y) z =
            ring_matrix_mul r x (ring_matrix_mul r y z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^N^N)group`;
                 `x:A^N^N`; `y:A^N^N`; `z:A^N^N`] GROUP_MUL_ASSOC) THEN
  ASM_REWRITE_TAC[RSO_GL_MUL] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let RSZC_GA_TORUS = prove
 (`!(k:A ring) u t x.
        ring_unit (adele_ring k) u /\ ring_unit (adele_ring k) t /\ x IN
          ring_carrier (adele_ring k)
        ==> (ring_mat2 (u) (ring_0(adele_ring k)) (ring_0(adele_ring k))
          (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
          k)) /\ (ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
          (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
          k)) /\ (ring_mat2 (ring_1(adele_ring k)) (x) (ring_0(adele_ring k))
          (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
          k)) /\
            (ring_matrix_mul (adele_ring k) ((ring_mat2 (u) (ring_0(adele_ring
          k)) (ring_0(adele_ring k))
          (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) ((ring_mat2 (t) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))) IN group_carrier(general_linear_group(adele_ring
          k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(a /\ b /\ c) /\ (a /\ b ==> d) ==> a /\ b /\ c /\ d`)
    THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_UNIT_1];
    MATCH_ACCEPT_TAC RSZC_GA_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The embedding of a 2 x 2 matrix of infinite adeles as a matrix of pairs.  *)
(* ------------------------------------------------------------------------- *)

let RSZC_ARCH_MAT2 = prove
 (`!(k:A ring) (a:(A->complex)->complex) b c d.
        (arch_gl_embedding k (ring_mat2 a b c
          d):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2) =
        ring_mat2 (a,(ring_1(finite_adele_ring(ring_of_integers k))))
          (b,(ring_0(finite_adele_ring(ring_of_integers k))))
          (c,(ring_0(finite_adele_ring(ring_of_integers k))))
          (d,(ring_1(finite_adele_ring(ring_of_integers k))))`,
  SIMP_TAC[CART_EQ; arch_gl_embedding; LAMBDA_BETA; DIMINDEX_2; FORALL_2;
           ARITH; RING_MAT2_COMPONENT]);;

let RSZC_LAMBDA_APPLY_MAT2 = prove
 (`!(a:S->D) b c d e.
        (lambda i j. ((ring_mat2 a b c d)$i$j) e):D^2^2 =
        ring_mat2 (a e) (b e) (c e) (d e)`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
           RING_MAT2_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* Members of class spaces (by unfolding; the pins of the box are            *)
(* RSWA_PINS_BOX of FLT/cbd_rs_whittaker.ml), and the laws of the            *)
(* Whittaker function and RS_MEMBER_SPHERICAL in a form that is applied      *)
(* through the membership.                                                   *)
(* ------------------------------------------------------------------------- *)

let RSZC_MEMBER_BASIC = prove
 (`!(k:A ring) s0 xc U s chis tb f.
     f IN cbd_class_space k s0 xc U s chis tb
     ==> (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k))) ==> f
       gx = Cx(&0)) /\
         continuous_map ((general_linear_topology (adele_ring k)
          (adele_topology k)),euclidean) f /\
         (!gx y. gx IN group_carrier(general_linear_group(adele_ring k)) /\ y
          IN U ==> f((ring_matrix_mul (adele_ring k) (gx) (y))) = f gx)`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_class_space; IN_ELIM_THM; RSWA_PINS_BOX;
              isotypic_cusp_form_at; adelic_cusp_form] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let RSZC_W_UNIPOTENT = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f x
   (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2).
        f IN cbd_class_space k s0 xc U s chis tb
        ==> number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
          hecke_character k xc /\
            cbd_level k s U /\ x IN ring_carrier (adele_ring k) /\ gx IN
          group_carrier(general_linear_group(adele_ring k))
            ==> cbd_whittaker k (f) ((ring_matrix_mul (adele_ring k)
          ((ring_mat2 (ring_1(adele_ring k)) (x) (ring_0(adele_ring k))
          (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) (gx))) =
                standard_adelic_character k x * cbd_whittaker k (f) (gx)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC_ALL RS_WHITTAKER_UNIPOTENT) THEN
  ASM_REWRITE_TAC[]);;

let RSZC_W_CENTRE = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f u
   (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2).
        f IN cbd_class_space k s0 xc U s chis tb
        ==> number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
          hecke_character k xc /\
            cbd_level k s U /\ ring_unit (adele_ring k) u /\ gx IN
          group_carrier(general_linear_group(adele_ring k))
            ==> cbd_whittaker k (f) ((ring_matrix_mul (adele_ring k)
          ((ring_mat2 (u) (ring_0(adele_ring k)) (ring_0(adele_ring k))
          (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) (gx))) = xc u * cbd_whittaker k (f) (gx)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC_ALL RS_WHITTAKER_CENTRE) THEN
  ASM_REWRITE_TAC[]);;

let RSZC_W_INVARIANT = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f
   (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2)
   (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2).
        f IN cbd_class_space k s0 xc U s chis tb
        ==> number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
          hecke_character k xc /\
            cbd_level k s U /\ gx IN
          group_carrier(general_linear_group(adele_ring k)) /\ y IN U
            ==> cbd_whittaker k (f) ((ring_matrix_mul (adele_ring k) (gx) (y)))
          = cbd_whittaker k (f) (gx)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC_ALL RS_WHITTAKER_INVARIANT) THEN
  ASM_REWRITE_TAC[]);;

let RSZC_MEMBER_SPHERICAL = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b chi ac f
   (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2) y.
        f IN cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac)
        ==> number_field k /\ real_infinite_places k = {} /\
          is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k s U /\
            cbd_table_spherical k (cbd_ktypes k) ((N,a,b),chi,ac) /\
            gx IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          group_carrier(general_linear_group(infinite_adele_ring k)) /\
            (!e. e IN complex_embeddings k
                 ==> complex_row_isometry
                      ((lambda i j. (y$i$j) e):complex^2^2))
            ==> f((ring_matrix_mul (adele_ring k) (gx) (arch_gl_embedding k
          y))) = f gx`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC_ALL RS_MEMBER_SPHERICAL) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Whittaker function of a spherical member is right invariant under     *)
(* the unitary elements at infinity, and under the elements of the maximal   *)
(* compact subgroup that are 1 modulo d when the level contains the          *)
(* principal congruence subgroup of d (finite part: the level; infinite      *)
(* part: unitary).                                                           *)
(* ------------------------------------------------------------------------- *)

let RSZC_WHITTAKER_ARCH = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b chi ac f
   (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2) y.
        f IN cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac)
        ==> number_field k /\ real_infinite_places k = {} /\
          is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k s U /\
            cbd_table_spherical k (cbd_ktypes k) ((N,a,b),chi,ac) /\
            gx IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          group_carrier(general_linear_group(infinite_adele_ring k)) /\
            (arch_gl_embedding k
          y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
          k)) /\
            (!e. e IN complex_embeddings k
                 ==> complex_row_isometry
                      ((lambda i j. (y$i$j) e):complex^2^2))
            ==> cbd_whittaker k (f) ((ring_matrix_mul (adele_ring k) (gx)
          (arch_gl_embedding k y))) = cbd_whittaker k (f) (gx)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "f") THEN RSZC_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex`;
     `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2`;
    `(arch_gl_embedding (k:A ring)
      (y:((A->complex)->complex)^2^2)):(((A->complex)->complex)#((A->bool)->
      (num->A->bool)#(num->A->bool)->bool))^2^2`] RS_WHITTAKER_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC
    `gz:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2` THEN COND_CASES_TAC THENL
   [USE_THEN "f" (fun th ->
      MATCH_MP_TAC(MATCH_MP RSZC_MEMBER_SPHERICAL th)) THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "f" (MP_TAC o SPEC
      `gz:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` o CONJUNCT1 o
      MATCH_MP RSZC_MEMBER_BASIC) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let RSZC_WHITTAKER_STABILIZER = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b chi ac f d
   (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2)
    (w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) w12 w21 w22.
        f IN cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac)
        ==> number_field k /\ real_infinite_places k = {} /\
          is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k s U /\
            cbd_table_spherical k (cbd_ktypes k) ((N,a,b),chi,ac) /\
            {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
          adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1 <=
          i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
          integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
          (finite_adele_ring(ring_of_integers k)) (if i = j then
          (ring_1(finite_adele_ring(ring_of_integers k))) else
          (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET U /\ gx IN
          group_carrier(general_linear_group(adele_ring k)) /\
            ring_mat2 w11 w12 w21 w22 IN adelic_maximal_compact k /\
            (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND w11 =
          ring_add (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)) /\ (?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ SND w12 = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_0(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)) /\
            (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND w21 =
          ring_add (finite_adele_ring(ring_of_integers k))
          (ring_0(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)) /\ (?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ SND w22 = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z))
            ==> cbd_whittaker k (f) ((ring_matrix_mul (adele_ring k) (gx)
          (ring_mat2 w11 w12 w21 w22))) = cbd_whittaker k (f) (gx)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "f") THEN RSZC_ASSUME_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ADELIC_MAXIMAL_COMPACT_MAT2_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] IN_ADELE_RING_CARRIER))
   [`w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_sub (adele_ring (k:A ring)) (ring_mul (adele_ring k)
      (w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) w22) (ring_mul (adele_ring k) w12 w21)`]
   RING_UNIT_ADELE_RING) THEN
  ASM_REWRITE_TAC[ADELE_RING_PROJECTIONS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_mat2 ((ring_1(infinite_adele_ring (k:A
     ring))),SND(w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))) ((ring_0(infinite_adele_ring
     k)),SND(w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))) ((ring_0(infinite_adele_ring
     k)),SND(w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))) ((ring_1(infinite_adele_ring
     k)),SND(w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring k))
     /\ (arch_gl_embedding k (ring_mat2
     (FST(w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)))
     (FST(w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)))
     (FST(w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)))
     (FST(w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))):((A->complex)->complex)^2^2):(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RSZC_ARCH_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
                IN_ADELE_RING_CARRIER; RING_UNIT_ADELE_RING;
                ADELE_RING_PROJECTIONS; FST; SND] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2
     (w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) w12 w21 w22 =
    (ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
      ((ring_1(infinite_adele_ring
      k)),SND(w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))) ((ring_0(infinite_adele_ring
      k)),SND(w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))) ((ring_0(infinite_adele_ring
      k)),SND(w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))) ((ring_1(infinite_adele_ring
      k)),SND(w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2)) ((arch_gl_embedding k (ring_mat2
      (FST(w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))
      (FST(w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))
      (FST(w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))
      (FST(w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))):((A->complex)->complex)^2^2):(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RSZC_ARCH_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; IN_ADELE_RING_CARRIER; FST; SND;
                 RING_0; RING_1] THEN
    REWRITE_TAC[RING_MAT2_EQ; ADELICGL2_PAIR_EQ; ADELE_RING_PROJECTIONS;
                FST; SND] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 ((ring_1(infinite_adele_ring (k:A
    ring))),SND(w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))) ((ring_0(infinite_adele_ring
    k)),SND(w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))) ((ring_0(infinite_adele_ring
    k)),SND(w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))) ((ring_1(infinite_adele_ring
    k)),SND(w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2) IN U` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_ELIM_THM; finite_adelic_gl_subgroup; adelic_level_zero;
                DIMINDEX_2; FORALL_1_2_2; RING_MAT2_COMPONENT;
                MATRIX_LAMBDA_SND_RING_MAT2; FST; SND; ARITH_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2
    (FST(w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool)))
    (FST(w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool)))
    (FST(w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool)))
    (FST(w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))):((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(adele_ring (k:A ring))`;
     `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2`; `(ring_mat2 ((ring_1(infinite_adele_ring (k:A
     ring))),SND(w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))) ((ring_0(infinite_adele_ring
     k)),SND(w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))) ((ring_0(infinite_adele_ring
     k)),SND(w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))) ((ring_1(infinite_adele_ring
     k)),SND(w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2)`; `(arch_gl_embedding (k:A ring) (ring_mat2
     (FST(w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)))
     (FST(w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)))
     (FST(w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)))
     (FST(w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))):((A->complex)->complex)^2^2):(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
   RSZC_GA_ASSOC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS `cbd_whittaker (k:A ring)
    (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2->complex) ((ring_matrix_mul (adele_ring k)
    (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2) ((ring_mat2 ((ring_1(infinite_adele_ring
    k)),SND(w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))) ((ring_0(infinite_adele_ring
    k)),SND(w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))) ((ring_0(infinite_adele_ring
    k)),SND(w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))) ((ring_1(infinite_adele_ring
    k)),SND(w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))))` THEN
  CONJ_TAC THENL
   [USE_THEN "f" (fun th ->
      MATCH_MP_TAC(MATCH_MP RSZC_WHITTAKER_ARCH th)) THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[RSZC_LAMBDA_APPLY_MAT2] THEN
    MATCH_MP_TAC RSZC_GA_MUL THEN ASM_REWRITE_TAC[];
    USE_THEN "f" (fun th ->
      MATCH_MP_TAC(MATCH_MP RSZC_W_INVARIANT th)) THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Ring identities for the decomposition (commutative rings; RING_TAC).      *)
(* m = [a b; c dv] with determinant inverse di, c = dm * z, e with inverse   *)
(* ei and e * dv = 1 + dm * z2.                                              *)
(* ------------------------------------------------------------------------- *)

let RSZC_UNIT_PAIR = prove
 (`!(r:B ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r x y = ring_1 r
        ==> ring_unit r x /\ ring_unit r y`,
  REWRITE_TAC[ring_unit] THEN MESON_TAC[RING_MUL_SYM]);;

let RSZC_RING_INVERSES = prove
 (`!(r:B ring) e ei dl di.
        e IN ring_carrier r /\ ei IN ring_carrier r /\
        dl IN ring_carrier r /\ di IN ring_carrier r /\
        ring_mul r e ei = ring_1 r /\ ring_mul r dl di = ring_1 r
        ==> ring_mul r (ring_mul r e dl) (ring_mul r ei di) = ring_1 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RSZC_RING_UNIT_MOD = prove
 (`!(r:B ring) a b c dv di dm z.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        dv IN ring_carrier r /\ di IN ring_carrier r /\
        dm IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r (ring_sub r (ring_mul r a dv) (ring_mul r b c)) di =
        ring_1 r /\
        c = ring_mul r dm z
        ==> ring_mul r (ring_mul r a di) dv =
            ring_add r (ring_1 r)
              (ring_mul r dm (ring_mul r (ring_mul r b z) di))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RSZC_RING_LIFTED = prove
 (`!(r:B ring) a b c dv di dm z e y.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        dv IN ring_carrier r /\ di IN ring_carrier r /\
        dm IN ring_carrier r /\ z IN ring_carrier r /\
        e IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r (ring_sub r (ring_mul r a dv) (ring_mul r b c)) di =
        ring_1 r /\
        c = ring_mul r dm z /\
        e = ring_add r (ring_mul r a di) (ring_mul r dm y)
        ==> ring_mul r e dv =
            ring_add r (ring_1 r)
              (ring_mul r dm
                (ring_add r (ring_mul r (ring_mul r b z) di)
                            (ring_mul r y dv)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RSZC_RING_CONG21 = prove
 (`!(r:B ring) e c dm z.
        e IN ring_carrier r /\ c IN ring_carrier r /\
        dm IN ring_carrier r /\ z IN ring_carrier r /\
        c = ring_mul r dm z
        ==> ring_mul r e c =
            ring_add r (ring_0 r) (ring_mul r dm (ring_mul r e z))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RSZC_RING_CONG12 = prove
 (`!(r:B ring) al b e dv dm z2.
        al IN ring_carrier r /\ b IN ring_carrier r /\ e IN ring_carrier r /\
        dv IN ring_carrier r /\ dm IN ring_carrier r /\
        z2 IN ring_carrier r /\
        ring_mul r e dv = ring_add r (ring_1 r) (ring_mul r dm z2)
        ==> ring_mul r al (ring_sub r b (ring_mul r b (ring_mul r e dv))) =
            ring_add r (ring_0 r)
              (ring_mul r dm
                (ring_neg r (ring_mul r (ring_mul r al b) z2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RSZC_RING_CONG11 = prove
 (`!(r:B ring) e ei a b c dv di dm z2.
        e IN ring_carrier r /\ ei IN ring_carrier r /\ a IN ring_carrier r /\
        b IN ring_carrier r /\ c IN ring_carrier r /\ dv IN ring_carrier r /\
        di IN ring_carrier r /\ dm IN ring_carrier r /\
        z2 IN ring_carrier r /\
        ring_mul r e ei = ring_1 r /\
        ring_mul r (ring_sub r (ring_mul r a dv) (ring_mul r b c)) di =
        ring_1 r /\
        ring_mul r e dv = ring_add r (ring_1 r) (ring_mul r dm z2)
        ==> ring_mul r (ring_mul r ei di)
              (ring_sub r a (ring_mul r b (ring_mul r e c))) =
            ring_add r (ring_1 r)
              (ring_mul r dm
                (ring_neg r
                  (ring_mul r (ring_mul r (ring_mul r ei di) a) z2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RSZC_RING_DET_ONE = prove
 (`!(r:B ring) s e ei a b c dv di.
        s subring_of r /\
        e IN ring_carrier r /\ ei IN ring_carrier r /\ a IN ring_carrier r /\
        b IN ring_carrier r /\ c IN ring_carrier r /\ dv IN ring_carrier r /\
        di IN ring_carrier r /\
        ring_mul r e ei = ring_1 r /\
        ring_mul r (ring_sub r (ring_mul r a dv) (ring_mul r b c)) di =
        ring_1 r
        ==> ring_unit (subring_generated r s)
             (ring_sub r
               (ring_mul r
                 (ring_mul r (ring_mul r ei di)
                   (ring_sub r a (ring_mul r b (ring_mul r e c))))
                 (ring_mul r e dv))
               (ring_mul r
                 (ring_mul r (ring_mul r ei di)
                   (ring_sub r b (ring_mul r b (ring_mul r e dv))))
                 (ring_mul r e c)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub r
      (ring_mul r
        (ring_mul r (ring_mul r ei di)
          (ring_sub r a (ring_mul r b (ring_mul r e c))))
        (ring_mul r e dv))
      (ring_mul r
        (ring_mul r (ring_mul r ei di)
          (ring_sub r b (ring_mul r b (ring_mul r e dv))))
        (ring_mul r e c)) = ring_1 (r:B ring)`
  SUBST1_TAC THENL
   [RING_TAC;
    MP_TAC(ISPEC `subring_generated (r:B ring) s` RING_UNIT_1) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]]);;

let RSZC_RING_FACTOR = prove
 (`!(r:B ring) ue ui ua uai ub v w.
        ue IN ring_carrier r /\ ui IN ring_carrier r /\
        ua IN ring_carrier r /\ uai IN ring_carrier r /\
        ub IN ring_carrier r /\ v IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r ue ui = ring_1 r /\ ring_mul r ua uai = ring_1 r
        ==> v =
            ring_add r
              (ring_mul r (ring_mul r ui (ring_mul r ua ue))
                 (ring_mul r uai (ring_sub r v (ring_mul r ub w))))
              (ring_mul r (ring_mul r (ring_mul r ub ue) ui) w)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RSZC_RING_BOTTOM = prove
 (`!(r:B ring) ue ui v.
        ue IN ring_carrier r /\ ui IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r ue ui = ring_1 r
        ==> v = ring_mul r ui (ring_mul r ue v)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RSZC_RING_DET = prove
 (`!(r:B ring) ue uai ub v11 v12 v21 v22.
        ue IN ring_carrier r /\ uai IN ring_carrier r /\
        ub IN ring_carrier r /\ v11 IN ring_carrier r /\
        v12 IN ring_carrier r /\ v21 IN ring_carrier r /\
        v22 IN ring_carrier r
        ==> ring_sub r
              (ring_mul r
                (ring_mul r uai
                  (ring_sub r v11 (ring_mul r ub (ring_mul r ue v21))))
                (ring_mul r ue v22))
              (ring_mul r
                (ring_mul r uai
                  (ring_sub r v12 (ring_mul r ub (ring_mul r ue v22))))
                (ring_mul r ue v21)) =
            ring_mul r (ring_mul r uai ue)
              (ring_sub r (ring_mul r v11 v22) (ring_mul r v12 v21))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The decomposition: an element v of the maximal compact subgroup whose     *)
(* lower left entry is 0 modulo d is n(x0) z(p) d(q) w (the upper triangular *)
(* matrix [p q, x0 p; 0, p] times w) with ideles p, q of norm 1 and w in the *)
(* maximal compact subgroup, w = 1 modulo d. The inverse modulo d of the     *)
(* lower right entry is lifted to a unit e of the integral finite adeles;    *)
(* p = (1,e^-1), q = (1,e * det * e), x0 = (0,v12 * e).                      *)
(* ------------------------------------------------------------------------- *)

let RSZC_STRUCTURE = prove
 (`!(k:A ring) d
   (v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool)) v12 v21 v22.
        number_field k /\ d IN (integral_finite_adeles(ring_of_integers k)) /\
        ring_mat2 v11 v12 v21 v22 IN adelic_maximal_compact k /\
        (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND v21 =
          ring_mul (finite_adele_ring(ring_of_integers k)) d z)
        ==> ?x0 p q w11 w12 w21 w22.
              x0 IN ring_carrier (adele_ring k) /\
              ring_unit (adele_ring k) p /\ ring_unit (adele_ring k) q /\
              idele_norm k p = &1 /\ idele_norm k q = &1 /\
              w11 IN ring_carrier (adele_ring k) /\ w12 IN ring_carrier
          (adele_ring k) /\
              w21 IN ring_carrier (adele_ring k) /\ w22 IN ring_carrier
          (adele_ring k) /\
              ring_mat2 w11 w12 w21 w22 IN adelic_maximal_compact k /\
              (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND w11
          = ring_add (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)) /\ (?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ SND w12 = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_0(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)) /\
              (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND w21
          = ring_add (finite_adele_ring(ring_of_integers k))
          (ring_0(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)) /\ (?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ SND w22 = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)) /\
              v11 = ring_add (adele_ring k) (ring_mul (adele_ring k) (ring_mul
          (adele_ring k) p q) w11)
                                  (ring_mul (adele_ring k) (ring_mul
          (adele_ring k) x0 p) w21) /\
              v12 = ring_add (adele_ring k) (ring_mul (adele_ring k) (ring_mul
          (adele_ring k) p q) w12)
                                  (ring_mul (adele_ring k) (ring_mul
          (adele_ring k) x0 p) w22) /\
              v21 = ring_mul (adele_ring k) p w21 /\ v22 = ring_mul (adele_ring
          k) p w22`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "v")
     (X_CHOOSE_THEN `z1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))))) THEN
  ASSUME_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBSET_CARRIER) THEN
  ASSUME_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  USE_THEN "v" (fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["vga"; "o11"; "o12"; "o21"; "o22"; "vdet"; "vfl"; "viso"]
          (CONJUNCTS(MATCH_MP ADELIC_MAXIMAL_COMPACT_MAT2_IMP th)))) THEN
  USE_THEN "vga" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] IN_ADELE_RING_CARRIER))
   [`v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  USE_THEN "vdet" (MP_TAC o
    GEN_REWRITE_RULE I [RING_UNIT_INTEGRAL_FINITE_ADELES_INVERSE]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `di:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
     `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
      (SND(v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))) (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `SND(v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))`;
    `ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_mul
      (finite_adele_ring(ring_of_integers k))
      (SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))) (z1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
                     (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   INTEGRAL_FINITE_ADELES_UNIT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; IN_SUBRING_MUL] THEN
    MATCH_MP_TAC RSZC_RING_UNIT_MOD THEN
    EXISTS_TAC
      `SND(v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))` THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      (X_CHOOSE_THEN `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "eu")
        (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))))] THEN
  USE_THEN "eu" (MP_TAC o
    GEN_REWRITE_RULE I [RING_UNIT_INTEGRAL_FINITE_ADELES_INVERSE]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
    (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool) e =
    (ring_1(finite_adele_ring(ring_of_integers k)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(finite_adele_ring(ring_of_integers (k:A ring)))`;
     `ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
     `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RING_MUL_SYM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z2. z2 IN (integral_finite_adeles(ring_of_integers (k:A ring))) /\
         ring_mul (finite_adele_ring(ring_of_integers k))
          (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
          (SND(v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))) =
         ring_add (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) d z2)`
  (X_CHOOSE_THEN `z2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
    STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `ring_add (finite_adele_ring(ring_of_integers (k:A ring)))
        (ring_mul (finite_adele_ring(ring_of_integers k)) (ring_mul
          (finite_adele_ring(ring_of_integers k))
          (SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool)))
          (z1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
                         (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
        (ring_mul (finite_adele_ring(ring_of_integers k))
          (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
          (SND(v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL];
      MATCH_MP_TAC RSZC_RING_LIFTED THEN
      MAP_EVERY EXISTS_TAC
        [`SND(v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))`;
        `SND(v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((ring_1(infinite_adele_ring (k:A
     ring))),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
     ring_carrier (adele_ring k) /\ ((ring_1(infinite_adele_ring
     k)),(ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN ring_carrier
     (adele_ring k) /\
    ((ring_1(infinite_adele_ring k)),ring_mul
      (finite_adele_ring(ring_of_integers k))
      (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (ring_sub
      (finite_adele_ring(ring_of_integers k)) (ring_mul
      (finite_adele_ring(ring_of_integers k))
      (SND(v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))
      (SND(v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))) (ring_mul (finite_adele_ring(ring_of_integers k))
      (SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))
      (SND(v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))))) IN ring_carrier (adele_ring k) /\
      ((ring_1(infinite_adele_ring k)),ring_mul
      (finite_adele_ring(ring_of_integers k))
      (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN ring_carrier
      (adele_ring k) /\
    ((ring_0(infinite_adele_ring
      k)),SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))) IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_ADELE_RING_CARRIER; FST; SND] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (k:A ring)) ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
     ((ring_1(infinite_adele_ring
     k)),(ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
     (ring_1(adele_ring k)) /\
    ring_mul (adele_ring k) ((ring_1(infinite_adele_ring k)),ring_mul
      (finite_adele_ring(ring_of_integers k))
      (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (ring_sub
      (finite_adele_ring(ring_of_integers k)) (ring_mul
      (finite_adele_ring(ring_of_integers k))
      (SND(v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))
      (SND(v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))) (ring_mul (finite_adele_ring(ring_of_integers k))
      (SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))
      (SND(v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))))) ((ring_1(infinite_adele_ring k)),ring_mul
      (finite_adele_ring(ring_of_integers k))
      (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) = (ring_1(adele_ring
      k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ADELICGL2_PAIR_EQ; ADELE_RING_PROJECTIONS; FST; SND] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1] THEN
    MATCH_MP_TAC RSZC_RING_INVERSES THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `((ring_1(infinite_adele_ring (k:A
    ring))),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
    `((ring_1(infinite_adele_ring (k:A
    ring))),(ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
    RSZC_UNIT_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `((ring_1(infinite_adele_ring (k:A
    ring))),ring_mul (finite_adele_ring(ring_of_integers k))
    (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (ring_sub
    (finite_adele_ring(ring_of_integers k)) (ring_mul
    (finite_adele_ring(ring_of_integers k))
    (SND(v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool)))
    (SND(v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool)))) (ring_mul (finite_adele_ring(ring_of_integers k))
    (SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool)))
    (SND(v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))))))`; `((ring_1(infinite_adele_ring (k:A ring))),ring_mul
    (finite_adele_ring(ring_of_integers k))
    (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
    (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`] RSZC_UNIT_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `idele_norm (k:A ring) ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) = &1 /\ idele_norm
     k ((ring_1(infinite_adele_ring
     k)),(ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) = &1 /\
    idele_norm k ((ring_1(infinite_adele_ring k)),ring_mul
      (finite_adele_ring(ring_of_integers k))
      (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (ring_sub
      (finite_adele_ring(ring_of_integers k)) (ring_mul
      (finite_adele_ring(ring_of_integers k))
      (SND(v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))
      (SND(v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))) (ring_mul (finite_adele_ring(ring_of_integers k))
      (SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))
      (SND(v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))))) = &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IDELE_NORM_INTEGRAL_UNITS THEN ASM_REWRITE_TAC[FST; SND];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC IDELE_NORM_INTEGRAL_UNITS THEN
    ASM_REWRITE_TAC[FST; SND; RING_UNIT_INTEGRAL_FINITE_ADELES_INVERSE] THENL
     [EXISTS_TAC `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
       ASM_REWRITE_TAC[];
      CONJ_TAC THENL
       [ASM_SIMP_TAC[IN_SUBRING_MUL];
        EXISTS_TAC `ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
          (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
          (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[IN_SUBRING_MUL];
          MATCH_MP_TAC RSZC_RING_INVERSES THEN ASM_SIMP_TAC[]]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
     (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
     (integral_finite_adeles(ring_of_integers k)) /\
    ring_mul (finite_adele_ring(ring_of_integers k))
      (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (SND(v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))) IN (integral_finite_adeles(ring_of_integers k)) /\
    ring_mul (finite_adele_ring(ring_of_integers k))
      (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (SND(v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))) IN (integral_finite_adeles(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mul (adele_ring (k:A ring)) ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))) IN ring_carrier (adele_ring k) /\ (ring_mul (adele_ring k)
     ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))) IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mul (adele_ring (k:A ring)) ((ring_1(infinite_adele_ring k)),ring_mul
     (finite_adele_ring(ring_of_integers k))
     (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) (ring_sub (adele_ring
     k)
     (v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) (ring_mul (adele_ring k) ((ring_0(infinite_adele_ring
     k)),SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))) (ring_mul (adele_ring k) ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))))) IN ring_carrier (adele_ring k) /\ (ring_mul (adele_ring k)
     ((ring_1(infinite_adele_ring k)),ring_mul
     (finite_adele_ring(ring_of_integers k))
     (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) (ring_sub (adele_ring
     k)
     (v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) (ring_mul (adele_ring k) ((ring_0(infinite_adele_ring
     k)),SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))) (ring_mul (adele_ring k) ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))))) IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(ring_mul (adele_ring (k:A ring)) ((ring_0(infinite_adele_ring
     k)),SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))) ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))`;
     `((ring_1(infinite_adele_ring (k:A
     ring))),(ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`; `(ring_mul
     (adele_ring (k:A ring)) ((ring_1(infinite_adele_ring k)),ring_mul
     (finite_adele_ring(ring_of_integers k))
     (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (ring_sub
     (finite_adele_ring(ring_of_integers k)) (ring_mul
     (finite_adele_ring(ring_of_integers k))
     (SND(v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)))
     (SND(v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)))) (ring_mul (finite_adele_ring(ring_of_integers k))
     (SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)))
     (SND(v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)))))) ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))`; `(ring_mul
     (adele_ring (k:A ring)) ((ring_1(infinite_adele_ring k)),ring_mul
     (finite_adele_ring(ring_of_integers k))
     (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) (ring_sub (adele_ring
     k)
     (v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) (ring_mul (adele_ring k) ((ring_0(infinite_adele_ring
     k)),SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))) (ring_mul (adele_ring k) ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))))))`; `(ring_mul (adele_ring (k:A ring))
     ((ring_1(infinite_adele_ring k)),ring_mul
     (finite_adele_ring(ring_of_integers k))
     (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) (ring_sub (adele_ring
     k)
     (v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) (ring_mul (adele_ring k) ((ring_0(infinite_adele_ring
     k)),SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))) (ring_mul (adele_ring k) ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))))))`; `(ring_mul (adele_ring (k:A ring))
     ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))`; `(ring_mul (adele_ring (k:A ring)) ((ring_1(infinite_adele_ring
     k)),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[IDELE_NORM_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_ADELIC_MAXIMAL_COMPACT_MAT2 THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`(adele_ring (k:A ring))`; `((ring_1(infinite_adele_ring (k:A
         ring))),(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
         `((ring_1(infinite_adele_ring (k:A ring))),ring_mul
         (finite_adele_ring(ring_of_integers k))
         (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
         (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
         `((ring_0(infinite_adele_ring (k:A
         ring))),SND(v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)))`;
        `v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`;
          `v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`;
          `v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`;
          `v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`]
       RSZC_RING_DET) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_MUL];
      REWRITE_TAC[ADELE_RING_PROJECTIONS; FST; SND] THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_SUB; IN_SUBRING_ADD;
                   IN_SUBRING_1];
      REWRITE_TAC[ADELE_RING_PROJECTIONS; FST; SND] THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_SUB; IN_SUBRING_ADD;
                   IN_SUBRING_1];
      REWRITE_TAC[ADELE_RING_PROJECTIONS; FST; SND] THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_SUB; IN_SUBRING_ADD;
                   IN_SUBRING_1];
      REWRITE_TAC[ADELE_RING_PROJECTIONS; FST; SND] THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_SUB; IN_SUBRING_ADD;
                   IN_SUBRING_1];
      REWRITE_TAC[ADELE_RING_PROJECTIONS; FST; SND] THEN
      MATCH_MP_TAC RSZC_RING_DET_ONE THEN ASM_SIMP_TAC[];
      REWRITE_TAC[ADELE_RING_PROJECTIONS; FST; SND] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL;
                   RING_SUB; RING_0; RING_1] THEN
      TRY(USE_THEN "viso" ACCEPT_TAC)];
    REWRITE_TAC[ADELE_RING_PROJECTIONS; FST; SND] THEN
    EXISTS_TAC
     `ring_neg (finite_adele_ring(ring_of_integers (k:A ring)))
        (ring_mul (finite_adele_ring(ring_of_integers k))
          (ring_mul (finite_adele_ring(ring_of_integers k)) (ring_mul
          (finite_adele_ring(ring_of_integers k))
          (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
          (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
                           (SND(v11:((A->complex)->complex)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))))
          (z2:(A->bool)->(num->A->bool)#(num->A->bool)->
          bool))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_MUL];
      MATCH_MP_TAC RSZC_RING_CONG11 THEN EXISTS_TAC
        `SND(v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))` THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[ADELE_RING_PROJECTIONS; FST; SND] THEN
    EXISTS_TAC
     `ring_neg (finite_adele_ring(ring_of_integers (k:A ring)))
        (ring_mul (finite_adele_ring(ring_of_integers k))
          (ring_mul (finite_adele_ring(ring_of_integers k)) (ring_mul
          (finite_adele_ring(ring_of_integers k))
          (ei:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
          (di:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
                           (SND(v12:((A->complex)->complex)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))))
          (z2:(A->bool)->(num->A->bool)#(num->A->bool)->
          bool))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_MUL];
      MATCH_MP_TAC RSZC_RING_CONG12 THEN ASM_SIMP_TAC[RING_MUL]];
    REWRITE_TAC[ADELE_RING_PROJECTIONS; FST; SND] THEN
    EXISTS_TAC `ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
      (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (z1:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_MUL];
      MATCH_MP_TAC RSZC_RING_CONG21 THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[ADELE_RING_PROJECTIONS; FST; SND] THEN
    EXISTS_TAC `z2:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      ASM_REWRITE_TAC[];
    MATCH_MP_TAC RSZC_RING_FACTOR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RSZC_RING_FACTOR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RSZC_RING_BOTTOM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RSZC_RING_BOTTOM THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tensor (c,d,0,1) at the row (0,u) v: it vanishes when the lower left  *)
(* entry of v is not 0 modulo d (v in the maximal compact subgroup), and at  *)
(* (0,y) it is the Gaussian of y times the indicator of 1 + d * OHAT.        *)
(* ------------------------------------------------------------------------- *)

let RSZC_RING_OFF = prove
 (`!(r:B ring) uf c dv dm z1 z2.
        uf IN ring_carrier r /\ c IN ring_carrier r /\ dv IN ring_carrier r /\
        dm IN ring_carrier r /\ z1 IN ring_carrier r /\
        z2 IN ring_carrier r /\
        ring_mul r uf c = ring_add r (ring_0 r) (ring_mul r dm z1) /\
        ring_mul r uf dv = ring_add r (ring_1 r) (ring_mul r dm z2)
        ==> c = ring_mul r dm
                  (ring_sub r (ring_mul r z1 dv) (ring_mul r z2 c))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RSZC_OFF_ALG = prove
 (`!(k:A ring) d uf m21 m22.
        d IN ring_carrier (finite_adele_ring(ring_of_integers k)) /\ uf IN
          ring_carrier (finite_adele_ring(ring_of_integers k)) /\
        m21 IN (integral_finite_adeles(ring_of_integers k)) /\ m22 IN
          (integral_finite_adeles(ring_of_integers k)) /\
        (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\
             ring_mul (finite_adele_ring(ring_of_integers k)) uf m21 =
             ring_add (finite_adele_ring(ring_of_integers k))
          (ring_0(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) d z)) /\
        (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\
             ring_mul (finite_adele_ring(ring_of_integers k)) uf m22 =
             ring_add (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) d z))
        ==> ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ m21 =
          ring_mul (finite_adele_ring(ring_of_integers k)) d z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN
       `z1:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN
          `z2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
          STRIP_ASSUME_TAC)))))) THEN
  ASSUME_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBSET_CARRIER) THEN
  ASSUME_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  EXISTS_TAC
   `ring_sub (finite_adele_ring(ring_of_integers (k:A ring))) (ring_mul
     (finite_adele_ring(ring_of_integers k))
     (z1:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (m22:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
                    (ring_mul (finite_adele_ring(ring_of_integers k))
          (z2:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
          (m21:(A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL];
    MATCH_MP_TAC RSZC_RING_OFF THEN EXISTS_TAC
      `uf:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_SIMP_TAC[]]);;

let RSZC_TENSOR_OFF = prove
 (`!(k:A ring) c d
   (v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool)) v12 v21 v22 u.
        ring_mat2 v11 v12 v21 v22 IN adelic_maximal_compact k /\ d IN
          (integral_finite_adeles(ring_of_integers k)) /\
        u IN ring_carrier (adele_ring k) /\
        ~(?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND v21 =
          ring_mul (finite_adele_ring(ring_of_integers k)) d z)
        ==> cbd_rs_tensor k c d (ring_0(finite_adele_ring(ring_of_integers k)))
          (ring_1(finite_adele_ring(ring_of_integers k)))
              (ring_mul (adele_ring k) (u) ((ring_mat2 v11 v12 v21
          v22)$2$1),ring_mul (adele_ring k) (u) ((ring_mat2 v11 v12 v21
          v22)$2$2)) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)`] IN_ADELE_RING_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ADELIC_MAXIMAL_COMPACT_MAT2_IMP) THEN
  SUBGOAL_THEN `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier (finite_adele_ring(ring_of_integers (k:A ring)))` ASSUME_TAC
    THENL
   [ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBSET_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[cbd_rs_tensor; RING_MAT2_COMPONENT; FST; SND;
              ADELE_RING_PROJECTIONS] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
     `SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))`;
     `SND(v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))`;
    `SND(v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))`] RSZC_OFF_ALG) THEN
  ASM_REWRITE_TAC[]);;

let RSZC_TENSOR_ZERO_ROW = prove
 (`!(k:A ring) c d
   (y:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool)).
        number_field k /\ d IN (integral_finite_adeles(ring_of_integers k))
        ==> cbd_rs_tensor k c d (ring_0(finite_adele_ring(ring_of_integers k)))
          (ring_1(finite_adele_ring(ring_of_integers k))) ((ring_0(adele_ring
          k)),y) =
            Cx(exp(--(c) * sum (complex_embeddings k) (\e. norm(FST(y) e) pow
          2))) *
            (if ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\
                    SND y = ring_add (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) d z)
             then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier (finite_adele_ring(ring_of_integers (k:A ring)))` ASSUME_TAC
    THENL
   [ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBSET_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[cbd_rs_tensor; FST; SND] THEN
  SUBGOAL_THEN
   `sum (complex_embeddings (k:A ring))
        (\e. norm(FST((ring_0(adele_ring k))) e) pow 2) = &0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_0 THEN
    SIMP_TAC[ADELE_RING_FST_COMPONENTS; COMPLEX_NORM_0] THEN
    REPEAT STRIP_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN (integral_finite_adeles(ring_of_integers (k:A ring))) /\
        SND((ring_0(adele_ring k))) = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_0(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) d z)`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXISTS_TAC `(ring_0(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
     REWRITE_TAC[ADELE_RING_PROJECTIONS] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_0; IN_SUBRING_0;
                 INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_EXP_0; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The integrand at a point v = [p q, x p; 0, p] w: the matrix identity      *)
(* z(u) d(t) v = n(t x) z(p u) d(q t) w, the row identity for the tensor,    *)
(* the Whittaker function at such a point, and the complex arithmetic.       *)
(* ------------------------------------------------------------------------- *)

let RSZC_MAT2_FACTOR = prove
 (`!(r:B ring) u t x p q w11 w12 w21 w22.
        u IN ring_carrier r /\ t IN ring_carrier r /\ x IN ring_carrier r /\
        p IN ring_carrier r /\ q IN ring_carrier r /\
        w11 IN ring_carrier r /\ w12 IN ring_carrier r /\
        w21 IN ring_carrier r /\ w22 IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_matrix_mul r
                (ring_mat2 u (ring_0 r) (ring_0 r) u)
                (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r)))
              (ring_mat2
                (ring_add r (ring_mul r (ring_mul r p q) w11)
                            (ring_mul r (ring_mul r x p) w21))
                (ring_add r (ring_mul r (ring_mul r p q) w12)
                            (ring_mul r (ring_mul r x p) w22))
                (ring_mul r p w21) (ring_mul r p w22)) =
            ring_matrix_mul r
              (ring_matrix_mul r
                (ring_mat2 (ring_1 r) (ring_mul r t x) (ring_0 r) (ring_1 r))
                (ring_matrix_mul r
                  (ring_mat2 (ring_mul r p u) (ring_0 r) (ring_0 r)
                             (ring_mul r p u))
                  (ring_mat2 (ring_mul r q t) (ring_0 r) (ring_0 r)
                             (ring_1 r))))
              (ring_mat2 w11 w12 w21 w22)`,
  REPEAT STRIP_TAC THEN
  RSZC_ASM_SIMP_TAC 12
   [RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let RSZC_RING_ROW = prove
 (`!(r:B ring) u p w a.
        u IN ring_carrier r /\ p IN ring_carrier r /\ w IN ring_carrier r /\
        a IN ring_carrier r
        ==> ring_mul r u (ring_mul r p w) =
            ring_add r (ring_mul r (ring_0 r) a)
                       (ring_mul r (ring_mul r p u) w)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RSZC_COMPLEX_ALG = prove
 (`!ps a b w1 w2 gs i n1 n2.
        ps * cnj ps = Cx(&1)
        ==> (ps * (a * w1)) * cnj(ps * (b * w2)) * (gs * i) * (n1 * n2) =
            (a * cnj b * gs * i * n1) * (w1 * cnj w2 * n2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CNJ_MUL] THEN CONV_TAC COMPLEX_RING);;

let RSZC_WHITTAKER_POINT = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b chi ac f d x0 p q u t
    (w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) w12 w21 w22.
        f IN cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac)
        ==> number_field k /\ real_infinite_places k = {} /\
          is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k s U /\
            cbd_table_spherical k (cbd_ktypes k) ((N,a,b),chi,ac) /\
            {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
          adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1 <=
          i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
          integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
          (finite_adele_ring(ring_of_integers k)) (if i = j then
          (ring_1(finite_adele_ring(ring_of_integers k))) else
          (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET U /\
            x0 IN ring_carrier (adele_ring k) /\ ring_unit (adele_ring k) p /\
          ring_unit (adele_ring k) q /\
            ring_unit (adele_ring k) u /\ ring_unit (adele_ring k) t /\
            ring_mat2 w11 w12 w21 w22 IN adelic_maximal_compact k /\
            (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND w11 =
          ring_add (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)) /\ (?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ SND w12 = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_0(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)) /\
            (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND w21 =
          ring_add (finite_adele_ring(ring_of_integers k))
          (ring_0(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)) /\ (?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ SND w22 = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z))
            ==> cbd_whittaker k (f) ((ring_matrix_mul (adele_ring k)
          ((ring_matrix_mul (adele_ring k) ((ring_mat2 (ring_1(adele_ring k))
          ((ring_mul (adele_ring k) (t) (x0))) (ring_0(adele_ring k))
          (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) ((ring_matrix_mul (adele_ring k) ((ring_mat2
          ((ring_mul (adele_ring k) (p) (u))) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) ((ring_mul (adele_ring k) (p)
          (u))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)) ((ring_mat2 ((ring_mul (adele_ring k) (q)
          (t))) (ring_0(adele_ring k)) (ring_0(adele_ring k))
          (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)))))) (ring_mat2 w11 w12 w21 w22))) =
                standard_adelic_character k (ring_mul (adele_ring k) (t) (x0))
          *
                (xc (ring_mul (adele_ring k) (p) (u)) * cbd_whittaker k (f)
          ((ring_mat2 ((ring_mul (adele_ring k) (q) (t))) (ring_0(adele_ring
          k)) (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "f") THEN RSZC_ASSUME_TAC THEN
  SUBGOAL_THEN
   `(p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) IN ring_carrier (adele_ring (k:A ring)) /\
     (q:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) IN ring_carrier (adele_ring k) /\
    (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) IN ring_carrier (adele_ring k) /\
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (ring_mul (adele_ring k) (p) (u)) /\
     ring_unit (adele_ring k) (ring_mul (adele_ring k) (q) (t)) /\
    (ring_mul (adele_ring k) (t) (x0)) IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(ring_mul (adele_ring (k:A ring))
     (p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))`; `(ring_mul (adele_ring (k:A ring))
     (q:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))
     (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))`;
    `(ring_mul (adele_ring (k:A ring))
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))
      (x0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)))`] RSZC_GA_TORUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2 (ring_1(adele_ring k))
     ((ring_mul (adele_ring k) (t) (x0))) (ring_0(adele_ring k))
     (ring_1(adele_ring
     k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) ((ring_matrix_mul (adele_ring k) ((ring_mat2 ((ring_mul
     (adele_ring k) (p) (u))) (ring_0(adele_ring k)) (ring_0(adele_ring k))
     ((ring_mul (adele_ring k) (p)
     (u))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)) ((ring_mat2 ((ring_mul (adele_ring k) (q) (t)))
     (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
     k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2))))) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSZC_GA_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cbd_whittaker (k:A ring)
     (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex) ((ring_matrix_mul (adele_ring k) ((ring_mat2
     (ring_1(adele_ring k)) ((ring_mul (adele_ring k) (t) (x0)))
     (ring_0(adele_ring k)) (ring_1(adele_ring
     k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) ((ring_matrix_mul (adele_ring k) ((ring_mat2 ((ring_mul
     (adele_ring k) (p) (u))) (ring_0(adele_ring k)) (ring_0(adele_ring k))
     ((ring_mul (adele_ring k) (p)
     (u))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)) ((ring_mat2 ((ring_mul (adele_ring k) (q) (t)))
     (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
     k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2))))))`
  THEN CONJ_TAC THENL
   [USE_THEN "f" (fun th ->
      MATCH_MP_TAC(MATCH_MP RSZC_WHITTAKER_STABILIZER th)) THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `standard_adelic_character (k:A ring) (ring_mul (adele_ring k) (t) (x0)) *
    cbd_whittaker k
      (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex) ((ring_matrix_mul (adele_ring k) ((ring_mat2
      ((ring_mul (adele_ring k) (p) (u))) (ring_0(adele_ring k))
      (ring_0(adele_ring k)) ((ring_mul (adele_ring k) (p)
      (u))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)) ((ring_mat2 ((ring_mul (adele_ring k) (q) (t)))
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2))))` THEN
  CONJ_TAC THENL
   [USE_THEN "f" (fun th ->
      MATCH_MP_TAC(MATCH_MP RSZC_W_UNIPOTENT th)) THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    AP_TERM_TAC THEN
    USE_THEN "f" (fun th ->
      MATCH_MP_TAC(MATCH_MP RSZC_W_CENTRE th)) THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integrand over E: for v in E there are ideles p, q with               *)
(* F(v,u,t) = A(p u) * B(q t) for all ideles u, t and all exponents x.       *)
(* ------------------------------------------------------------------------- *)

let RSZC_INTEGRAND_ON = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 sb Ub N1 a1 b1 ac1 N2 a2 b2 ac2 d c
    y1 y2
      (v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) v12 v21 v22.
        number_field k /\ real_infinite_places k = {} /\
          is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc1 /\ hecke_character k xc2 /\
        cbd_table_spherical k (cbd_ktypes k) ((N1,a1,b1),cbd_weight_type k
          (&0),ac1) /\
        cbd_table_spherical k (cbd_ktypes k) ((N2,a2,b2),cbd_weight_type k
          (&0),ac2) /\
        cbd_level k sb Ub /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\ d IN
          (integral_finite_adeles(ring_of_integers k)) /\
          {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
          adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1 <=
          i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
          integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
          (finite_adele_ring(ring_of_integers k)) (if i = j then
          (ring_1(finite_adele_ring(ring_of_integers k))) else
          (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET Ub /\ &0 < c
          /\
        y1 IN cbd_class_space k s0 xc1 Ub sb (cbd_ktypes k)
          ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\
        y2 IN cbd_class_space k s0 xc2 Ub sb (cbd_ktypes k)
          ((N2,a2,b2),cbd_weight_type k (&0),ac2) /\
        ring_mat2 v11 v12 v21 v22 IN adelic_maximal_compact k /\
        (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND v21 =
          ring_mul (finite_adele_ring(ring_of_integers k)) d z)
        ==> ?p q. ring_unit (adele_ring k) p /\ ring_unit (adele_ring k) q /\
                  !u t x. ring_unit (adele_ring k) u /\ ring_unit (adele_ring
          k) t
                          ==> (cbd_whittaker k (y1) ((ring_matrix_mul
          (adele_ring k) ((ring_matrix_mul (adele_ring k) ((ring_mat2 (u)
          (ring_0(adele_ring k)) (ring_0(adele_ring k))
          (u):(((A->complex)->complex)#((A->bool)->(num->A->
          bool)#(num->A->bool)->bool))^2^2)) ((ring_mat2 (t) (ring_0(adele_ring
          k)) (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->
          bool)#(num->A->bool)->bool))^2^2)))) (ring_mat2 v11 v12 v21 v22))) *
          cnj(cbd_whittaker k (y2) ((ring_matrix_mul (adele_ring k)
          ((ring_matrix_mul (adele_ring k) ((ring_mat2 (u) (ring_0(adele_ring
          k)) (ring_0(adele_ring k))
          (u):(((A->complex)->complex)#((A->bool)->(num->A->
          bool)#(num->A->bool)->bool))^2^2)) ((ring_mat2 (t) (ring_0(adele_ring
          k)) (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->
          bool)#(num->A->bool)->bool))^2^2)))) (ring_mat2 v11 v12 v21 v22)))) *
          cbd_rs_tensor k (c) (d) (ring_0(finite_adele_ring(ring_of_integers
          k))) (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (adele_ring k) (u) ((ring_mat2 v11 v12 v21 v22)$2$1),ring_mul
          (adele_ring k) (u) ((ring_mat2 v11 v12 v21 v22)$2$2)) * Cx(idele_norm
          k (u) rpow (&2 * (x) - &2) * idele_norm k (t) rpow ((x) - &2))) =
                              ((xc1 (ring_mul (adele_ring k) (p) (u)) * cnj(xc2
          (ring_mul (adele_ring k) (p) (u))) * Cx(exp(--(c) * sum
          (complex_embeddings k) (\e. norm(FST((ring_mul (adele_ring k) (p)
          (u))) e) pow 2))) * (if ?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ SND((ring_mul
          (adele_ring k) (p) (u))) = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
          Cx(&0)) * Cx(idele_norm k ((ring_mul (adele_ring k) (p) (u))) rpow
          (&2 * (x) - &2))) * (cbd_whittaker k (y1) ((ring_mat2 ((ring_mul
          (adele_ring k) (q) (t))) (ring_0(adele_ring k)) (ring_0(adele_ring
          k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker k (y2)
          ((ring_mat2 ((ring_mul (adele_ring k) (q) (t))) (ring_0(adele_ring
          k)) (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm k ((ring_mul
          (adele_ring k) (q) (t))) rpow ((x) - &2))))`,
  REPEAT GEN_TAC THEN RSZC_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
     `v11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `v12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `v21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
    `v22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZC_STRUCTURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `x0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)` (X_CHOOSE_THEN
    `p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)`
   (X_CHOOSE_THEN
     `q:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)` (X_CHOOSE_THEN
     `w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`
    (X_CHOOSE_THEN
      `w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)` (X_CHOOSE_THEN
      `w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`
     (X_CHOOSE_THEN
       `w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)`
       (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))))))))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && is_var(lhs(concl th))))) THEN
  MAP_EVERY EXISTS_TAC
    [`p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)`;
    `q:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
    [`u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)`;
    `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)`; `x:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) IN ring_carrier (adele_ring (k:A ring)) /\
     (q:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) IN ring_carrier (adele_ring k) /\
    (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) IN ring_carrier (adele_ring k) /\
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mul (adele_ring (k:A ring)) (p) (u)) IN ring_carrier (adele_ring k)
     /\ (ring_mul (adele_ring k) (t) (x0)) IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_norm (k:A ring) (ring_mul (adele_ring k) (p) (u)) = idele_norm k u /\
    idele_norm k (ring_mul (adele_ring k) (q) (t)) = idele_norm k t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_MUL; REAL_MUL_LID]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(adele_ring (k:A ring))`;
     `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `x0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `q:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
    `w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
   RSZC_MAT2_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL
   [`alpha:real`; `beta:real`;
     `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
     `x0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `q:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
    `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
    `w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
   (MATCH_MP RSZC_WHITTAKER_POINT
     (ASSUME `y1 IN cbd_class_space (k:A ring) s0 xc1 Ub sb (cbd_ktypes k)
       ((N1,a1,b1),cbd_weight_type k (&0),ac1)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL
   [`alpha:real`; `beta:real`;
     `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
     `x0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
     `q:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)`;
    `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
    `w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
   (MATCH_MP RSZC_WHITTAKER_POINT
     (ASSUME `y2 IN cbd_class_space (k:A ring) s0 xc2 Ub sb (cbd_ktypes k)
       ((N2,a2,b2),cbd_weight_type k (&0),ac2)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN
   `cbd_rs_tensor (k:A ring) c d (ring_0(finite_adele_ring(ring_of_integers
     k))) (ring_1(finite_adele_ring(ring_of_integers k)))
      ((ring_mul (adele_ring k) (u) ((ring_mul (adele_ring k) (p)
        (w21)))),(ring_mul (adele_ring k) (u) ((ring_mul (adele_ring k) (p)
        (w22))))) =
    Cx(exp(--(c) * sum (complex_embeddings k) (\e. norm(FST((ring_mul
      (adele_ring k) (p) (u))) e) pow 2))) *
    (if ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\
            SND((ring_mul (adele_ring k) (p) (u))) =
            ring_add (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) d z)
     then Cx(&1) else Cx(&0))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`(adele_ring (k:A ring))`;
       `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)`;
       `p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)`;
       `w21:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)`;
       `w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)`]
     RSZC_RING_ROW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`(adele_ring (k:A ring))`;
       `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)`;
       `p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)`;
       `w22:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)`;
       `w12:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)`]
     RSZC_RING_ROW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:real`; `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `((ring_0(adele_ring (k:A ring))),(ring_mul (adele_ring k)
        (p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))
        (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))))`;
      `ring_mat2
        (w11:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)) w12 w21 w22`] RS_TENSOR_STABILIZER) THEN
    ASM_REWRITE_TAC[FST; SND; RING_MAT2_COMPONENT; FORALL_1_2_2; ARITH_EQ;
                    RING_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RSZC_TENSOR_ZERO_ROW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[CX_MUL] THEN
  MATCH_MP_TAC RSZC_COMPLEX_ALG THEN REWRITE_TAC[COMPLEX_MUL_CNJ] THEN
  ASM_SIMP_TAC[STANDARD_ADELIC_CHARACTER_NORM] THEN
  REWRITE_TAC[COMPLEX_POW_ONE]);;

(* ------------------------------------------------------------------------- *)
(* The set E of the elements of the maximal compact subgroup whose lower     *)
(* left entry is 0 modulo d: it is open in the maximal compact subgroup and  *)
(* contains the identity, so its Haar measure is finite and not 0.           *)
(* ------------------------------------------------------------------------- *)

let RSZC_E_OPEN = prove
 (`!(k:A ring) d.
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
        ==> open_in (subtopology (general_linear_topology (adele_ring k)
          (adele_topology k)) (adelic_maximal_compact k))
          {v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2 | v IN adelic_maximal_compact k /\ ?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ SND(v$2$1) = ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
  EXISTS_TAC
   `{v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2 | v IN topspace (general_linear_topology (adele_ring (k:A
     ring)) (adele_topology k)) /\
               (SND o
          (\m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2. m$2$1)) v IN
               {x | ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ x
          = ring_mul (finite_adele_ring(ring_of_integers k)) d z}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))` THEN
    ASM_SIMP_TAC[OPEN_IN_FINITE_ADELE_UNIT_MULTIPLES;
                 DEDEKIND_RING_OF_INTEGERS] THEN
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `adele_topology (k:A ring)`;
       `2`; `1`]
       (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2; ARITH];
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND]];
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC
      `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; o_THM;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC
      `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` o CONJUNCT1) THEN
    CONV_TAC TAUT]);;

let RSZC_E_MEASURE = prove
 (`!(k:A ring) d mK.
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
          /\ haar_measure (subgroup_generated (general_linear_group (adele_ring
          k)) (adelic_maximal_compact k)) (subtopology (general_linear_topology
          (adele_ring k) (adele_topology k)) (adelic_maximal_compact k)) mK
        ==> {v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2 | v IN adelic_maximal_compact k /\ ?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ SND(v$2$1) = ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z} IN measure_finite mK
          /\ ~(measure_null mK
          {v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2 | v IN adelic_maximal_compact k /\ ?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ SND(v$2$1) = ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `open_in (subtopology (general_linear_topology (adele_ring (k:A
    ring)) (adele_topology k)) (adelic_maximal_compact k))
    {v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2 | v IN adelic_maximal_compact k /\ ?z. z IN
    (integral_finite_adeles(ring_of_integers k)) /\ SND(v$2$1) = ring_mul
    (finite_adele_ring(ring_of_integers k)) (d) z}` ASSUME_TAC THENL
   [MATCH_MP_TAC RSZC_E_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `adelic_maximal_compact (k:A ring)` THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL] THEN
      ASM_SIMP_TAC[COMPACT_IN_ADELIC_MAXIMAL_COMPACT];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
    MAP_EVERY EXISTS_TAC [`(subgroup_generated (general_linear_group
      (adele_ring (k:A ring))) (adelic_maximal_compact k))`; `(subtopology
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
      (adelic_maximal_compact k))`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `ring_matrix_1 (adele_ring (k:A
      ring)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
      REWRITE_TAC[subgroup_of; GENERAL_LINEAR_GROUP] THEN SIMP_TAC[];
      EXISTS_TAC `(ring_0(finite_adele_ring(ring_of_integers (k:A ring))))`
        THEN
      REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT;
                  ADELE_RING_PROJECTIONS] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; IN_SUBRING_0;
                   INTEGRAL_FINITE_ADELES_SUBRING]]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem: Fubini over the maximal compact subgroup. Off E the          *)
(* sections vanish; over E they are translates of the section A(u) * B(t)    *)
(* by a pair of ideles, and mi x mi is invariant under translations.         *)
(* ------------------------------------------------------------------------- *)

let RS_ZETA_COMPACT_INTEGRAL = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 sb Ub N1 a1 b1 ac1 N2 a2 b2 ac2 d mK mi c.
   number_field k /\ real_infinite_places k = {} /\ is_slab_fundamental_domain
     k alpha beta s0 /\
   hecke_character k xc1 /\ hecke_character k xc2 /\
   cbd_table_spherical k (cbd_ktypes k) ((N1,a1,b1),cbd_weight_type k (&0),ac1)
     /\
   cbd_table_spherical k (cbd_ktypes k) ((N2,a2,b2),cbd_weight_type k (&0),ac2)
     /\
   cbd_level k sb Ub /\
   ring_unit (finite_adele_ring(ring_of_integers k)) d /\ (!P. prime_ideal
     (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> &0 <=
     finite_adele_valuation (ring_of_integers k) P d) /\ (!P. prime_ideal
     (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN sb) ==>
     finite_adele_valuation (ring_of_integers k) P d = &0) /\ (!P. P IN sb ==>
     &0 < finite_adele_valuation (ring_of_integers k) P (d)) /\
     {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN adelic_level_zero k
     (ring_carrier(ring_of_integers k)) /\ !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\
     j <= 2 ==> ?z. z IN integral_finite_adeles(ring_of_integers k) /\
     SND(y$i$j) = ring_add (finite_adele_ring(ring_of_integers k)) (if i = j
     then (ring_1(finite_adele_ring(ring_of_integers k))) else
     (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
     (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET Ub /\
   haar_measure (subgroup_generated (general_linear_group (adele_ring k))
     (adelic_maximal_compact k)) (subtopology (general_linear_topology
     (adele_ring k) (adele_topology k)) (adelic_maximal_compact k)) mK /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\ &0 < c
   ==> ?kap. &0 < kap /\
        !y1 y2 x.
          y1 IN cbd_class_space k s0 xc1 Ub sb (cbd_ktypes k)
          ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\
          y2 IN cbd_class_space k s0 xc2 Ub sb (cbd_ktypes k)
          ((N2,a2,b2),cbd_weight_type k (&0),ac2) /\
          measure_integrable (prod_measure mK (prod_measure mi mi))
            (\(v,u,t). cbd_whittaker k (y1) ((ring_matrix_mul (adele_ring k)
          ((ring_matrix_mul (adele_ring k) ((ring_mat2 (u) (ring_0(adele_ring
          k)) (ring_0(adele_ring k))
          (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) ((ring_mat2 (t) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)))) (v))) * cnj(cbd_whittaker k (y2)
          ((ring_matrix_mul (adele_ring k) ((ring_matrix_mul (adele_ring k)
          ((ring_mat2 (u) (ring_0(adele_ring k)) (ring_0(adele_ring k))
          (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) ((ring_mat2 (t) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)))) (v)))) * cbd_rs_tensor k (c) (d)
          (ring_0(finite_adele_ring(ring_of_integers k)))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul (adele_ring
          k) (u) ((v)$2$1),ring_mul (adele_ring k) (u) ((v)$2$2)) *
          Cx(idele_norm k (u) rpow (&2 * (x) - &2) * idele_norm k (t) rpow ((x)
          - &2)))
          ==> measure_integrable (prod_measure mi mi)
                (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool)). (xc1 u * cnj(xc2 u) * Cx(exp(--(c) *
          sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if ?z. z
          IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
          Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) * (cbd_whittaker
          k (y1) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
          (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)) * cnj(cbd_whittaker k (y2) ((ring_mat2 (t)
          (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))) /\
              measure_integral (prod_measure mK (prod_measure mi mi))
                (\(v,u,t). cbd_whittaker k (y1) ((ring_matrix_mul (adele_ring
          k) ((ring_matrix_mul (adele_ring k) ((ring_mat2 (u)
          (ring_0(adele_ring k)) (ring_0(adele_ring k))
          (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)) ((ring_mat2 (t) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)))) (v))) * cnj(cbd_whittaker k (y2)
          ((ring_matrix_mul (adele_ring k) ((ring_matrix_mul (adele_ring k)
          ((ring_mat2 (u) (ring_0(adele_ring k)) (ring_0(adele_ring k))
          (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)) ((ring_mat2 (t) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)))) (v)))) * cbd_rs_tensor k (c) (d)
          (ring_0(finite_adele_ring(ring_of_integers k)))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul (adele_ring
          k) (u) ((v)$2$1),ring_mul (adele_ring k) (u) ((v)$2$2)) *
          Cx(idele_norm k (u) rpow (&2 * (x) - &2) * idele_norm k (t) rpow ((x)
          - &2))) =
              Cx kap *
              measure_integral (prod_measure mi mi)
                (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool)). (xc1 u * cnj(xc2 u) * Cx(exp(--(c) *
          sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if ?z. z
          IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
          Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) * (cbd_whittaker
          k (y1) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
          (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)) * cnj(cbd_whittaker k (y2) ((ring_mat2 (t)
          (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))))`,
  REPEAT GEN_TAC THEN RSZC_ASSUME_TAC THEN
  SUBGOAL_THEN `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    (integral_finite_adeles(ring_of_integers (k:A ring)))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_ADELE_VALUATION_NONNEG_INTEGRAL THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_UNIT_IN_CARRIER] THEN
    SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2. v IN measure_carrier
     (mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)measure_space) <=>
              v IN adelic_maximal_compact (k:A ring)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `haar_measure (subgroup_generated (general_linear_group
     (adele_ring (k:A ring))) (adelic_maximal_compact k)) (subtopology
     (general_linear_topology (adele_ring k) (adele_topology k))
     (adelic_maximal_compact k)) mK`) THEN
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool). u IN measure_carrier
     (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))measure_space) <=>
              ring_unit (adele_ring (k:A ring)) u`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `haar_measure (unit_group(adele_ring (k:A ring)))
     (idele_topology k) mi`) THEN
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `left_invariant_measure (prod_group (unit_group(adele_ring (k:A ring)))
     (unit_group(adele_ring k)))
      (prod_measure
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))measure_space) mi)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`(unit_group(adele_ring (k:A ring)))`; `(unit_group(adele_ring (k:A
       ring)))`; `idele_topology (k:A ring)`;
      `idele_topology (k:A ring)`;
        `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))measure_space`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))measure_space`] HAAR_MEASURE_PROD_GROUP) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY] THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  EXISTS_TAC `measure_value
    (mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)measure_space)
    {v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2 | v IN adelic_maximal_compact (k:A ring) /\ ?z. z IN
    (integral_finite_adeles(ring_of_integers k)) /\ SND(v$2$1) = ring_mul
    (finite_adele_ring(ring_of_integers k)) (d) z}` THEN
  MP_TAC(ISPECL [`k:A ring`;
    `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)measure_space`]
    RSZC_E_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "efin") (LABEL_TAC "enull")) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_LE; MEASURE_VALUE_POS] THEN
    REMOVE_THEN "enull" MP_TAC THEN ASM_REWRITE_TAC[measure_null] THEN
    DISCH_TAC THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
    [`y1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2->complex`;
    `y2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2->complex`; `x:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y1")
   (CONJUNCTS_THEN2 (LABEL_TAC "y2") (LABEL_TAC "int"))) THEN
  MP_TAC(ISPECL
   [`mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)measure_space`;
    `prod_measure
      (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space) mi`;
    `(\(v,u,t). cbd_whittaker (k:A ring) (y1) ((ring_matrix_mul (adele_ring k)
      ((ring_matrix_mul (adele_ring k) ((ring_mat2 (u) (ring_0(adele_ring k))
      (ring_0(adele_ring k))
      (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
      k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)))) (v))) * cnj(cbd_whittaker k (y2) ((ring_matrix_mul
      (adele_ring k) ((ring_matrix_mul (adele_ring k) ((ring_mat2 (u)
      (ring_0(adele_ring k)) (ring_0(adele_ring k))
      (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
      k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)))) (v)))) * cbd_rs_tensor k (c) (d)
      (ring_0(finite_adele_ring(ring_of_integers k)))
      (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul (adele_ring k)
      (u) ((v)$2$1),ring_mul (adele_ring k) (u) ((v)$2$2)) * Cx(idele_norm k
      (u) rpow (&2 * (x) - &2) * idele_norm k (t) rpow ((x) - &2)))`;
      `{v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2 | v IN adelic_maximal_compact (k:A ring) /\ ?z. z IN
      (integral_finite_adeles(ring_of_integers k)) /\ SND(v$2$1) = ring_mul
      (finite_adele_ring(ring_of_integers k)) (d) z}`;
    `(\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool)). (xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
      (complex_embeddings (k:A ring)) (\e. norm(FST(u) e) pow 2))) * (if ?z. z
      IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
      (finite_adele_ring(ring_of_integers k))
      (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
      (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else Cx(&0)) *
      Cx(idele_norm k (u) rpow (&2 * (x) - &2))) * (cbd_whittaker k (y1)
      ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
      (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) * cnj(cbd_whittaker k (y2) ((ring_mat2 (t)
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))))`]
      PROD_FUBINI_VECTOR_SECTIONS) THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_VEC_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC BINDER_CONV [FORALL_PAIR_THM] THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
      [`v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ne")
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    USE_THEN "ne" (MP_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:real`; `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
       `(v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)$1$1`;
       `(v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)$1$2`;
      `(v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)$2$1`;
        `(v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)$2$2`;
        `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`] RSZC_TENSOR_OFF) THEN
    REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  X_GEN_TAC
    `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2` THEN GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`(v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)$1$1`;
     `(v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)$1$2`;
     `(v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)$2$1`;
     `(v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)$2$2`]
   (RSZC_OWN 20 RSZC_INTEGRAND_ON)) THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)` (X_CHOOSE_THEN
    `q:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "pt"))))) THEN
  MP_TAC(ISPECL
   [`prod_group (unit_group(adele_ring (k:A ring))) (unit_group(adele_ring
     k))`;
    `prod_measure
      (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space) mi`;
    `(p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool),q:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))`;
    `(\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool)). (xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
      (complex_embeddings (k:A ring)) (\e. norm(FST(u) e) pow 2))) * (if ?z. z
      IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
      (finite_adele_ring(ring_of_integers k))
      (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
      (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else Cx(&0)) *
      Cx(idele_norm k (u) rpow (&2 * (x) - &2))) * (cbd_whittaker k (y1)
      ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
      (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) * cnj(cbd_whittaker k (y2) ((ring_mat2 (t)
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))))`]
      LEFT_INVARIANT_MEASURE_VECTOR_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS; UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`prod_measure
     (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))measure_space) mi`;
    `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)). (\(v,u,t). cbd_whittaker (k:A ring) (y1) ((ring_matrix_mul
      (adele_ring k) ((ring_matrix_mul (adele_ring k) ((ring_mat2 (u)
      (ring_0(adele_ring k)) (ring_0(adele_ring k))
      (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
      k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)))) (v))) * cnj(cbd_whittaker k (y2) ((ring_matrix_mul
      (adele_ring k) ((ring_matrix_mul (adele_ring k) ((ring_mat2 (u)
      (ring_0(adele_ring k)) (ring_0(adele_ring k))
      (u):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
      k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)))) (v)))) * cbd_rs_tensor k (c) (d)
      (ring_0(finite_adele_ring(ring_of_integers k)))
      (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul (adele_ring k)
      (u) ((v)$2$1),ring_mul (adele_ring k) (u) ((v)$2$2)) * Cx(idele_norm k
      (u) rpow (&2 * (x) - &2) * idele_norm k (t) rpow ((x) - &2))) (v,y)`;
    `\z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)).
        (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)). (xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
          (complex_embeddings (k:A ring)) (\e. norm(FST(u) e) pow 2))) * (if
          ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
          ring_add (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
          Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) * (cbd_whittaker
          k (y1) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
          (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) * cnj(cbd_whittaker k (y2) ((ring_mat2 (t)
          (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))))
          (group_mul (prod_group (unit_group(adele_ring k))
          (unit_group(adele_ring k))) (p,q) z)`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
      [`u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] THEN STRIP_TAC THEN
    REWRITE_TAC[PROD_GROUP; UNIT_GROUP] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    USE_THEN "pt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

the_interface := cbd_rs_compactintegral_saved_interface;;
type_invention_error := cbd_rs_compactintegral_saved_tie;;
