(* ========================================================================= *)
(* Vertical valuations of a two-chart model: they contain both charts, the   *)
(* units of the special fibre are units there, and the residue of a function *)
(* of the special fibre is algebraic over the residue field of the base.     *)
(*                                                                           *)
(* CHART_ALG_SUBSET_VALUATION: a valuation ring that contains the image of   *)
(* the base and j contains the chart algebra at j (the chart algebra is      *)
(* integral over it, a valuation ring is integrally closed).                 *)
(* VERTICAL_VALUATION_J, VERTICAL_VALUATION_CHARTS: a vertical valuation     *)
(* (FLT/mg_g6_defs.ml) contains jf and its inverse (the polynomial X         *)
(* has the unit coefficient 1), so it contains the chart algebras at jf and  *)
(* at 1/jf.                                                                  *)
(* VALUATION_UNIT_MOD_NONUNIT: a b + p c = 1 with p a nonunit makes a a      *)
(* unit of the valuation ring.                                               *)
(* VERTICAL_SPECIAL_SECTION_ALGEBRAIC: for a datum over the valuation ring w *)
(* of k (FLT/mg_lift_bundle1.ml) and a valuation ring vw over w that         *)
(* contains the first chart, with p among its nonunits: every function x of  *)
(* the special fibre is a root, modulo the nonunits of vw, of a polynomial   *)
(* over w with a unit coefficient (the residue map of vw kills p, so the     *)
(* residue of x is integral over w by LIFT_SPECIAL_SECTION_INTEGRAL; its     *)
(* monic relation over w is one over the residue field of w, so the residue  *)
(* is integral, hence algebraic, over that field).                           *)
(*                                                                           *)
(* The file needs FLT/mg_g6_dict_integral.ml and                             *)
(* FLT/mg_g6_dict_level.ml.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 5 theorems of this file are kept.    *)

let mg_g6_dict_vert_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_integral.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_dict_level.ml";;
type_invention_error := mg_g6_dict_vert_saved_tie;;

let mg_g6_dict_vert_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. A vertical valuation contains both charts.                     *)
(* ========================================================================= *)

let CHART_ALG_SUBSET_VALUATION = prove
 (`!r f (h:A->B) j v.
        ring_homomorphism (r,f) h /\ valuation_subring f v /\
        (!c. c IN ring_carrier r ==> h c IN v) /\ j IN v
        ==> !x. x IN ring_carrier(two_chart_chart_alg (r,f) h {j})
                ==> x IN v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
  EXISTS_TAC `f:B ring` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`; `v:B->bool`]
    TWO_CHART_CHART_ALG_INTEGRAL_OVER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[valuation_subring];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Section 2. Units modulo a nonunit.                                        *)
(* ========================================================================= *)

let VALUATION_UNIT_MOD_NONUNIT = prove
 (`!(k:A ring) w a b c pz.
        valuation_subring k w /\ a IN w /\ b IN w /\ c IN w /\
        pz IN valuation_nonunits k w /\
        ring_add k (ring_mul k a b) (ring_mul k pz c) = ring_1 k
        ==> ~(a = ring_0 k) /\ ring_inv k a IN w /\
            ~(a IN valuation_nonunits k w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  SUBGOAL_THEN `~((a:A) IN valuation_nonunits k w)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_1 (k:A ring) IN valuation_nonunits k w` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ring_1 (k:A ring)`)) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Section 3. The residue of a function of the special fibre is algebraic.   *)
(* ========================================================================= *)

let VERTICAL_SPECIAL_SECTION_ALGEBRAIC = prove
 (`!(k:A ring) w (fn:B ring) vw cst pu j jw a1 a2 a12 x x' y.
        valuation_subring k w /\ valuation_subring fn vw /\
        ring_homomorphism (k,fn) cst /\
        (!a. a IN w ==> cst a IN vw) /\
        (!a. a IN valuation_nonunits k w
             ==> cst a IN valuation_nonunits fn vw) /\
        lift_datum (subring_generated k w,fn) cst pu (j,jw) (a1,a2,a12) /\
        (!z. z IN a1 ==> z IN vw) /\
        cst pu IN valuation_nonunits fn vw /\
        x IN a1 /\ x' IN a2 /\ y IN a12 /\
        ring_sub fn x x' = ring_mul fn (cst pu) y
        ==> ?p. p IN ring_carrier(poly_ring k (:1)) /\
                (!i. coeff i p IN w) /\
                (?i. ~(coeff i p IN valuation_nonunits k w)) /\
                poly_extend (k,fn) cst (\i:1. x) p IN
                valuation_nonunits fn vw`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dat")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "X")))))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `fn:B ring`; `vw:B->bool`; `cst:A->B`]
    VALUATION_RESIDUE_FIELD_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `io:(A->bool)->(B->bool)`
    (CONJUNCTS_THEN2 (LABEL_TAC "fe") (LABEL_TAC "io"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `fn:B ring`; `vw:B->bool`; `cst:A->B`;
    `io:(A->bool)->(B->bool)`; `x:B`] VALUATION_RESIDUE_ALGEBRAIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC I [th]) THEN
  USE_THEN "fe" (fun th ->
    REWRITE_TAC[GSYM(MATCH_MP INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC th)]) THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated (k:A ring) w)
                  (valuation_nonunits k w) /\
    maximal_ideal (subring_generated (fn:B ring) vw)
                  (valuation_nonunits fn vw) /\
    ring_carrier (subring_generated (k:A ring) w) = w /\
    ring_carrier (subring_generated (fn:B ring) vw) = vw /\
    valuation_nonunits (fn:B ring) vw SUBSET vw`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_NONUNITS_MAXIMAL_IDEAL;
                 VALUATION_NONUNITS_CLAUSES] THEN
    CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_SMT_TAC[valuation_subring];
    ALL_TAC] THEN
  ABBREV_TAC `rw = subring_generated (k:A ring) w` THEN
  ABBREV_TAC `mw = valuation_nonunits (k:A ring) w` THEN
  ABBREV_TAC `rv = subring_generated (fn:B ring) vw` THEN
  ABBREV_TAC `mv = valuation_nonunits (fn:B ring) vw` THEN
  SUBGOAL_THEN `ring_ideal (rw:A ring) mw /\ ring_ideal (rv:B ring) mv`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rw:A ring,quotient_ring rw mw) (ring_coset rw mw) /\
    ring_homomorphism (rv:B ring,quotient_ring rv mv) (ring_coset rv mv)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  USE_THEN "dat" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [lift_datum] th) in
    ASSUME_TAC(el 1 ths) THEN ASSUME_TAC(el 5 ths)) THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated fn a1,quotient_ring (rv:B ring) mv)
     (ring_coset rv mv)`
  (LABEL_TAC "rh") THENL
   [SUBGOAL_THEN
     `ring_coset (rv:B ring) mv = ring_coset rv mv o (\x:B. x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `rv:B ring` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "rv" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (rv:B ring) mv (cst (pu:A)) = ring_0 (quotient_ring rv mv)`
  (LABEL_TAC "rp") THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    MP_TAC(ISPECL [`rv:B ring`; `mv:B->bool`; `(cst:A->B) pu`]
      RING_COSET_EQ_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rw:A ring`; `fn:B ring`; `cst:A->B`; `pu:A`; `j:B`; `jw:B`;
    `a1:B->bool`; `a2:B->bool`; `a12:B->bool`;
    `quotient_ring (rv:B ring) mv`; `ring_coset (rv:B ring) mv`;
    `x:B`; `x':B`; `y:B`] LIFT_SPECIAL_SECTION_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "int") THEN
  MP_TAC(ISPECL
   [`rw:A ring`; `quotient_ring (rv:B ring) mv`;
    `ring_coset (rv:B ring) mv o (cst:A->B)`;
    `ring_coset (rv:B ring) mv (x:B)`] INTEGRAL_ELEMENT_RELATION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `rv:B ring` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "rv" THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      USE_THEN "int" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `cf:num->A`
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rel")))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `ring_coset (rw:A ring) mw o (cf:num->A)`] THEN
  REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "fe" (ACCEPT_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM);
    USE_THEN "int" (ACCEPT_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER);
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rw:A ring` THEN ASM_SIMP_TAC[];
    USE_THEN "rel" (SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_dict_vert_saved_interface;;
type_invention_error := mg_g6_dict_vert_saved_tie;;
