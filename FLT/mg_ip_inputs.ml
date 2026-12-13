(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE SETTING AT A PLACE OVER p,   *)
(* AND FOUR INPUTS THAT ARE THEOREMS.                                        *)
(*                                                                           *)
(* For a place (v,m) of a field k over p (valuation_lies_over k (v,m) p):    *)
(*  VALUATION_LIES_OVER_RESIDUE_PRESENTATION                                 *)
(*     the quotient of v by m is a field, the coset map is a homomorphism of *)
(*     v onto it, and the coset of a is 0 exactly when a is 0 or 1/a is not  *)
(*     in v;                                                                 *)
(*  MG_IP_SETTING                                                            *)
(*     for k algebraically closed and algebraic over the rational field, N   *)
(*     not 0 and p a prime that does not divide N: the eleven clauses on     *)
(*     the base field, the level and the residue field that the theorems on  *)
(*     the covering of X_0(N q) at a prime q have as their first             *)
(*     antecedents, at q = p and the residue field of the place.             *)
(* For a covering with two components (FLT/mg_cover_defs.ml) and a pair      *)
(* (sg,tg) of automorphisms of the function field and of the base field:     *)
(*  CURVE_COVER_INERTIAL_DEPTH_GOOD_CLASS                                    *)
(*     if (sg,tg) is inertial in the form with the depth                     *)
(*     (curve_cover_inertial_depth, FLT/mg_cover_parts.ml: it keeps the      *)
(*     two chart domains with their place maps, every annulus and the        *)
(*     absolute value of the parameter at the places of the annuli), then    *)
(*     for EVERY divisor d the class of sg d - d is good. The map IMAGE sg   *)
(*     of the places carries each chart domain and each annulus into itself  *)
(*     and keeps the depths, which is the antecedent of                      *)
(*     CURVE_COVER_KERNEL_DEPTH_MAP (FLT/mg_cover_ker.ml). The               *)
(*     antecedent on the value group is not used.                            *)
(*  CURVE_COVER_INERTIAL_DEPTH_OF_AUTOMORPHISM                               *)
(*     an automorphism of the covering without a swap that acts as the       *)
(*     identity on the residue curve and on the nodes                        *)
(*     (curve_cover_automorphism .. F (I,I,I), FLT/                          *)
(*     mg_cover_group_defs.ml) is inertial in the form with the depth: an    *)
(*     automorphism of the covering keeps the depth of the places of the     *)
(*     annuli (CURVE_COVER_AUTOMORPHISM_DEPTH, FLT/mg_cover_group.ml).       *)
(* For the Hecke correspondences of X_0(N) over a field k with a             *)
(* homomorphism h of the rational field (FLT/modcurve_heckeprime.ml):        *)
(*  HECKE_INPUTS_ALONG_QBAR                                                  *)
(*     over an algebraically closed field that is algebraic over the         *)
(*     rational field the inputs hecke_inputs_along k h N l hold for every   *)
(*     level N <> 0 and every prime l;                                       *)
(*  MG_HECKE_INPUTS                                                          *)
(*     the same over a field k with qbar_setting k and a ring homomorphism   *)
(*     h of the rational field into k.                                       *)
(* Both are instances of HECKE_INPUTS_ALONG_OF_PRIME, which asks only for a  *)
(* field with a homomorphism of the rational field into it.                  *)
(*                                                                           *)
(* The needs lines, with a name that needs each:                             *)
(*   FLT/mg_cover_parts.ml       curve_cover_inertial_depth                  *)
(*   FLT/mg_cover_ker.ml         CURVE_COVER_KERNEL_DEPTH_MAP                *)
(*   FLT/mg_cover_group.ml       CURVE_COVER_AUTOMORPHISM_DEPTH; it          *)
(*                                    brings CURVE_COVER_AUTOMORPHISM_       *)
(*                                    INERTIAL                               *)
(*   FLT/modcurve_heckeprime.ml  HECKE_INPUTS_ALONG_OF_PRIME                 *)
(*   FLT/mg_ribet_jzero.ml       qbar_setting, through its needs line        *)
(*                                    of FLT/qbarclosure.ml                  *)
(* In this order every file is read under the numeral priorities of a fresh  *)
(* load of the line that brings it. The file pins the numeral priorities     *)
(* after its needs lines and restores the interface and the type invention   *)
(* flag at its end.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 6 theorems of this file are kept.    *)

let mg_ip_inputs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_parts.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_ker.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_group.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/mg_ribet_jzero.ml";;
type_invention_error := mg_ip_inputs_saved_tie;;

let mg_ip_inputs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The residue field of a place, and the setting of the covering at a place  *)
(* over p.                                                                   *)
(* ------------------------------------------------------------------------- *)

let VALUATION_LIES_OVER_RESIDUE_PRESENTATION = prove
 (`!(k:A ring) v m p.
        valuation_lies_over k (v,m) p
        ==> field(quotient_ring (subring_generated k v) m) /\
            ring_homomorphism
              (subring_generated k v,quotient_ring (subring_generated k v) m)
              (ring_coset (subring_generated k v) m) /\
            IMAGE (ring_coset (subring_generated k v) m) v =
            ring_carrier(quotient_ring (subring_generated k v) m) /\
            (!a. a IN v
                 ==> (ring_coset (subring_generated k v) m a =
                      ring_0 (quotient_ring (subring_generated k v) m) <=>
                      a = ring_0 k \/ ~(ring_inv k a IN v)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; RING_HOMOMORPHISM_RING_COSET] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING] THEN SET_TAC[];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let MG_IP_SETTING = prove
 (`!(k:A ring) (h:real->A) N p v m.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        ~(p divides N) /\ valuation_lies_over k (v,m) p
        ==> field k /\ algebraically_closed_field k /\
            algebraic_extension (rational_field,k) h /\ prime p /\
            ~(N = 0) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
            field(quotient_ring (subring_generated k v) m) /\
            ring_homomorphism
              (subring_generated k v,quotient_ring (subring_generated k v) m)
              (ring_coset (subring_generated k v) m) /\
            IMAGE (ring_coset (subring_generated k v) m) v =
            ring_carrier(quotient_ring (subring_generated k v) m) /\
            (!a. a IN v
                 ==> (ring_coset (subring_generated k v) m a =
                      ring_0 (quotient_ring (subring_generated k v) m) <=>
                      a = ring_0 k \/ ~(ring_inv k a IN v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP VALUATION_LIES_OVER_RESIDUE_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism of the covering without a swap, over the identity of the  *)
(* residue curve and of the nodes, is inertial in the form with the depth.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_INERTIAL_DEPTH_OF_AUTOMORPHISM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg)
     ==> curve_cover_inertial_depth (k,l) h (v,abv) (fb,s) (w1,r1)
           (dom1,pm1) (w2,r2) (dom2,pm2) m (adom,t1) (sg,tg)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_COVER_AUTOMORPHISM_DEPTH) THEN
  REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o check (is_conj o concl)) THEN
  REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_INERTIAL;
              curve_cover_inertial_depth] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inputs of the Hecke correspondences over an algebraic closure of the  *)
(* rational field, and over a field k with qbar_setting k.                   *)
(* ------------------------------------------------------------------------- *)

let MG_HECKE_INPUTS = prove
 (`!(k:A ring) (h:real->A) (n:num) (l:num).
       qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
       ~(n = 0) /\ prime l
       ==> hecke_inputs_along k h n l`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HECKE_INPUTS_ALONG_OF_PRIME THEN
  ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_inputs_saved_interface;;
type_invention_error := mg_ip_inputs_saved_tie;;
