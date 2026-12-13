(* ========================================================================= *)
(* Points of Weierstrass curves under field homomorphisms. For a ring        *)
(* homomorphism h : k -> l of fields and a Weierstrass curve                 *)
(* (k,a1,a2,a3,a4,a6), the point map ec_map h (Elliptic/ecmorph.ml) sends    *)
(* points of the curve to points of the image curve (l,h a1,h a2,h a3,h a4,h *)
(* a6). This file shows that it preserves orders of points of an elliptic    *)
(* curve and that it commutes with the coordinate changes ec_cov_point       *)
(* (Elliptic/ecmorph.ml) of the set ec_covs (Elliptic/ecjinv.ml).            *)
(* Statements: a field homomorphism h : k -> l preserves the order of a      *)
(* point P of an elliptic curve over k: ec_map h P has the order of P in the *)
(* group of the image curve (EC_MAP_GROUP_ELEMENT_ORDER); a field            *)
(* homomorphism h commutes with the x-coordinate formula (x - r) / u^2 of a  *)
(* coordinate change (EC_COV_POINT_X_MAP); a field homomorphism h commutes   *)
(* with the y-coordinate formula (y - s (x - r) - t) / u^3 of a coordinate   *)
(* change (EC_COV_POINT_Y_MAP); for a coordinate change (u,r,s,t) in ec_covs *)
(* k, the point map ec_map h sends the image of P under ec_cov_point k       *)
(* (u,r,s,t) to the image of ec_map h P under the coordinate change          *)
(* ec_cov_point l (h u,h r,h s,h t) of the image curve (EC_MAP_COV_POINT).   *)
(* No helpers. The file needs Elliptic/ecmorph.ml and Elliptic/ecjinv.ml.    *)
(* ========================================================================= *)

needs "Elliptic/ecmorph.ml";;
needs "Elliptic/ecjinv.ml";;

(* ------------------------------------------------------------------------- *)
(* Orders of points under field homomorphisms.                               *)
(* ------------------------------------------------------------------------- *)

(* A field homomorphism h : k -> l preserves the order of a point P of an    *)
(* elliptic curve over k: ec_map h P has the order of P in the group of the  *)
(* image curve (EC_MAP_GROUP_ELEMENT_ORDER).                                 *)

let EC_MAP_GROUP_ELEMENT_ORDER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) a1 a2 a3 a4 a6 P.
        field k /\ field l /\ ring_homomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        P IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
        ==> group_element_order (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                                (ec_map h P) =
            group_element_order (ec_group(k,a1,a2,a3,a4,a6)) P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE THEN
  ASM_REWRITE_TAC[group_monomorphism; ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[EC_GROUP] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  DISCH_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map;
              option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[IN; ec_points; ec_curve] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN]);;

(* ------------------------------------------------------------------------- *)
(* Coordinate changes under field homomorphisms.                             *)
(* ------------------------------------------------------------------------- *)

(* A field homomorphism h commutes with the x-coordinate formula (x - r) /   *)
(* u^2 of a coordinate change (EC_COV_POINT_X_MAP).                          *)

let EC_COV_POINT_X_MAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) u r x.
        field k /\ ring_homomorphism(k,l) h /\
        u IN ring_carrier k /\ r IN ring_carrier k /\ x IN ring_carrier k
        ==> h(ring_div k (ring_sub k x r) (ring_pow k u 2)) =
            ring_div l (ring_sub l (h x) (h r)) (ring_pow l (h u) 2)`,
  REPEAT STRIP_TAC THEN
  FIND_ASSUM (fun fth -> FIND_ASSUM (fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth)))
    `ring_homomorphism(k:A ring,l:B ring) (h:A->B)`) `field(k:A ring)` THEN
  REWRITE_TAC[]);;

(* A field homomorphism h commutes with the y-coordinate formula (y - s (x - *)
(* r) - t) / u^3 of a coordinate change (EC_COV_POINT_Y_MAP).                *)

let EC_COV_POINT_Y_MAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) u r s t x y.
        field k /\ ring_homomorphism(k,l) h /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> h(ring_div k
               (ring_sub k (ring_sub k y (ring_mul k s (ring_sub k x r))) t)
               (ring_pow k u 3)) =
            ring_div l
             (ring_sub l (ring_sub l (h y) (ring_mul l (h s)
                                               (ring_sub l (h x) (h r))))
                         (h t))
             (ring_pow l (h u) 3)`,
  REPEAT STRIP_TAC THEN
  FIND_ASSUM (fun fth -> FIND_ASSUM (fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth)))
    `ring_homomorphism(k:A ring,l:B ring) (h:A->B)`) `field(k:A ring)` THEN
  REWRITE_TAC[]);;

(* For a coordinate change (u,r,s,t) in ec_covs k, the point map ec_map h    *)
(* sends the image of P under ec_cov_point k (u,r,s,t) to the image of       *)
(* ec_map h P under the coordinate change ec_cov_point l (h u,h r,h s,h t)   *)
(* of the image curve (EC_MAP_COV_POINT).                                    *)

let EC_MAP_COV_POINT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) a1 a2 a3 a4 a6 u r s t P.
        field k /\ ring_homomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        (u,r,s,t) IN ec_covs k /\
        P IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
        ==> ec_map h (ec_cov_point k (u,r,s,t) P) =
            ec_cov_point l (h u,h r,h s,h t) (ec_map h P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  UNDISCH_TAC `P IN group_carrier(ec_group(k:A ring,a1,a2,a3,a4,a6))` THEN
  ASM_SIMP_TAC[EC_GROUP] THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_cov_point;
              option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[IN; ec_points; ec_curve] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN]) THEN
  ASM_SIMP_TAC[REWRITE_RULE[IN] EC_COV_POINT_X_MAP;
               REWRITE_RULE[IN] EC_COV_POINT_Y_MAP]);;
