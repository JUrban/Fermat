(* ========================================================================= *)
(* The model elements of the two-chart model of X_1(M) in the tower of the   *)
(* unramified subfields K_r of an algebraic closure c of Q_q: model elements *)
(* ea, eb of the function field over K_1 (with the residue field of q        *)
(* elements) are carried by the coefficient map to model elements over       *)
(* (K_r, w_r) with the residue field of q^r elements, for every r > 0        *)
(* (G6S3T_MODEL_LEVEL).                                                      *)
(*                                                                           *)
(* K_r = K_1(z) for a root of unity z of order q^r - 1 (G6S3T_ROOT), and     *)
(* the discriminant of the powers of z is a unit of the ring of w_1          *)
(* (ROOT_OF_UNITY_POWER_BASIS_DISCRIMINANT_UNIT of                           *)
(* FLT/mg_g6_s3_disc.ml). So, by                                             *)
(* TWO_CHART_CHART_ALG_POWER_BASIS_UNIT_DISCRIMINANT of                      *)
(* FLT/twochartfibre.ml, the integers w_r, the chart algebras over w_r       *)
(* and the integral closure of k_r[j] in the function field of the residue   *)
(* curve are free on the powers of z (of its residue) over the same objects  *)
(* at r = 1. The properties of ea, eb at the level r follow from those at    *)
(* the level 1 coordinate by coordinate, the residue map being compatible    *)
(* with the coefficient maps.                                                *)
(*                                                                           *)
(* The file holds the facts of the level r against the level 1               *)
(* (G6S3T_LEVEL_FACTS, G6S3T_LEVEL_MAPS, G6S3T_LEVEL_BASES), the passage of  *)
(* the kernel property and of the conductor property of the model elements   *)
(* from the level 1 to the level r (G6S3T_KERNEL_LEVEL,                      *)
(* G6S3T_CONDUCTOR_LEVEL), the facts of one base (G6S3T_BASE_FACTS) and the  *)
(* level statement. The membership in the chart algebras passes along the    *)
(* coefficient map by integrality (G6S3T_CHART_ALG_COEFFMAP); the nonunits   *)
(* of the other vertical valuations are found at the level r as at one       *)
(* level (CHART_RESIDUE_OTHER_NONUNITS of FLT/mg_g6_s3_model.ml).            *)
(*                                                                           *)
(* The text is read under prioritize_num with type_invention_error on; the   *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_g6_s3_tower_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_s3_towerlem.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_places.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_model.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_base.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_resfield2.ml";;

let mg_g6_s3_tower_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A generator lies in its chart algebra, and the coefficient map of an      *)
(* inclusion of base fields carries the chart algebra at u over a subring    *)
(* of the smaller field into the chart algebra at the image of u over any    *)
(* larger subring of the larger field.                                       *)
(* ------------------------------------------------------------------------- *)

let G6S3T_CHART_ALG_GENERATOR = prove
 (`!(r:A ring) (f:B ring) (h:A->B) u.
        u IN ring_carrier f
        ==> u IN ring_carrier (two_chart_chart_alg (r,f) h {u})`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[G6S3T_CHART_ALG_CARRIER; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`subring_generated (f:B ring)
       (IMAGE (h:A->B) (ring_carrier r) UNION {u})`;
    `f:B ring`; `I:B->B`; `u:B`] INTEGRAL_ELEMENT_IMAGE) THEN
  REWRITE_TAC[I_THM;
              REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
  ASM_REWRITE_TAC[IN_UNION; IN_SING]);;

let G6S3T_CHART_ALG_COEFFMAP = prove
 (`!(k1:A ring) (kr:A ring) (gq:real->A) M w1 wr.
     field k1 /\ field kr /\ ring_homomorphism (k1,kr) I /\
     ring_homomorphism (rational_field,k1) gq /\ ~(M = 0) /\
     ring_carrier (subring_generated k1 w1) SUBSET
     ring_carrier (subring_generated kr wr)
     ==> !u x. u IN ring_carrier (x1_function_field_bar k1 gq M) /\
               x IN ring_carrier
                     (two_chart_chart_alg
                       (subring_generated k1 w1,
                        x1_function_field_bar k1 gq M)
                       (laurent_const k1) {u})
               ==> laurent_coeffmap (k1,kr) I x IN
                   ring_carrier
                    (two_chart_chart_alg
                      (subring_generated kr wr,
                       x1_function_field_bar kr gq M)
                      (laurent_const kr) {laurent_coeffmap (k1,kr) I u})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[G6S3T_CHART_ALG_CARRIER; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k1:A ring`; `kr:A ring`; `gq:real->A`; `I:A->A`; `M:num`]
   G6D_X1_EXTENSION) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM (el 0 cs)) THEN
    ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM (el 3 cs)) THEN
    ASSUME_TAC(el 4 cs)) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE_SUBRING_GENERATED THEN
  MAP_EVERY EXISTS_TAC
   [`x1_function_field_bar (k1:A ring) gq M`;
    `IMAGE (laurent_const (k1:A ring))
           (ring_carrier (subring_generated k1 w1)) UNION {u}`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k1:A ring` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    MATCH_MP_TAC(SET_RULE
     `(!y:A. y IN c ==> (f:B->C) ((gm:A->B) y) IN t)
      ==> IMAGE f (IMAGE gm c UNION {u}) SUBSET t UNION {f u}`) THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier k1` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the level r against the level 1, with e the constant z of    *)
(* G6S3T_TOWER_DATA and zb its residue: the chart algebras and the integral  *)
(* closures on the residue curve are spanned by the powers of e and of zb,   *)
(* and the residue map of the level r commutes with such sums.               *)
(* ------------------------------------------------------------------------- *)

let G6S3T_LEVEL_FACTS = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D) r.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r
     ==> let kr = padic_unramified_subfield q c hq r
         and k1 = padic_unramified_subfield q c hq 1 in
         let wr = padic_integral_closure q c hq INTER ring_carrier kr
         and w1 = padic_integral_closure q c hq INTER ring_carrier k1
         and kfr = finite_subfield kf q r
         and kf1 = finite_subfield kf q 1 in
         let fz = x1_function_field_bar kr (em o h) M
         and f1 = x1_function_field_bar k1 (em o h) M
         and igr = x1_function_field_c kfr M
         and ig1 = x1_function_field_c kf1 M
         and cm = laurent_coeffmap (k1,kr) I
         and cb = laurent_coeffmap (kf1,kfr) I
         and res1 = laurent_gauss_residue (k1,w1) (kf1,pr)
         and resr = laurent_gauss_residue (kr,wr) (kfr,pr) in
         let w01 = laurent_gauss_ring (k1,w1) f1 in
         ?e zb n.
            e IN ring_carrier fz /\ zb IN ring_carrier igr /\
            ring_homomorphism (f1,fz) cm /\ ring_homomorphism (ig1,igr) cb /\
            (!u. u IN ring_carrier f1
                 ==> !x. x IN ring_carrier
                            (two_chart_chart_alg
                              (subring_generated kr wr,fz)
                              (laurent_const kr) {cm u}) <=>
                         ?b. (!i. i < n
                                  ==> b i IN ring_carrier
                                       (two_chart_chart_alg
                                         (subring_generated k1 w1,f1)
                                         (laurent_const k1) {u})) /\
                             x = ring_sum fz {i | i < n}
                                   (\i. ring_mul fz (cm (b i))
                                                    (ring_pow fz e i))) /\
            (!b. (!i. i < n ==> b i IN w01)
                 ==> resr (ring_sum fz {i | i < n}
                            (\i. ring_mul fz (cm (b i)) (ring_pow fz e i))) =
                     ring_sum igr {i | i < n}
                       (\i. ring_mul igr (cb (res1 (b i)))
                                         (ring_pow igr zb i))) /\
            free_basis (ig1,igr) cb n (ring_pow igr zb) /\
            (!v. v IN ring_carrier ig1
                 ==> !ph. integral_element
                           (subring_generated igr
                             (IMAGE (laurent_const kfr) (ring_carrier kfr)
                              UNION {cb v}),igr) I ph
                          ==> ?b. (!i. i < n
                                       ==> integral_element
                                            (subring_generated ig1
                                              (IMAGE (laurent_const kf1)
                                                     (ring_carrier kf1)
                                               UNION {v}),ig1) I (b i)) /\
                                  ph = ring_sum igr {i | i < n}
                                        (\i. ring_mul igr (cb (b i))
                                                          (ring_pow igr zb
                                                             i))) /\
            (!x. x IN w01 ==> res1 x IN ring_carrier ig1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`; `r:num`]
   G6S3T_RESIDUE_COEFFMAP) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`; `r:num`]
   G6S3T_RATIONAL_HOM) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`; `1`]
   G6S3T_RATIONAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`; `(em:B->C) o (h:real->B)`; `M:num`]
    G6S3T_TOWER_DATA) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`] G6S3T_BASE) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `1`; `kf:D ring`;
                 `pr:C->D`] G6S3T_BASE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC
   `kr = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) r` THEN
  ABBREV_TAC
   `k1 = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) 1` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) (hq:g6d_qp->C) INTER
         ring_carrier (kr:C ring)` THEN
  ABBREV_TAC
   `w1 = padic_integral_closure q (c:C ring) (hq:g6d_qp->C) INTER
         ring_carrier (k1:C ring)` THEN
  ABBREV_TAC `kfr = finite_subfield (kf:D ring) q r` THEN
  ABBREV_TAC `kf1 = finite_subfield (kf:D ring) q 1` THEN
  ABBREV_TAC `n = extension_degree (k1:C ring,kr) I` THEN
  ABBREV_TAC
   `fz:g6d_lc ring = x1_function_field_bar (kr:C ring)
                       ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `f1:g6d_lc ring = x1_function_field_bar (k1:C ring)
                       ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC `igr:g6s3_ld ring = x1_function_field_c (kfr:D ring) M` THEN
  ABBREV_TAC `ig1:g6s3_ld ring = x1_function_field_c (kf1:D ring) M` THEN
  ABBREV_TAC
   `cm:g6d_lc->g6d_lc = laurent_coeffmap (k1:C ring,kr:C ring) I` THEN
  ABBREV_TAC
   `cb:g6s3_ld->g6s3_ld = laurent_coeffmap (kf1:D ring,kfr:D ring) I` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "b3") THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kfr:D ring`;
    `pr:C->D`; `q:num`; `M:num`] S3E_RESIDUE_FIELD) THEN
  MP_TAC(ISPECL
   [`k1:C ring`; `(em:B->C) o (h:real->B)`; `w1:C->bool`; `kf1:D ring`;
    `pr:C->D`; `q:num`; `M:num`] S3E_RESIDUE_FIELD) THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kfr:D ring`;
    `pr:C->D`; `q:num`; `M:num`] S3B_VERT_GAUSS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w0r = laurent_gauss_ring (kr:C ring,wr) fz` THEN
  ABBREV_TAC `w01 = laurent_gauss_ring (k1:C ring,w1) f1` THEN
  ABBREV_TAC
   `resr = laurent_gauss_residue (kr:C ring,wr) (kfr:D ring,pr:C->D)` THEN
  ABBREV_TAC
   `res1 = laurent_gauss_residue (k1:C ring,w1) (kf1:D ring,pr:C->D)` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vertical_valuation]) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_const kr (z:C)`; `laurent_const kfr ((pr:C->D) z)`; `n:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(w0r:g6d_lc->bool) subring_of fz /\ laurent_const kr (z:C) IN w0r /\
    resr (laurent_const kr z) = laurent_const kfr ((pr:C->D) z)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kfr:D ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_carrier (kfr:D ring)`)) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `b:num->g6d_lc` THEN DISCH_TAC THEN
    MATCH_MP_TAC G6S3T_RESIDUE_SUM THEN
    MAP_EVERY EXISTS_TAC [`w0r:g6d_lc->bool`; `w01:g6d_lc->bool`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:g6d_lc` THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_carrier (ig1:g6s3_ld ring)`))
    THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient maps of the tower on the constant q and on the modular    *)
(* function, and the zeros of the fields of the residue curves.              *)
(* ------------------------------------------------------------------------- *)

let G6S3T_LEVEL_MAPS = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D) r.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r
     ==> let kr = padic_unramified_subfield q c hq r
         and k1 = padic_unramified_subfield q c hq 1 in
         let kfr = finite_subfield kf q r
         and kf1 = finite_subfield kf q 1 in
         let cm = laurent_coeffmap (k1,kr) I
         and cb = laurent_coeffmap (kf1,kfr) I in
         cm (laurent_const k1 (ring_of_num k1 q)) =
         laurent_const kr (ring_of_num kr q) /\
         cm (modular_jq k1) = modular_jq kr /\
         cb (modular_jq kf1) = modular_jq kfr /\
         laurent_const k1 (ring_of_num k1 q) IN
         ring_carrier (x1_function_field_bar k1 (em o h) M) /\
         ring_0 (x1_function_field_c kfr M) = ring_0 (laurent_field kfr) /\
         ring_0 (x1_function_field_c kf1 M) = ring_0 (laurent_field kf1) /\
         field kf1 /\ field kfr /\ ring_homomorphism (kf1,kfr) I /\
         field k1 /\ field kr /\ ring_homomorphism (k1,kr) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`; `1`]
   G6S3T_RATIONAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`] G6S3T_CONSTANTS_RESIDUE) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`] G6S3T_BASE) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `1`; `kf:D ring`;
                 `pr:C->D`] G6S3T_BASE) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `1`; `r:num`]
    G6D_UNRAMIFIED_TOWER) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 1`; DIVIDES_1] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  ABBREV_TAC
   `kr = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) r` THEN
  ABBREV_TAC
   `k1 = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) 1` THEN
  ABBREV_TAC `kfr = finite_subfield (kf:D ring) q r` THEN
  ABBREV_TAC `kf1 = finite_subfield (kf:D ring) q 1` THEN
  STRIP_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[gauss_q_base; gauss_base; valuation_residue_map] THEN
  STRIP_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[gauss_q_base; gauss_base; valuation_residue_map] THEN
  STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k1:C ring`; `kr:C ring`; `I:C->C`;
                   `ring_of_num (k1:C ring) q`] LAURENT_COEFFMAP_CONST) THEN
    ASM_REWRITE_TAC[RING_OF_NUM; I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(SPEC `q:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism (k1:C ring,kr) I`))) THEN
    REWRITE_TAC[I_THM];
    MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k1:C ring`; `kr:C ring`; `(em:B->C) o (h:real->B)`;
                   `I:C->C`; `M:num`] G6D_X1_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
      CONJUNCT1) THEN
    MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel property (A) passes from the level 1 to the level r, for the   *)
(* chart algebras at corresponding elements u and cm u.                      *)
(* ------------------------------------------------------------------------- *)

let G6S3T_KERNEL_LEVEL = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D) r
    u ee.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r
     ==> let kr = padic_unramified_subfield q c hq r
         and k1 = padic_unramified_subfield q c hq 1 in
         let wr = padic_integral_closure q c hq INTER ring_carrier kr
         and w1 = padic_integral_closure q c hq INTER ring_carrier k1
         and kfr = finite_subfield kf q r
         and kf1 = finite_subfield kf q 1 in
         let fz = x1_function_field_bar kr (em o h) M
         and f1 = x1_function_field_bar k1 (em o h) M
         and cm = laurent_coeffmap (k1,kr) I
         and res1 = laurent_gauss_residue (k1,w1) (kf1,pr)
         and resr = laurent_gauss_residue (kr,wr) (kfr,pr) in
         let x1 = ring_carrier
                   (two_chart_chart_alg (subring_generated k1 w1,f1)
                     (laurent_const k1) {u})
         and xr = ring_carrier
                   (two_chart_chart_alg (subring_generated kr wr,fz)
                     (laurent_const kr) {cm u}) in
         u IN ring_carrier f1 /\ ee IN ring_carrier f1 /\
         x1 SUBSET laurent_gauss_ring (k1,w1) f1 /\
         (!t. t IN x1 /\ res1 t = ring_0 (laurent_field kf1)
              ==> ?s. s IN x1 /\
                      ring_mul f1 ee t =
                      ring_mul f1 (laurent_const k1 (ring_of_num k1 q)) s)
         ==> !t. t IN xr /\ resr t = ring_0 (laurent_field kfr)
                 ==> ?s. s IN xr /\
                         ring_mul fz (cm ee) t =
                         ring_mul fz (laurent_const kr (ring_of_num kr q)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_LEVEL_MAPS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_LEVEL_FACTS) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC
   `kr = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) r` THEN
  ABBREV_TAC
   `k1 = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) 1` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) (hq:g6d_qp->C) INTER
         ring_carrier (kr:C ring)` THEN
  ABBREV_TAC
   `w1 = padic_integral_closure q (c:C ring) (hq:g6d_qp->C) INTER
         ring_carrier (k1:C ring)` THEN
  ABBREV_TAC `kfr = finite_subfield (kf:D ring) q r` THEN
  ABBREV_TAC `kf1 = finite_subfield (kf:D ring) q 1` THEN
  ABBREV_TAC
   `fz:g6d_lc ring = x1_function_field_bar (kr:C ring)
                       ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `f1:g6d_lc ring = x1_function_field_bar (k1:C ring)
                       ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC `igr:g6s3_ld ring = x1_function_field_c (kfr:D ring) M` THEN
  ABBREV_TAC `ig1:g6s3_ld ring = x1_function_field_c (kf1:D ring) M` THEN
  ABBREV_TAC
   `cm:g6d_lc->g6d_lc = laurent_coeffmap (k1:C ring,kr:C ring) I` THEN
  ABBREV_TAC
   `cb:g6s3_ld->g6s3_ld = laurent_coeffmap (kf1:D ring,kfr:D ring) I` THEN
  ABBREV_TAC
   `resr = laurent_gauss_residue (kr:C ring,wr) (kfr:D ring,pr:C->D)` THEN
  ABBREV_TAC
   `res1 = laurent_gauss_residue (k1:C ring,w1) (kf1:D ring,pr:C->D)` THEN
  ABBREV_TAC `w01 = laurent_gauss_ring (k1:C ring,w1) f1` THEN
  ABBREV_TAC
   `x1 = ring_carrier
          (two_chart_chart_alg (subring_generated (k1:C ring) w1,f1)
            (laurent_const k1) {u:g6d_lc})` THEN
  ABBREV_TAC
   `xr = ring_carrier
          (two_chart_chart_alg (subring_generated (kr:C ring) wr,fz)
            (laurent_const kr) {(cm:g6d_lc->g6d_lc) u})` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:g6d_lc` (X_CHOOSE_THEN `zb:g6s3_ld`
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (rand(concl th) = `ring_0 (laurent_field (kfr:D ring))` ||
     rand(concl th) = `ring_0 (laurent_field (kf1:D ring))`)))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    rand(concl th) = `laurent_const kr (ring_of_num (kr:C ring) q)`)) THEN
  SUBGOAL_THEN
   `(x1:g6d_lc->bool) SUBSET ring_carrier f1 /\
    (!x. x IN x1 ==> (x:g6d_lc) IN w01)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `x1 SUBSET w /\ w SUBSET (s:g6d_lc->bool)
      ==> x1 SUBSET s /\ (!x. x IN x1 ==> x IN w)`) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "w01" THEN
    REWRITE_TAC[laurent_gauss_ring] THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:g6d_lc` o check (fun th ->
    is_forall(concl th) && free_in `two_chart_chart_alg:
      (C ring#g6d_lc ring)->(C->g6d_lc)->(g6d_lc->bool)->g6d_lc ring`
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f1:g6d_lc ring`; `fz:g6d_lc ring`; `ig1:g6s3_ld ring`;
    `igr:g6s3_ld ring`; `cm:g6d_lc->g6d_lc`; `cb:g6s3_ld->g6s3_ld`;
    `res1:g6d_lc->g6s3_ld`; `resr:g6d_lc->g6s3_ld`; `x1:g6d_lc->bool`;
    `xr:g6d_lc->bool`; `e:g6d_lc`; `zb:g6s3_ld`; `n:num`; `ee:g6d_lc`;
    `laurent_const k1 (ring_of_num (k1:C ring) q)`]
   G6S3T_KERNEL_TOWER) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The conductor property (C) passes from the level 1 to the level r, for    *)
(* the chart algebras at u and cm u and the places that hold vb and cb vb.   *)
(* ------------------------------------------------------------------------- *)

let G6S3T_CONDUCTOR_LEVEL = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D) r
    u vb ee.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r
     ==> let kr = padic_unramified_subfield q c hq r
         and k1 = padic_unramified_subfield q c hq 1 in
         let wr = padic_integral_closure q c hq INTER ring_carrier kr
         and w1 = padic_integral_closure q c hq INTER ring_carrier k1
         and kfr = finite_subfield kf q r
         and kf1 = finite_subfield kf q 1 in
         let fz = x1_function_field_bar kr (em o h) M
         and f1 = x1_function_field_bar k1 (em o h) M
         and igr = x1_function_field_c kfr M
         and ig1 = x1_function_field_c kf1 M
         and cm = laurent_coeffmap (k1,kr) I
         and cb = laurent_coeffmap (kf1,kfr) I
         and res1 = laurent_gauss_residue (k1,w1) (kf1,pr)
         and resr = laurent_gauss_residue (kr,wr) (kfr,pr) in
         let x1 = ring_carrier
                   (two_chart_chart_alg (subring_generated k1 w1,f1)
                     (laurent_const k1) {u})
         and xr = ring_carrier
                   (two_chart_chart_alg (subring_generated kr wr,fz)
                     (laurent_const kr) {cm u}) in
         u IN ring_carrier f1 /\ vb IN ring_carrier ig1 /\
         x1 SUBSET laurent_gauss_ring (k1,w1) f1 /\
         ee IN laurent_gauss_ring (k1,w1) f1 /\
         finite_extension
          (subfield_generated igr
            (cb vb INSERT IMAGE (laurent_const kfr) (ring_carrier kfr)),
           igr) I /\
         (!ph. ph IN ring_carrier ig1 /\
               (!yp. curve_place (kf1,ig1) (laurent_const kf1) yp /\
                     vb IN yp ==> ph IN yp)
               ==> ?a. a IN x1 /\ res1 a = ring_mul ig1 (res1 ee) ph)
         ==> !ph. ph IN ring_carrier igr /\
                  (!yp. curve_place (kfr,igr) (laurent_const kfr) yp /\
                        cb vb IN yp ==> ph IN yp)
                  ==> ?a. a IN xr /\
                          resr a = ring_mul igr (resr (cm ee)) ph`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_RESIDUE_COEFFMAP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_LEVEL_MAPS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_LEVEL_FACTS) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC
   `kr = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) r` THEN
  ABBREV_TAC
   `k1 = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) 1` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) (hq:g6d_qp->C) INTER
         ring_carrier (kr:C ring)` THEN
  ABBREV_TAC
   `w1 = padic_integral_closure q (c:C ring) (hq:g6d_qp->C) INTER
         ring_carrier (k1:C ring)` THEN
  ABBREV_TAC `kfr = finite_subfield (kf:D ring) q r` THEN
  ABBREV_TAC `kf1 = finite_subfield (kf:D ring) q 1` THEN
  ABBREV_TAC
   `fz:g6d_lc ring = x1_function_field_bar (kr:C ring)
                       ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `f1:g6d_lc ring = x1_function_field_bar (k1:C ring)
                       ((em:B->C) o (h:real->B)) M` THEN
  SUBGOAL_THEN
   `field_extension (kfr,x1_function_field_c (kfr:D ring) M)
      (laurent_const kfr)`
  MP_TAC THENL
   [REWRITE_TAC[x1_function_field_c] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_LEVEL_MAPS) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `igr:g6s3_ld ring = x1_function_field_c (kfr:D ring) M` THEN
  ABBREV_TAC `ig1:g6s3_ld ring = x1_function_field_c (kf1:D ring) M` THEN
  ABBREV_TAC
   `cm:g6d_lc->g6d_lc = laurent_coeffmap (k1:C ring,kr:C ring) I` THEN
  ABBREV_TAC
   `cb:g6s3_ld->g6s3_ld = laurent_coeffmap (kf1:D ring,kfr:D ring) I` THEN
  ABBREV_TAC
   `resr = laurent_gauss_residue (kr:C ring,wr) (kfr:D ring,pr:C->D)` THEN
  ABBREV_TAC
   `res1 = laurent_gauss_residue (k1:C ring,w1) (kf1:D ring,pr:C->D)` THEN
  ABBREV_TAC `w01 = laurent_gauss_ring (k1:C ring,w1) f1` THEN
  ABBREV_TAC
   `x1 = ring_carrier
          (two_chart_chart_alg (subring_generated (k1:C ring) w1,f1)
            (laurent_const k1) {u:g6d_lc})` THEN
  ABBREV_TAC
   `xr = ring_carrier
          (two_chart_chart_alg (subring_generated (kr:C ring) wr,fz)
            (laurent_const kr) {(cm:g6d_lc->g6d_lc) u})` THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `e:g6d_lc` (X_CHOOSE_THEN `zb:g6s3_ld`
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(LABEL_TAC "b3") THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN x1 ==> (x:g6d_lc) IN w01` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:g6d_lc` o check (fun th ->
    is_forall(concl th) && free_in `two_chart_chart_alg:
      (C ring#g6d_lc ring)->(C->g6d_lc)->(g6d_lc->bool)->g6d_lc ring`
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vb:g6s3_ld` o check (fun th ->
    is_forall(concl th) && free_in `kf1:D ring` (concl th) &&
    free_in `integral_element:
      (g6s3_ld ring#g6s3_ld ring)->(g6s3_ld->g6s3_ld)->g6s3_ld->bool`
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rdec") THEN
  USE_THEN "b3" (MP_TAC o SPEC `ee:g6d_lc`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!b. (!i. i < n ==> b i IN x1)
        ==> (resr:g6d_lc->g6s3_ld)
             (ring_sum fz {i | i < n}
               (\i. ring_mul fz ((cm:g6d_lc->g6d_lc) (b i))
                                (ring_pow fz e i))) =
            ring_sum igr {i | i < n}
              (\i. ring_mul igr ((cb:g6s3_ld->g6s3_ld) (res1 (b i)))
                                (ring_pow igr zb i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f1:g6d_lc ring`; `fz:g6d_lc ring`; `ig1:g6s3_ld ring`;
    `igr:g6s3_ld ring`; `cm:g6d_lc->g6d_lc`; `cb:g6s3_ld->g6s3_ld`;
    `res1:g6d_lc->g6s3_ld`; `resr:g6d_lc->g6s3_ld`; `x1:g6d_lc->bool`;
    `xr:g6d_lc->bool`; `e:g6d_lc`; `zb:g6s3_ld`; `n:num`; `ee:g6d_lc`;
    `\ph. !yp. curve_place (kf1:D ring,ig1:g6s3_ld ring)
                           (laurent_const kf1) yp /\
               (vb:g6s3_ld) IN yp
               ==> ph IN yp`;
    `\ph. ph IN ring_carrier (igr:g6s3_ld ring) /\
          !yp. curve_place (kfr:D ring,igr) (laurent_const kfr) yp /\
               (cb:g6s3_ld->g6s3_ld) vb IN yp
               ==> ph IN yp`]
   G6S3T_CONDUCTOR_TOWER)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `ph:g6s3_ld` THEN STRIP_TAC THEN
  USE_THEN "rdec" (MP_TAC o SPEC `ph:g6s3_ld`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC G6S3T_PLACES_IMP_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ig1:g6s3_ld ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num->g6s3_ld` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `yp:g6s3_ld->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`kf1:D ring`; `ig1:g6s3_ld ring`; `laurent_const (kf1:D ring)`;
      `vb:g6s3_ld`; `(b:num->g6s3_ld) i`; `yp:g6s3_ld->bool`]
     G6S3T_INTEGRAL_IMP_PLACES) THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The facts of one base (k,w) at q with residue map onto kf that the level  *)
(* statement uses: the modular function and its inverse in the function      *)
(* field and in the chart algebras, the chart algebras inside the Gauss      *)
(* ring, the residue field with the residue of the modular function.         *)
(* ------------------------------------------------------------------------- *)

let G6S3T_BASE_FACTS = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M.
     gauss_q_base q (k,w) (kf,pr) /\ IMAGE pr w = ring_carrier kf /\
     ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k
         and ig = x1_function_field_c kf M and jb = modular_jq kf
         and res = laurent_gauss_residue (k,w) (kf,pr) in
         let a1 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k) {jf})
         and a2 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k)
                     {ring_inv fk jf})
         and w0 = laurent_gauss_ring (k,w) fk in
         jf IN ring_carrier fk /\ ring_unit fk jf /\
         ring_inv fk jf IN ring_carrier fk /\
         a2 subring_of fk /\ ring_inv fk jf IN a2 /\
         a1 SUBSET w0 /\ a2 SUBSET w0 /\ w0 SUBSET ring_carrier fk /\
         vertical_valuation (k,w) fk jf w0 /\
         ring_of_num k q IN valuation_nonunits k w /\
         field ig /\ jb IN ring_carrier ig /\ ring_unit ig jb /\
         ring_inv ig jb IN ring_carrier ig /\
         (!x. x IN w0 ==> res x IN ring_carrier ig) /\
         (!z. z IN w0
              ==> (res z = ring_0 (laurent_field kf) <=>
                   z IN valuation_nonunits fk w0)) /\
         finite_extension
          (subfield_generated ig
            (jb INSERT IMAGE (laurent_const kf) (ring_carrier kf)),ig) I /\
         finite_extension
          (subfield_generated ig
            (ring_inv ig jb INSERT
             IMAGE (laurent_const kf) (ring_carrier kf)),ig) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] S3E_RESIDUE_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] S3B_VERT_GAUSS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] G6S3_X1_CHART_SETTING) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `ring_0 (x1_function_field_c (kf:C ring) M) = ring_0 (laurent_field kf)`
  SUBST1_TAC THENL
   [REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
                CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["R1"; "R2"; "R3"; "R4"; "R5"; "R6"; "R7"; "R8"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`;
    `laurent_gauss_ring (k:A ring,w) (x1_function_field_bar k h M)`]
   S3B_VERT_CHARTS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN
  USE_THEN "R6" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `modular_jq (kf:C ring) IN ring_carrier (x1_function_field_c kf M) /\
    ~(modular_jq kf = ring_0 (x1_function_field_c kf M))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "R7" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [transcendental_over]);
      MP_TAC(ISPECL
       [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
        `laurent_const (kf:C ring)`; `modular_jq (kf:C ring)`]
       TRANSCENDENTAL_OVER_IMP_NONZERO) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN laurent_gauss_ring (k:A ring,w) (x1_function_field_bar k h M)
        ==> laurent_gauss_residue (k,w) (kf:C ring,pr:A->C) x IN
            ring_carrier (x1_function_field_c kf M)`
  ASSUME_TAC THENL
   [USE_THEN "R2" (SUBST1_TAC o SYM) THEN SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated (x1_function_field_c (kf:C ring) M)
       (ring_inv (x1_function_field_c kf M) (modular_jq kf) INSERT
        IMAGE (laurent_const kf) (ring_carrier kf)),
      x1_function_field_c kf M) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`x1_function_field_c (kf:C ring) M`;
      `IMAGE (laurent_const (kf:C ring)) (ring_carrier kf)`;
      `modular_jq (kf:C ring)`] SUBFIELD_GENERATED_INSERT_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "R8" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (k:A ring) q IN valuation_nonunits k w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GAUSS_BASE_UNIFORMIZER_NONUNIT THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [gauss_q_base]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (x1_function_field_bar (k:A ring) h M) (modular_jq k) IN
    ring_carrier
     (two_chart_chart_alg
       (subring_generated k w,x1_function_field_bar k h M)
       (laurent_const k)
       {ring_inv (x1_function_field_bar k h M) (modular_jq k)})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC G6S3T_CHART_ALG_GENERATOR THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_gauss_ring (k:A ring,w) (x1_function_field_bar k h M) SUBSET
    ring_carrier (x1_function_field_bar k h M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[laurent_gauss_ring] THEN SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_INV] THEN
  REWRITE_TAC[two_chart_chart_alg; SUBRING_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The two bases of the level statement: (K_r, w_r) and (K_1, w_1) are bases *)
(* at q with residue maps onto the fields of q^r and of q elements, and the  *)
(* integers of K_1 lie in those of K_r.                                      *)
(* ------------------------------------------------------------------------- *)

let G6S3T_LEVEL_BASES = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D) r.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r
     ==> let kr = padic_unramified_subfield q c hq r
         and k1 = padic_unramified_subfield q c hq 1 in
         let wr = padic_integral_closure q c hq INTER ring_carrier kr
         and w1 = padic_integral_closure q c hq INTER ring_carrier k1
         and kfr = finite_subfield kf q r
         and kf1 = finite_subfield kf q 1 in
         gauss_q_base q (kr,wr) (kfr,pr) /\
         IMAGE pr wr = ring_carrier kfr /\
         ring_homomorphism (rational_field,kr) (em o h) /\
         gauss_q_base q (k1,w1) (kf1,pr) /\
         IMAGE pr w1 = ring_carrier kf1 /\
         ring_homomorphism (rational_field,k1) (em o h) /\
         ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
         5 <= M DIV q /\
         ring_carrier (subring_generated k1 w1) SUBSET
         ring_carrier (subring_generated kr wr)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_LEVEL_MAPS) THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`; `r:num`]
   G6S3T_RATIONAL_HOM) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`; `1`]
   G6S3T_RATIONAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`] G6S3T_BASE) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `1`; `kf:D ring`;
                 `pr:C->D`] G6S3T_BASE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC
   `kr = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) r` THEN
  ABBREV_TAC
   `k1 = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) 1` THEN
  STRIP_TAC THEN STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_carrier (k1:C ring) SUBSET ring_carrier kr`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> rand(concl th) = `I:C->C`)) THEN
    REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(padic_integral_closure q (c:C ring) hq INTER ring_carrier k1)
    subring_of k1 /\
    (padic_integral_closure q c hq INTER ring_carrier kr) subring_of kr`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [gauss_q_base])) THEN
    REWRITE_TAC[gauss_base; valuation_subring] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  UNDISCH_TAC `ring_carrier (k1:C ring) SUBSET ring_carrier kr` THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The instance of a labelled assumption at given terms, rewritten with the  *)
(* other assumptions, as a new antecedent of the goal (the assumption itself *)
(* is set aside meanwhile: it would rewrite its own instance to T).          *)
(* ------------------------------------------------------------------------- *)

let mg_g6_s3_tower_inst_tac lab tms =
  REMOVE_THEN lab (fun th ->
    MP_TAC(SPECL tms th) THEN ASM_REWRITE_TAC[] THEN LABEL_TAC lab th);;

(* ------------------------------------------------------------------------- *)
(* The level statement: model elements over the level 1 are carried by the   *)
(* coefficient map to model elements over the level r.                       *)
(* ------------------------------------------------------------------------- *)

let G6S3T_MODEL_LEVEL = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
   r ea eb mm.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r /\
     (let k1 = padic_unramified_subfield q c hq 1 in
      let w1 = padic_integral_closure q c hq INTER ring_carrier k1 in
      g6_model_elements q (k1,w1) (finite_subfield kf q 1,pr)
        (em o h) M (ea,eb,mm))
     ==> let kr = padic_unramified_subfield q c hq r
         and k1 = padic_unramified_subfield q c hq 1 in
         let wr = padic_integral_closure q c hq INTER ring_carrier kr
         and cm = laurent_coeffmap (k1,kr) I in
         g6_model_elements q (kr,wr) (finite_subfield kf q r,pr)
           (em o h) M (cm ea,cm eb,mm)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th))) THEN
    MP_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
  REWRITE_TAC[g6_model_elements] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_CONDUCTOR_LEVEL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_KERNEL_LEVEL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_RESIDUE_COEFFMAP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_LEVEL_FACTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_LEVEL_MAPS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP G6S3T_LEVEL_BASES) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC
   `kr = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) r` THEN
  ABBREV_TAC
   `k1 = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) 1` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) (hq:g6d_qp->C) INTER
         ring_carrier (kr:C ring)` THEN
  ABBREV_TAC
   `w1 = padic_integral_closure q (c:C ring) (hq:g6d_qp->C) INTER
         ring_carrier (k1:C ring)` THEN
  ABBREV_TAC `kfr = finite_subfield (kf:D ring) q r` THEN
  ABBREV_TAC `kf1 = finite_subfield (kf:D ring) q 1` THEN
  ABBREV_TAC
   `fz:g6d_lc ring = x1_function_field_bar (kr:C ring)
                       ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `f1:g6d_lc ring = x1_function_field_bar (k1:C ring)
                       ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC `igr:g6s3_ld ring = x1_function_field_c (kfr:D ring) M` THEN
  ABBREV_TAC `ig1:g6s3_ld ring = x1_function_field_c (kf1:D ring) M` THEN
  ABBREV_TAC
   `cm:g6d_lc->g6d_lc = laurent_coeffmap (k1:C ring,kr:C ring) I` THEN
  ABBREV_TAC
   `cb:g6s3_ld->g6s3_ld = laurent_coeffmap (kf1:D ring,kfr:D ring) I` THEN
  ABBREV_TAC
   `resr = laurent_gauss_residue (kr:C ring,wr) (kfr:D ring,pr:C->D)` THEN
  ABBREV_TAC
   `res1 = laurent_gauss_residue (k1:C ring,w1) (kf1:D ring,pr:C->D)` THEN
  ABBREV_TAC `w0r = laurent_gauss_ring (kr:C ring,wr) fz` THEN
  ABBREV_TAC `w01 = laurent_gauss_ring (k1:C ring,w1) f1` THEN
  ABBREV_TAC
   `a1r = ring_carrier
           (two_chart_chart_alg (subring_generated (kr:C ring) wr,fz)
             (laurent_const kr) {modular_jq kr})` THEN
  ABBREV_TAC
   `a2r = ring_carrier
           (two_chart_chart_alg (subring_generated (kr:C ring) wr,fz)
             (laurent_const kr) {ring_inv fz (modular_jq kr)})` THEN
  ABBREV_TAC
   `a11 = ring_carrier
           (two_chart_chart_alg (subring_generated (k1:C ring) w1,f1)
             (laurent_const k1) {modular_jq k1})` THEN
  ABBREV_TAC
   `a21 = ring_carrier
           (two_chart_chart_alg (subring_generated (k1:C ring) w1,f1)
             (laurent_const k1) {ring_inv f1 (modular_jq k1)})` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `e:g6d_lc` (X_CHOOSE_THEN `zb:g6s3_ld`
   (X_CHOOSE_THEN `n:num` (fun th ->
      let cs = CONJUNCTS th in
      ASSUME_TAC(el 2 cs) THEN ASSUME_TAC(el 3 cs))))) THEN
  DISCH_THEN(LABEL_TAC "RC") THEN DISCH_THEN(LABEL_TAC "KL") THEN
  DISCH_THEN(LABEL_TAC "CL") THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["H1"; "H2"; "H3"; "H4"; "H5"; "H6"; "H7"; "H8"; "H9"; "H10";
           "H11"]
          (map (fun t -> if is_eq(concl t) then SYM t else t)
               (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kfr:D ring`;
    `pr:C->D`; `q:num`; `M:num`] G6S3T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["r1"; "r2"; "r3"; "r4"; "r5"; "r6"; "r7"; "r8"; "r9"; "r10";
           "r11"; "r12"; "r13"; "r14"; "r15"; "r16"; "r17"; "r18"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k1:C ring`; `(em:B->C) o (h:real->B)`; `w1:C->bool`; `kf1:D ring`;
    `pr:C->D`; `q:num`; `M:num`] G6S3T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["s1"; "s2"; "s3"; "s4"; "s5"; "s6"; "s7"; "s8"; "s9"; "s10";
           "s11"; "s12"; "s13"; "s14"; "s15"; "s16"; "s17"; "s18"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k1:C ring`; `kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`;
    `w1:C->bool`; `wr:C->bool`] G6S3T_CHART_ALG_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ML") THEN
  SUBGOAL_THEN
   `(cm:g6d_lc->g6d_lc) (ring_inv f1 (modular_jq (k1:C ring))) =
    ring_inv fz (modular_jq kr) /\
    (cb:g6s3_ld->g6s3_ld) (ring_inv ig1 (modular_jq (kf1:D ring))) =
    ring_inv igr (modular_jq kfr)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`f1:g6d_lc ring`; `fz:g6d_lc ring`; `cm:g6d_lc->g6d_lc`]
       RING_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `modular_jq (k1:C ring)`) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`ig1:g6s3_ld ring`; `igr:g6s3_ld ring`; `cb:g6s3_ld->g6s3_ld`]
       RING_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `modular_jq (kf1:D ring)`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ea:g6d_lc) IN w01 /\ (eb:g6d_lc) IN w01 /\
    ea IN ring_carrier f1 /\ eb IN ring_carrier f1`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["H1"; "H2"; "s6"; "s7"; "s8"] THEN
    SET_TAC[];
    ALL_TAC] THEN
  mg_g6_s3_tower_inst_tac "ML"
   [`modular_jq (k1:C ring)`; `ea:g6d_lc`] THEN
  DISCH_TAC THEN
  mg_g6_s3_tower_inst_tac "ML"
   [`ring_inv f1 (modular_jq (k1:C ring))`; `eb:g6d_lc`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul fz (ring_pow fz (ring_inv fz (modular_jq (kr:C ring))) mm)
                ((cm:g6d_lc->g6d_lc) ea) = cm eb`
  (LABEL_TAC "G3") THENL
   [REMOVE_THEN "H3" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`f1:g6d_lc ring`; `fz:g6d_lc ring`; `cm:g6d_lc->g6d_lc`]
     RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_pow f1 (ring_inv f1 (modular_jq (k1:C ring))) mm`;
      `ea:g6d_lc`]) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`f1:g6d_lc ring`; `fz:g6d_lc ring`; `cm:g6d_lc->g6d_lc`]
     RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_inv f1 (modular_jq (k1:C ring))`; `mm:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((resr:g6d_lc->g6s3_ld) ((cm:g6d_lc->g6d_lc) ea) =
      ring_0 (laurent_field (kfr:D ring)))`
  ASSUME_TAC THENL
   [mg_g6_s3_tower_inst_tac "RC" [`ea:g6d_lc`] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`ig1:g6s3_ld ring`; `igr:g6s3_ld ring`; `cb:g6s3_ld->g6s3_ld`;
      `(res1:g6d_lc->g6s3_ld) ea`] RING_MONOMORPHISM_EQ_0) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
        ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
        USE_THEN "s15" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b:g6d_lc. b IN a1r /\
               (cm:g6d_lc->g6d_lc) ea =
               ring_mul fz (modular_jq (kr:C ring)) b`
  ASSUME_TAC THENL
   [USE_THEN "H5" (X_CHOOSE_THEN `b1:g6d_lc`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `(cm:g6d_lc->g6d_lc) b1` THEN
    SUBGOAL_THEN `(b1:g6d_lc) IN ring_carrier f1` ASSUME_TAC THENL
     [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["s6"; "s8"] THEN
      UNDISCH_TAC `(b1:g6d_lc) IN a11` THEN SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [mg_g6_s3_tower_inst_tac "ML"
       [`modular_jq (k1:C ring)`; `b1:g6d_lc`];
      MP_TAC(ISPECL
       [`f1:g6d_lc ring`; `fz:g6d_lc ring`; `cm:g6d_lc->g6d_lc`]
       RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`modular_jq (k1:C ring)`; `b1:g6d_lc`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b:g6d_lc. b IN a2r /\
               (cm:g6d_lc->g6d_lc) eb =
               ring_mul fz (ring_inv fz (modular_jq (kr:C ring))) b`
  ASSUME_TAC THENL
   [USE_THEN "H6" (X_CHOOSE_THEN `b2:g6d_lc`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `(cm:g6d_lc->g6d_lc) b2` THEN
    SUBGOAL_THEN `(b2:g6d_lc) IN ring_carrier f1` ASSUME_TAC THENL
     [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["s7"; "s8"] THEN
      UNDISCH_TAC `(b2:g6d_lc) IN a21` THEN SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [mg_g6_s3_tower_inst_tac "ML"
       [`ring_inv f1 (modular_jq (k1:C ring))`; `b2:g6d_lc`];
      MP_TAC(ISPECL
       [`f1:g6d_lc ring`; `fz:g6d_lc ring`; `cm:g6d_lc->g6d_lc`]
       RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`ring_inv f1 (modular_jq (k1:C ring))`; `b2:g6d_lc`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  mg_g6_s3_tower_inst_tac "KL"
   [`modular_jq (k1:C ring)`; `ea:g6d_lc`] THEN
  DISCH_THEN(LABEL_TAC "G7") THEN
  mg_g6_s3_tower_inst_tac "KL"
   [`ring_inv f1 (modular_jq (k1:C ring))`; `eb:g6d_lc`] THEN
  DISCH_TAC THEN
  mg_g6_s3_tower_inst_tac "CL"
   [`modular_jq (k1:C ring)`; `modular_jq (kf1:D ring)`; `ea:g6d_lc`] THEN
  DISCH_TAC THEN
  mg_g6_s3_tower_inst_tac "CL"
   [`ring_inv f1 (modular_jq (k1:C ring))`;
    `ring_inv ig1 (modular_jq (kf1:D ring))`; `eb:g6d_lc`] THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `vw:g6d_lc->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kfr:D ring`;
    `pr:C->D`; `q:num`; `M:num`; `vw:g6d_lc->bool`; `w0r:g6d_lc->bool`]
   S3B_VERT_DISTINCT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:g6d_lc` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `(em:B->C) o (h:real->B)`; `wr:C->bool`; `kfr:D ring`;
    `pr:C->D`; `q:num`; `M:num`; `vw:g6d_lc->bool`] S3B_VERT_CHARTS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `vertical_valuation (kr:C ring,wr) fz (modular_jq kr)
                       (vw:g6d_lc->bool)` THEN
  GEN_REWRITE_TAC LAND_CONV [vertical_valuation] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN
    MP_TAC(SPEC `ring_of_num (kr:C ring) q` (el 2 cs))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "r16" (MP_TAC o SPEC `b:g6d_lc`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(b:g6d_lc) IN valuation_nonunits fz w0r` THEN
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`fz:g6d_lc ring`; `igr:g6s3_ld ring`; `a1r:g6d_lc->bool`;
    `a2r:g6d_lc->bool`; `resr:g6d_lc->g6s3_ld`;
    `laurent_const kr (ring_of_num (kr:C ring) q)`;
    `ring_inv fz (modular_jq (kr:C ring))`; `vw:g6d_lc->bool`;
    `(cm:g6d_lc->g6d_lc) ea`; `(cm:g6d_lc->g6d_lc) eb`; `b:g6d_lc`;
    `mm:num`] CHART_RESIDUE_OTHER_NONUNITS) THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_g6_s3_tower_saved_interface;;
type_invention_error := mg_g6_s3_tower_saved_tie;;
