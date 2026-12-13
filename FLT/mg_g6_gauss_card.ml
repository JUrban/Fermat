(* ========================================================================= *)
(* The diamond automorphisms preserve the Gauss ring of the field of         *)
(* X_1(M p) over a cyclotomic setting at p.                                  *)
(*                                                                           *)
(* The general lemmas on Gauss rings, residues and vertical valuations are   *)
(* those of FLT/mg_g6_gauss_cardbase.ml. The statement: the diamond th       *)
(* fixes the constants and j, so the preimage of the Gauss ring W0 under th  *)
(* is a vertical valuation; by the classification of the vertical            *)
(* valuations it is W0 or the preimage of W0 under the automorphism sg with  *)
(* sg j = j(q^p). In the second case j = x^p + u e with x, e in W0, so the   *)
(* residue of j is a p-th power, against its order -1.                       *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on; the *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_g6_gauss_card_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_classify.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_sigma.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/twochart.ml";;
type_invention_error := false;;
needs "FLT/modcurve_gaussx1.ml";;
type_invention_error := false;;
needs "FLT/mg_diff_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_w1form.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_zb.ml";;
type_invention_error := mg_g6_gauss_card_saved_tie;;

let mg_g6_gauss_card_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

new_type_abbrev("g6k_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("g6k_lr",
  `:((1->num)->(B->bool))#((1->num)->(B->bool))->bool`);;

(* ------------------------------------------------------------------------- *)
(* The diamond automorphisms preserve the Gauss ring of the field of         *)
(* X_1(M p) over a cyclotomic setting at p.                                  *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_GAUSS_RING_X1_MUL = prove
 (`!p M (lz:B ring) (h:real->B) zt wa d z.
     cyclotomic_dvr_setting p (lz,h) zt wa /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\ coprime(d,M * p) /\
     z IN ring_carrier(x1_function_field_bar lz h (M * p))
     ==> (diamond_aut_bar lz h (M * p) d z IN
          laurent_gauss_ring (lz,wa) (x1_function_field_bar lz h (M * p)) <=>
          z IN
          laurent_gauss_ring (lz,wa) (x1_function_field_bar lz h (M * p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclotomic_dvr_setting]) THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= M` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN UNDISCH_TAC `5 <= M` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`]
    VALUATION_NONUNITS_DVR_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (fun th ->
    SUBGOAL_THEN `gauss_base (lz:B ring,wa) u` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[gauss_base; th]; ALL_TAC])) THEN
  MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`] VALUATION_RESIDUE_MAP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kf:(B->bool)ring`
   (X_CHOOSE_THEN `pr:B->B->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_residue_map]) THEN
  MP_TAC(ISPECL [`kf:(B->bool)ring`; `M:num`]
    NONEMPTY_INTEGRAL_WEIGHT_ONE_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:real^2->real^2`
   (X_CHOOSE_THEN `pf:(1->num)->int` ASSUME_TAC)) THEN
  ABBREV_TAC `fb = x1_function_field_bar (lz:B ring) h (M * p)` THEN
  SUBGOAL_THEN
   `qexp_function_field_c (lz:B ring) (congruence_subgroup_1 (M * p)) = fb /\
    subfield_generated (laurent_field lz)
     (IMAGE (laurent_const lz) (ring_carrier lz) UNION
      IMAGE (laurent_coeffmap (rational_field,lz) h)
            (ring_carrier (x1_function_field (M * p)))) = fb`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fb" THEN
    REWRITE_TAC[x1_function_field_bar; x1_function_field;
                laurent_base_change] THEN
    REWRITE_TAC[GSYM laurent_base_change; x1_function_field_c] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_LAURENT_BASE_CHANGE THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (lz:B ring,wa) fb` THEN
  ABBREV_TAC `res = laurent_gauss_residue (lz:B ring,wa)
                      (kf:(B->bool)ring,pr)` THEN
  ABBREV_TAC `jf = modular_jq (lz:B ring)` THEN
  ABBREV_TAC `th = diamond_aut_bar (lz:B ring) h (M * p) d` THEN
  SUBGOAL_THEN
   `valuation_subring (fb:g6k_lb ring) w0 /\
    (!x. x IN valuation_nonunits fb w0
         ==> ?y. y IN w0 /\ x = ring_mul fb (laurent_const lz (u:B)) y) /\
    ring_homomorphism (subring_generated fb w0,laurent_field kf)
      (res:g6k_lb->g6k_lr) /\
    (!x. x IN w0
         ==> (res x = ring_0 (laurent_field kf) <=>
              x IN valuation_nonunits fb w0)) /\
    (!a. a IN wa
         ==> res (laurent_const lz a) =
             laurent_const kf ((pr:B->B->bool) a))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`; `u:B`; `kf:(B->bool)ring`;
                   `pr:B->B->bool`; `congruence_subgroup_1 (M * p)`] G6_GV)
                   THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (fb:g6k_lb ring) /\ (jf:g6k_lb) IN ring_carrier fb /\
    ring_monomorphism (lz:B ring,fb) (laurent_const lz)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`lz:B ring`; `congruence_subgroup_1 (M * p)`]
      QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION) THEN
    MP_TAC(ISPECL [`lz:B ring`; `congruence_subgroup_1 (M * p)`]
      FFK_JQ_IN_QEXP_FUNCTION_FIELD_C) THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; field_extension] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B. a IN ring_carrier lz ==> laurent_const lz a IN ring_carrier fb`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:g6k_lb. x IN w0 ==> x IN ring_carrier fb` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (fb:g6k_lb ring) w0` THEN
    REWRITE_TAC[valuation_subring] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o CONJUNCT1 o
      CONJUNCT2) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:g6k_lb. x IN ring_carrier fb ==> x IN ring_carrier(laurent_field lz)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field (lz:B ring)`;
      `IMAGE (laurent_const (lz:B ring)) (ring_carrier lz) UNION
       IMAGE (laurent_coeffmap (rational_field,lz) h)
             (ring_carrier (x1_function_field (M * p)))`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:B. a IN wa ==> a IN ring_carrier lz` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (lz:B ring) wa` THEN
    REWRITE_TAC[valuation_subring] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o CONJUNCT1 o
      CONJUNCT2) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lz:B ring`; `h:real->B`; `M * p`; `d:num`]
    DIAMOND_AUT_BAR_IN_GALOIS_GROUP) THEN
  MP_TAC(ISPECL [`lz:B ring`; `h:real->B`; `M * p`; `d:num`]
    DIAMOND_AUT_BAR_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lz:B ring`; `h:real->B`; `wa:B->bool`; `M * p`]
    VERTICAL_VALUATION_GAUSS_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`lz:B ring`; `wa:B->bool`;
    `IMAGE (laurent_const (lz:B ring)) (ring_carrier lz) UNION
     IMAGE (laurent_coeffmap (rational_field,lz) h)
           (ring_carrier (x1_function_field (M * p)))`;
    `jf:g6k_lb`; `w0:g6k_lb->bool`; `th:g6k_lb->g6k_lb`]
    VERTICAL_VALUATION_PREIMAGE) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `ws1 = {x:g6k_lb | x IN ring_carrier (fb:g6k_lb ring) /\
                      (th:g6k_lb->g6k_lb) x IN w0}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `M:num`; `lz:B ring`; `h:real->B`; `zt:B`;
                 `wa:B->bool`] EXISTS_ALGEQUIV_MAP_J_EQ_QEXPAND_X1_MUL) THEN
  ASM_REWRITE_TAC[GSYM x1_function_field_bar] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:g6k_lb->g6k_lb`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "sgp")))))) THEN
  ABBREV_TAC
   `ws = {x:g6k_lb | x IN ring_carrier (fb:g6k_lb ring) /\
                     (sg:g6k_lb->g6k_lb) x IN w0}` THEN
  MP_TAC(ISPECL [`p:num`; `M:num`; `lz:B ring`; `h:real->B`; `zt:B`;
                 `wa:B->bool`; `kf:(B->bool)ring`; `pr:B->B->bool`;
                 `f0:real^2->real^2`; `pf:(1->num)->int`; `u:B`;
                 `sg:g6k_lb->g6k_lb`]
    VALUATION_SUBRING_EQ_OR_EQ_COMAP_X1_MUL) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [gauss_base]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM x1_function_field_bar] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:(1->num)->B` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `vertical_valuation (lz:B ring,wa) (fb:g6k_lb ring) jf w0` THEN
    REWRITE_TAC[vertical_valuation] THEN
    DISCH_THEN(MP_TAC o SPEC `t:(1->num)->B` o last o CONJUNCTS) THEN
    REMOVE_THEN "sgp" (MP_TAC o SPEC `t:(1->num)->B`) THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "ws" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ws1:g6k_lb->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [UNDISCH_TAC
     `{x:g6k_lb | x IN ring_carrier (fb:g6k_lb ring) /\
                  (th:g6k_lb->g6k_lb) x IN w0} = ws1` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `z:g6k_lb`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:g6k_lb. x IN ring_carrier fb
               ==> ((th:g6k_lb->g6k_lb) x IN w0 <=>
                    (sg:g6k_lb->g6k_lb) x IN w0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ws1:g6k_lb->bool = ws` THEN
    EXPAND_TAC "ws1" THEN EXPAND_TAC "ws" THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`; `kf:(B->bool)ring`;
                 `pr:B->B->bool`] LAURENT_GAUSS_RESIDUE_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`lz:B ring`; `wa:B->bool`; `kf:(B->bool)ring`;
                 `pr:B->B->bool`; `p:num`; `jf:g6k_lb`]
    LAURENT_GAUSS_RESIDUE_QEXPAND) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_char (kf:(B->bool)ring) = p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kf:(B->bool)ring`; `p:num`] RING_CHAR_DIVIDES_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
    MP_TAC(ISPECL [`subring_generated (lz:B ring) wa`; `kf:(B->bool)ring`;
                   `pr:B->B->bool`] RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM o SPEC `p:num`) THEN
    SUBGOAL_THEN `ring_of_num (lz:B ring) p IN wa` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_of_num (lz:B ring) p IN valuation_nonunits lz wa`
      THEN SIMP_TAC[valuation_nonunits; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:(B->bool)ring`; `p:num`] MODULAR_JQ_QEXPAND_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `laurent_qexpand (lz:B ring) p jf IN ring_carrier fb`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:g6k_lb->g6k_lb) jf = laurent_qexpand lz p jf` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`sg:g6k_lb->g6k_lb`; `ring_carrier (fb:g6k_lb ring)`;
                   `jf:g6k_lb`] PERMUTES_IN_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(jf:g6k_lb) IN w0 /\ laurent_qexpand (lz:B ring) p jf IN w0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w0" THEN REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B) IN wa /\ u IN valuation_nonunits lz wa`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gauss_base]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `ring_1 (lz:B ring)` THEN
    UNDISCH_TAC `valuation_subring (lz:B ring) wa` THEN
    REWRITE_TAC[valuation_subring] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const (lz:B ring) u IN w0 /\
    laurent_const lz u IN valuation_nonunits (fb:g6k_lb ring) w0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `vertical_valuation (lz:B ring,wa) (fb:g6k_lb ring) jf w0` THEN
    REWRITE_TAC[vertical_valuation] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w0:g6k_lb->bool) subring_of fb /\
    ring_homomorphism (fb,fb) (sg:g6k_lb->g6k_lb) /\
    ring_homomorphism (fb,fb) (th:g6k_lb->g6k_lb)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism (fb:g6k_lb ring) (sg:g6k_lb->g6k_lb)` THEN
    UNDISCH_TAC `ring_automorphism (fb:g6k_lb ring) (th:g6k_lb->g6k_lb)` THEN
    UNDISCH_TAC `valuation_subring (fb:g6k_lb ring) w0` THEN
    REWRITE_TAC[ring_automorphism; valuation_subring] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(res:g6k_lb->g6k_lr) (laurent_const lz (u:B)) =
    ring_0 (laurent_field kf) /\
    (sg:g6k_lb->g6k_lb) (laurent_const lz u) = laurent_const lz u /\
    (th:g6k_lb->g6k_lb) (laurent_const lz u) = laurent_const lz u /\
    (!x. x IN w0 /\ res x = ring_0 (laurent_field kf)
         ==> ?y. y IN w0 /\ x = ring_mul fb (laurent_const lz u) y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `x:g6k_lb` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fb:g6k_lb ring`; `w0:g6k_lb->bool`; `laurent_field (kf:(B->bool)ring)`;
    `res:g6k_lb->g6k_lr`; `laurent_const (lz:B ring) u`;
    `sg:g6k_lb->g6k_lb`; `th:g6k_lb->g6k_lb`; `jf:g6k_lb`; `p:num`]
    VALUATION_COMAP_RESIDUE_POWER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xr:g6k_lb`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPEC `kf:(B->bool)ring` LAURENT_ORD_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(res:g6k_lb->g6k_lr) xr IN ring_carrier (laurent_field kf) /\
    ~(res xr = ring_0 (laurent_field kf))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism (subring_generated fb w0,laurent_field kf)
          (res:g6k_lb->g6k_lr)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      DISCH_TAC THEN
      UNDISCH_TAC
       `~(ring_pow (laurent_field kf) ((res:g6k_lb->g6k_lr) xr) p =
          ring_0 (laurent_field kf))` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:(B->bool)ring`; `(res:g6k_lb->g6k_lr) xr`; `p:num`]
    LAURENT_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INT_ARITH
   `-- &1:int = a * b ==> a * --b = &1`)) THEN
  REWRITE_TAC[INT_MUL_EQ_1; INT_OF_NUM_EQ;
    MESON[INT_POS; INT_ARITH `&0:int <= x ==> ~(x = -- &1)`]
     `!n. ~(&n:int = -- &1)`] THEN
  STRIP_TAC THEN UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[PRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_gauss_card_saved_interface;;
type_invention_error := mg_g6_gauss_card_saved_tie;;
