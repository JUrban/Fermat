(* ========================================================================= *)
(* The unramified subfields K_r of an algebraic closure c of Q_q as bases    *)
(* with finite residue fields, and the passage from the level 1 to the       *)
(* level r. Let w_r be the integers of c in K_r, pr a residue map of the     *)
(* integers of c onto kf and k_r the subfield of kf with q^r elements.       *)
(*                                                                           *)
(* G6S3T_BASE: (K_r,w_r) with (k_r,pr) is a complete base at q, and pr maps  *)
(* w_r onto k_r (G6_KR of FLT/mg_g6_kr.ml with the image of the              *)
(* residue map in the place of kf: the residue map is onto its field).       *)
(*                                                                           *)
(* G6S3T_RATIONAL_HOM: in the setting of the geometry at q the rational      *)
(* numbers map into every K_r.                                               *)
(*                                                                           *)
(* G6S3T_RESIDUE_COEFFMAP: the coefficient map of the inclusion of K_1 in    *)
(* K_r carries the Gauss ring of the function field of X_1(M) over K_1 into  *)
(* the one over K_r, and the residue maps into the Laurent fields over k_1   *)
(* and k_r commute with the coefficient maps                                 *)
(* (LAURENT_GAUSS_PRESENTATION_COEFFMAP and LAURENT_GAUSS_RESIDUE_COEFFMAP   *)
(* of FLT/mg_g6_gauss_bc.ml).                                                *)
(*                                                                           *)
(* The file needs FLT/mg_g6_kr.ml and FLT/mg_g6_dict_data.ml. The            *)
(* text is read under prioritize_num with type_invention_error on; the       *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_g6_s3_levels_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_kr.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_dict_data.ml";;

let mg_g6_s3_levels_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* (K_r,w_r) is a complete base at q with the residue field of q^r elements  *)
(* (G6_KR, with the image of the residue map in the place of kf).            *)
(* ------------------------------------------------------------------------- *)

let G6S3T_BASE = prove
 (`!(c:C ring) hq q r (kf:D ring) (pr:C->D).
     prime q /\ algebraically_closed_field c /\
     algebraic_extension (padic_number_field q,c) hq /\ 0 < r /\
     valuation_residue_map (c,padic_integral_closure q c hq) (kf,pr) /\
     IMAGE pr (padic_integral_closure q c hq) = ring_carrier kf
     ==> let kr = padic_unramified_subfield q c hq r in
         let wr = padic_integral_closure q c hq INTER ring_carrier kr in
         gauss_q_base q (kr,wr) (finite_subfield kf q r,pr) /\
         IMAGE pr wr = ring_carrier (finite_subfield kf q r) /\
         ring_adic_limits (subring_generated kr wr)
                          (ring_of_num (subring_generated kr wr) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`] G6_KR) THEN
  MP_TAC(ISPECL [`q:num`; `c:C ring`; `hq:g6d_qp->C`; `kf:D ring`;
                 `pr:C->D`] G6_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC
   `kr = padic_unramified_subfield q (c:C ring) (hq:g6d_qp->C) r` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) (hq:g6d_qp->C) INTER
         ring_carrier (kr:C ring)` THEN
  REWRITE_TAC[gauss_q_base] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let th' = GEN_REWRITE_RULE I [gauss_base] th in
    ASSUME_TAC(CONJUNCT1 th') THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th')))) THEN
  SUBGOAL_THEN
   `!a. a IN wr /\ ~((pr:C->D) a = ring_0 kf)
        ==> ~(a = ring_0 kr) /\ ring_inv kr a IN wr`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_residue_map] o
      check (fun th -> free_in `kr:C ring` (concl th))) THEN
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_residue_map] o
    check (fun th -> free_in `kr:C ring` (concl th))) THEN
  SUBGOAL_THEN
   `(wr:C->bool) subring_of kr /\ wr SUBSET ring_carrier kr /\
    ring_carrier(subring_generated (kr:C ring) wr) = wr`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBRING_OF_IMP_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `kfr = finite_subfield (kf:D ring) q r` THEN
  SUBGOAL_THEN
   `ring_0 (kfr:D ring) = ring_0 kf /\ ring_1 kfr = ring_1 kf /\
    ring_mul kfr = ring_mul kf /\ ring_pow kfr = ring_pow kf /\
    ring_char kfr = q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kfr" THEN
    REWRITE_TAC[finite_subfield; CONJUNCT2 SUBRING_GENERATED;
                RING_POW_SUBRING_GENERATED; RING_CHAR_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated kr wr,kfr) (pr:C->D)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (pr:C->D) wr = ring_carrier kfr` THEN
    EXPAND_TAC "kfr" THEN REWRITE_TAC[finite_subfield] THEN DISCH_TAC THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (kfr:D ring)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_carrier (kfr:D ring)`)) THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                EXISTS_IN_IMAGE] THEN
    X_GEN_TAC `a:C` THEN DISCH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:C` o check (fun th ->
      free_in `ring_inv (kr:C ring)` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN EXISTS_TAC `ring_inv kr (a:C)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul kr a (ring_inv kr (a:C)) = ring_1 kr`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`a:C`; `ring_inv kr (a:C)`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (subring_generated kr wr,kf)
                  (pr:C->D)`))) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
       (ASSUME `ring_homomorphism (subring_generated kr wr,kf)
                  (pr:C->D)`)) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[valuation_residue_map; perfect_field] THEN
  DISJ2_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ring_carrier (kfr:D ring)`)) THEN
  REWRITE_TAC[FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
  X_GEN_TAC `a:C` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `!a. a IN wr ==> (?b. b IN wr /\ (pr:C->D) (ring_pow kr b q) = pr a)` THEN
  DISCH_THEN(MP_TAC o SPEC `a:C`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:C` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`b:C`; `q:num`]
   (MATCH_MP RING_HOMOMORPHISM_POW
     (ASSUME `ring_homomorphism (subring_generated kr wr,kf)
                (pr:C->D)`))) THEN
  ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rational numbers map into every K_r.                                  *)
(* ------------------------------------------------------------------------- *)

let G6S3T_RATIONAL_HOM = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D) r.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr)
     ==> ring_homomorphism
          (rational_field,padic_unramified_subfield q c hq r) (em o h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* From the level 1 to the level r: the Gauss rings and the residue maps.    *)
(* ------------------------------------------------------------------------- *)

let G6S3T_RESIDUE_COEFFMAP = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D) r.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r
     ==> let kr = padic_unramified_subfield q c hq r
         and k1 = padic_unramified_subfield q c hq 1 in
         let wr = padic_integral_closure q c hq INTER ring_carrier kr
         and w1 = padic_integral_closure q c hq INTER ring_carrier k1 in
         !z. z IN laurent_gauss_ring (k1,w1)
                    (x1_function_field_bar k1 (em o h) M)
             ==> laurent_coeffmap (k1,kr) I z IN
                 laurent_gauss_ring (kr,wr)
                    (x1_function_field_bar kr (em o h) M) /\
                 laurent_gauss_residue (kr,wr) (finite_subfield kf q r,pr)
                    (laurent_coeffmap (k1,kr) I z) =
                 laurent_coeffmap
                  (finite_subfield kf q 1,finite_subfield kf q r) I
                  (laurent_gauss_residue (k1,w1)
                     (finite_subfield kf q 1,pr) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`; `kf:D ring`;
                 `pr:C->D`] G6S3T_BASE) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `1`; `kf:D ring`;
                 `pr:C->D`] G6S3T_BASE) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `1`; `r:num`]
    G6D_UNRAMIFIED_TOWER) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `r:num`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  MP_TAC(ISPECL [`c:C ring`; `hq:g6d_qp->C`; `q:num`; `1`;
                 `(em:B->C) o (h:real->B)`] G6D_UNRAMIFIED_SUBFIELD) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 1`; DIVIDES_1] THEN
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
  REPLICATE_TAC 5 STRIP_TAC THEN
  SUBGOAL_THEN
   `valuation_subring (k1:C ring) w1 /\ valuation_subring kr wr /\
    valuation_residue_map (k1,w1) (kf1:D ring,pr:C->D) /\
    valuation_residue_map (kr,wr) (kfr,pr)`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [gauss_q_base])) THEN
    REWRITE_TAC[gauss_base] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (k1:C ring,kr) I` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier k1 ==> ((I:C->C) a IN wr <=> a IN w1)) /\
    (w1:C->bool) SUBSET wr`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[I_THM] THEN MAP_EVERY EXPAND_TAC ["wr"; "w1"] THEN
    REWRITE_TAC[IN_INTER] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (kf1:D ring) SUBSET ring_carrier kfr`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (pr:C->D) w1 = ring_carrier kf1` THEN
    UNDISCH_TAC `IMAGE (pr:C->D) wr = ring_carrier kfr` THEN
    UNDISCH_TAC `(w1:C->bool) SUBSET wr` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (kf1:D ring,kfr) I` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_carrier (kf1:D ring) SUBSET ring_carrier kfr` THEN
    MAP_EVERY EXPAND_TAC ["kf1"; "kfr"] THEN REWRITE_TAC[finite_subfield] THEN
    DISCH_TAC THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN; IMAGE_I;
                REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k1:C ring`; `kr:C ring`; `(em:B->C) o (h:real->B)`;
                 `I:C->C`; `M:num`] G6D_X1_EXTENSION) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    el 3 o CONJUNCTS) THEN
  X_GEN_TAC `z:g6d_lc` THEN REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:(1->num)->C`; `y:(1->num)->C`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:g6d_lc) IN ring_carrier (laurent_field (k1:C ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:g6d_lc) IN
      ring_carrier (x1_function_field_bar (k1:C ring)
                      ((em:B->C) o (h:real->B)) M)` THEN
    REWRITE_TAC[x1_function_field_bar; laurent_base_change] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k1:C ring`; `w1:C->bool`; `kr:C ring`; `wr:C->bool`; `I:C->C`;
    `z:g6d_lc`; `x:(1->num)->C`; `y:(1->num)->C`]
   LAURENT_GAUSS_PRESENTATION_COEFFMAP) THEN
  MP_TAC(ISPECL
   [`k1:C ring`; `w1:C->bool`; `kr:C ring`; `wr:C->bool`; `I:C->C`;
    `kf1:D ring`; `pr:C->D`; `kfr:D ring`; `pr:C->D`; `I:D->D`;
    `z:g6d_lc`; `x:(1->num)->C`; `y:(1->num)->C`]
   LAURENT_GAUSS_RESIDUE_COEFFMAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MAP_EVERY EXISTS_TAC
     [`(I:C->C) o (x:(1->num)->C)`; `(I:C->C) o (y:(1->num)->C)`] THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_g6_s3_levels_saved_interface;;
type_invention_error := mg_g6_s3_levels_saved_tie;;
