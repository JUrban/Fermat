(* ========================================================================= *)
(* Lemmas for the rung at p of the cohomology carrier. 14 helper lemmas, in  *)
(* dependency order; MODULE_BASIS_SCALAR_CONG copies a local of              *)
(* FLT/cohrungtside.ml.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 14 theorems of this file are kept.   *)

needs "FLT/datumord.ml";;
needs "FLT/galrepcond.ml";;
needs "FLT/heckefull.ml";;
needs "FLT/iharacorner.ml";;
needs "FLT/rungalg.ml";;
needs "FLT/cohdescent.ml";;
needs "FLT/cohihara.ml";;
needs "FLT/iharatopnil.ml";;
needs "FLT/iharacornermap.ml";;
needs "FLT/iharacornerpow.ml";;
needs "FLT/iharasplit.ml";;
needs "FLT/iharacornerring.ml";;
needs "FLT/cohh1free.ml";;
needs "FLT/cohparabolic.ml";;
needs "FLT/cohrungtside.ml";;
needs "FLT/datumpoint.ml";;
needs "FLT/cohpairing.ml";;
needs "FLT/auxlevel.ml";;
needs "FLT/cohihara.ml";;
needs "FLT/cohdescent.ml";;
needs "FLT/cohcarrier_base.ml";;
needs "FLT/cohcarrier_commute.ml";;

let MODULE_HOMOMORPHISM_SCALAR_CONG = prove
 (`!(r:A ring) (G:B group) (s:A->B->B) s' (N:C group#(A->C->C)) f.
     (!a x. a IN ring_carrier r /\ x IN group_carrier G
            ==> s a x = s' a x) /\
     module_homomorphism r ((G,s'),N) f
     ==> module_homomorphism r ((G,s),N) f`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(SYM(ISPEC `N:C group#(A->C->C)` PAIR)) THEN
  REWRITE_TAC[module_homomorphism] THEN MESON_TAC[]);;

let DVR_RESIDUE_MAP_UNIFORMIZER_DATA = prove
 (`!(l:B ring) (kf:K ring) (pl:B->K).
     DVR l /\ residue_map (l,kf) pl /\
     adically_complete l (ring_kernel (l,kf) pl)
     ==> ?w. w IN ring_carrier l /\ ~(w = ring_0 l) /\
             ring_kernel (l,kf) pl = ideal_generated l {w} /\
             maximal_ideal l (ideal_generated l {w}) /\
             adically_complete l (ideal_generated l {w}) /\
             module l (algebra_module (l,kf) pl) /\
             module_homomorphism l (ring_module l,algebra_module (l,kf) pl)
               pl /\
             (!x. x IN group_carrier (FST (ring_module l))
                  ==> (pl x = group_id (FST (algebra_module (l,kf) pl)) <=>
                       (?y. y IN group_carrier (FST (ring_module l)) /\
                            x = SND (ring_module l) w y))) /\
             (!x y. x IN group_carrier (FST (ring_module l)) /\
                    y IN group_carrier (FST (ring_module l)) /\
                    SND (ring_module l) w x = SND (ring_module l) w y
                    ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,kf:K ring) pl` ASSUME_TAC THENL
   [ASM_MESON_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `principal_ideal (l:B ring) (ring_kernel (l,kf:K ring) pl)`
  MP_TAC THENL
   [ASM_MESON_TAC[DVR; PID; RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  REWRITE_TAC[principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  EXISTS_TAC `w:B` THEN
  SUBGOAL_THEN `~(w:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IDEAL_GENERATED_0]) THEN
    UNDISCH_TAC `DVR (l:B ring)` THEN REWRITE_TAC[DVR] THEN STRIP_TAC THEN
    UNDISCH_TAC `~field(l:B ring)` THEN REWRITE_TAC[] THEN
    REWRITE_TAC[FIELD_EQ_ALL_UNITS; GSYM TRIVIAL_RING_10] THEN
    ASM_SIMP_TAC[LOCAL_IMP_NONTRIVIAL_RING] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    UNDISCH_TAC `residue_map (l:B ring,kf:K ring) pl` THEN
    ASM_REWRITE_TAC[residue_map; EXTENSION; IN_SING; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT2) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[RESIDUE_MAP_MAXIMAL_IDEAL];
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE];
    REWRITE_TAC[module_homomorphism; ring_module; algebra_module] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
                 RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    REWRITE_TAC[ring_module; algebra_module; RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x:B IN ring_kernel (l,kf:K ring) pl <=> pl x = ring_0 kf`
    (SUBST1_TAC o SYM) THENL
     [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING_ALT; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
    ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL; DVR; PID]]);;

let RESIDUE_MAP_RING_OF_NUM_UNIT =
let zq47_charlem = prove
 (`!c p n:num. prime p /\ ~(p divides n) /\ ~(c = 1) /\ c divides p
               ==> ~(c divides n)`,
  REWRITE_TAC[prime] THEN MESON_TAC[]) in
prove
 (`!(l:A ring) (kf:B ring) (pl:A->B) p n.
     residue_map (l,kf) pl /\ field kf /\ pl (ring_of_num l p) = ring_0 kf /\
     prime p /\ ~(p divides n)
     ==> ring_unit l (ring_of_num l n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l,kf) (pl:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[residue_map; RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `kf:B ring`; `pl:A->B`;
                 `ring_of_num (l:A ring) n`] RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `(pl:A->B) (ring_of_num l p) = ring_0 kf` THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_IMP_NONTRIVIAL_RING) THEN
  REWRITE_TAC[GSYM RING_CHAR_EQ_1] THEN
  MP_TAC(SPECL [`ring_char(kf:B ring)`; `p:num`; `n:num`] zq47_charlem) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* Copy of t4_bstr, a local lemma in FLT/cohrungtside.ml. *)
let MODULE_BASIS_SCALAR_CONG = prove
 (`!(l:R ring) (G:M group) so so' (b:M->bool).
        module l (G,so) /\
        (!a x. a IN ring_carrier l /\ x IN group_carrier G
               ==> so a x = so' a x) /\
        module_basis l (G,so) b
        ==> module_basis l (G,so') b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:R ring`; `G:M group`; `so:R->M->M`; `so':R->M->M`]
    IHARA_MODULE_ISOMORPHISM_ACTION_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:R ring`; `G:M group`; `so:R->M->M`; `G:M group`;
                 `so':R->M->M`; `\x:M. x`; `b:M->bool`]
    MODULE_BASIS_ISOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[IMAGE_ID]);;
