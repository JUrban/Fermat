(* ========================================================================= *)
(* The TW coinvariants: the O-linear map ML(HQ) -> ML(HR) induced by         *)
(* cohcarrier_j_deg. It is onto, commutes with the Hecke operators, is       *)
(* invariant under the diamonds of HR, and has kernel the O-span of the      *)
(* twlevel_dia_ml u z - z. The facts on cohcarrier_j_deg that the proof      *)
(* cites are hypotheses. The file needs FLT/twheckering.ml.                  *)
(*                                                                           *)
(*   COHCARRIER_HECKEDATA_LOCALIZATION_MAP_INTERTWINE: localizing an         *)
(*   intertwining module map.                                                *)
(*                                                                           *)
(*   TWLEVEL_J_DEG_DIAMOND: cohcarrier_j_deg and the diamonds of HR.         *)
(*                                                                           *)
(*   TWLEVEL_CORES_LOC, TWLEVEL_CORES_DIA and TWLEVEL_CORES_LINEAR: the      *)
(*   map lam.                                                                *)
(*                                                                           *)
(*   TWLEVEL_CORES_SPAN_KER and TWLEVEL_CORES_KER_SPAN: its kernel.          *)
(*                                                                           *)
(*   TWLEVEL_CORES: the main statement.                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 22 theorems of this file are kept.   *)

needs "FLT/twdiamond.ml";;

(* ------------------------------------------------------------------------- *)
(* Operators of the free algebra and module maps.                            *)
(* cohcarrier_heckedata_op_alg_hom r (V,e) gens op p maps the carrier of V   *)
(* into itself and turns sums and products of polynomials into sums and      *)
(* composites (COHCARRIER_HECKEDATA_OP_ALG_HOM_IN,                           *)
(* COHCARRIER_HECKEDATA_OP_ALG_HOM_ADD_MUL). A module map f : V -> V' with   *)
(* f(op g x) = op' g (f x) for the generators g has                          *)
(* f(cohcarrier_heckedata_op_alg_hom r (V,e) gens op p x) =                  *)
(* cohcarrier_heckedata_op_alg_hom r (V',e') gens op' p (f x) for every      *)
(* polynomial p (COHCARRIER_HECKEDATA_OP_ALG_HOM_INTERTWINE, by polynomial   *)
(* induction). So f is a module map between the modules over the free        *)
(* algebra (COHCARRIER_HECKEDATA_MODULE_HOMOMORPHISM_INTERTWINE), and its    *)
(* localization at the complement of m_theta (module_localization_map) is a  *)
(* module map ML -> ML' over the localized algebra with le(x,a) |-> le(f     *)
(* x,a), onto if f is (COHCARRIER_HECKEDATA_LOCALIZATION_MAP_INTERTWINE).    *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_OP_ALG_HOM_IN = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op p x.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        p IN ring_carrier(poly_ring r gens) /\ x IN group_carrier V
        ==> cohcarrier_heckedata_op_alg_hom r (V,e) gens op p x IN
            group_carrier V`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
  ASM_REWRITE_TAC[cohcarrier_heckedata_module] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[]);;

let COHCARRIER_HECKEDATA_OP_ALG_HOM_ADD_MUL = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op p q x.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        p IN ring_carrier(poly_ring r gens) /\
        q IN ring_carrier(poly_ring r gens) /\ x IN group_carrier V
        ==> cohcarrier_heckedata_op_alg_hom r (V,e) gens op
              (ring_add (poly_ring r gens) p q) x =
            group_mul V (cohcarrier_heckedata_op_alg_hom r (V,e) gens op p x)
                        (cohcarrier_heckedata_op_alg_hom r (V,e)
                          gens op q x) /\
            cohcarrier_heckedata_op_alg_hom r (V,e) gens op
              (ring_mul (poly_ring r gens) p q) x =
            cohcarrier_heckedata_op_alg_hom r (V,e) gens op p
              (cohcarrier_heckedata_op_alg_hom r (V,e) gens op q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                 `IMAGE (op:G->B->B) gens`] MODULE_BICOMMUTANT_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(fun th ->
   MP_TAC(SPECL [`p:(G->num)->A`; `q:(G->num)->A`]
     (MATCH_MP RING_HOMOMORPHISM_ADD th)) THEN
   MP_TAC(SPECL [`p:(G->num)->A`; `q:(G->num)->A`]
     (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

let COHCARRIER_HECKEDATA_OP_ALG_HOM_INTERTWINE = prove
 (`!r (V:B group) (e:A->B->B) (V':C group) (e':A->C->C) (gens:G->bool)
    op op' f p x.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        module r (V',e') /\
        (!g. g IN gens ==> module_homomorphism r ((V',e'),(V',e')) (op' g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V'
                  ==> op' g (op' g' x) = op' g' (op' g x)) /\
        module_homomorphism r ((V,e),(V',e')) f /\
        (!g x. g IN gens /\ x IN group_carrier V ==> f(op g x) =
          op' g (f x)) /\
        p IN ring_carrier(poly_ring r gens) /\ x IN group_carrier V
        ==> f(cohcarrier_heckedata_op_alg_hom r (V,e) gens op p x) =
            cohcarrier_heckedata_op_alg_hom r (V',e') gens op' p (f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier V ==> (f:B->C) x IN group_carrier V'`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r ((V:B group,e:A->B->B),(V':C
       group,e':A->C->C)) f` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `V':C group`;
                 `e':A->C->C`; `f:B->C`] MODULE_HOMOMORPHISM_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `V':C group`;
                 `e':A->C->C`; `f:B->C`]
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`V:B group`; `V':C group`; `f:B->C`]
    GROUP_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  MP_TAC(ISPECL [`r:A ring`; `V':C group`; `e':A->C->C`; `gens:G->bool`;
                 `op':G->C->C`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (r:A ring) (gens:G->bool))
        ==> p IN ring_carrier(poly_ring r gens) /\
            !x. x IN group_carrier V
                ==> (f:B->C)
                     (cohcarrier_heckedata_op_alg_hom r (V,e) gens op p x) =
                    cohcarrier_heckedata_op_alg_hom r (V',e') gens op' p (f x)`
  (fun th -> ASM_SMT_TAC[th]) THEN
  MATCH_MP_TAC POLY_RING_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_CONST; RESTRICTION];
    X_GEN_TAC `g:G` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_VAR; RESTRICTION];
    MAP_EVERY X_GEN_TAC [`p1:(G->num)->A`; `p2:(G->num)->A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                   `op:G->B->B`; `p1:(G->num)->A`; `p2:(G->num)->A`; `y:B`]
      COHCARRIER_HECKEDATA_OP_ALG_HOM_ADD_MUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `V':C group`; `e':A->C->C`; `gens:G->bool`;
                   `op':G->C->C`; `p1:(G->num)->A`; `p2:(G->num)->A`;
                   `(f:B->C) y`]
      COHCARRIER_HECKEDATA_OP_ALG_HOM_ADD_MUL) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COHCARRIER_HECKEDATA_OP_ALG_HOM_IN];
    MAP_EVERY X_GEN_TAC [`p1:(G->num)->A`; `p2:(G->num)->A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                   `op:G->B->B`; `p1:(G->num)->A`; `p2:(G->num)->A`; `y:B`]
      COHCARRIER_HECKEDATA_OP_ALG_HOM_ADD_MUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `V':C group`; `e':A->C->C`; `gens:G->bool`;
                   `op':G->C->C`; `p1:(G->num)->A`; `p2:(G->num)->A`;
                   `(f:B->C) y`]
      COHCARRIER_HECKEDATA_OP_ALG_HOM_ADD_MUL) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COHCARRIER_HECKEDATA_OP_ALG_HOM_IN]]);;

let COHCARRIER_HECKEDATA_MODULE_HOMOMORPHISM_INTERTWINE = prove
 (`!r (V:B group) (e:A->B->B) (V':C group) (e':A->C->C) (gens:G->bool)
    op op' f.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        module r (V',e') /\
        (!g. g IN gens ==> module_homomorphism r ((V',e'),(V',e')) (op' g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V'
                  ==> op' g (op' g' x) = op' g' (op' g x)) /\
        module_homomorphism r ((V,e),(V',e')) f /\
        (!g x. g IN gens /\ x IN group_carrier V ==> f(op g x) = op' g (f x))
        ==> module_homomorphism (poly_ring r gens)
             (cohcarrier_heckedata_module r (V,e) gens op,
              cohcarrier_heckedata_module r (V',e') gens op') f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_heckedata_module; module_homomorphism] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `V':C group`;
                   `e':A->C->C`; `f:B->C`]
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_OP_ALG_HOM_INTERTWINE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The map lam. Four facts are hypotheses, at the levels used:               *)
(* cohcarrier_j_deg commutes with the Hecke operators op g and with          *)
(* cohcarrier_diamond_raw, and it is onto, with kernel the subgroup          *)
(* generated by the cohcarrier_diamond_raw s y - y for s in Gamma_H(L,HR).   *)
(* lam is the localization of cohcarrier_j_deg, a module map ML(HQ) ->       *)
(* ML(HR) over the localized free algebra with lam(le(x,a)) =                *)
(* le(cohcarrier_j_deg x,a), and it is onto (TWLEVEL_CORES_LOC;              *)
(* TWLEVEL_HMOD_FACTS has the two modules over the free algebra, with        *)
(* COHCARRIER_HECKEDATA_MODULE_FST_ALT). It is invariant under               *)
(* twlevel_dia_ml u for u in HR (TWLEVEL_CORES_DIA), and it is O-linear and  *)
(* commutes with the action of X g (TWLEVEL_CORES_LINEAR).                   *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_MODULE_FST_ALT = prove
 (`!r (V:B group#(A->B->B)) (gens:G->bool) op.
        FST(cohcarrier_heckedata_module r V gens op) = FST V`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(V:B group#(A->B->B))`;
    `SND(V:B group#(A->B->B))`;
                 `gens:G->bool`; `op:G->B->B`]
                   COHCARRIER_HECKEDATA_MODULE_FST) THEN
  REWRITE_TAC[PAIR]);;
