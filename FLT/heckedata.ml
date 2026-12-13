(* ========================================================================= *)
(* Hecke data I. Commuting module endomorphisms op g of an O-module V make V *)
(* a module over the free algebra O[X_g], through the bicommutant of the     *)
(* family, a commutative ring of endomorphisms; with residual values         *)
(* thetabar g in a field k, the kernel m_theta of O[X_g] -> k is prime, and  *)
(* ML is the localization of V at m_theta, with cohcarrier_heckedata_to_ml.  *)
(* The file needs Algebra/localization.ml and Library/linear_algebra.ml.     *)
(*                                                                           *)
(*   module_bicommutant_family and MODULE_BICOMMUTANT_FAMILY of              *)
(*   Library/linear_algebra.ml: the bicommutant of a commuting family.       *)
(*                                                                           *)
(*   cohcarrier_heckedata_op_alg_hom, cohcarrier_heckedata_module,           *)
(*   cohcarrier_heckedata_mtheta, cohcarrier_heckedata_ml and                *)
(*   cohcarrier_heckedata_to_ml: the Hecke data.                             *)
(*                                                                           *)
(*   cohcarrier_heckedata_op_subalgebra: the operator subalgebra.            *)
(* ========================================================================= *)

needs "Algebra/localization.ml";;
needs "Library/linear_algebra.ml";;

(* ------------------------------------------------------------------------- *)
(* Hecke data. The data are a set gens of indices, module endomorphisms op g *)
(* of the O-module (V,e) that pairwise commute, and values thetabar g in a   *)
(* field k with a ring homomorphism alg : O -> k. The free algebra is        *)
(* poly_ring O gens and the evaluation is poly_extend (O,k) alg thetabar.    *)
(* cohcarrier_heckedata_op_alg_hom: poly_extend from O[X_g] into the         *)
(* bicommutant of the family, a ring homomorphism with X_g |-> op g          *)
(* (COHCARRIER_HECKEDATA_OP_ALG_HOM). cohcarrier_heckedata_module: V over    *)
(* O[X_g], p . v = cohcarrier_heckedata_op_alg_hom p v, a module             *)
(* (MODULE_COHCARRIER_HECKEDATA_MODULE) on which the constants act as the    *)
(* scalars of O (COHCARRIER_HECKEDATA_SMUL_CONST).                           *)
(* cohcarrier_heckedata_mtheta: the kernel of the evaluation, a prime ideal  *)
(* (COHCARRIER_HECKEDATA_MTHETA_PRIME). cohcarrier_heckedata_ml:             *)
(* module_localization of V at the complement of m_theta, a module over the  *)
(* localized free algebra (MODULE_COHCARRIER_HECKEDATA_ML);                  *)
(* cohcarrier_heckedata_to_ml: module_fractionate, a homomorphism of         *)
(* O[X_g]-modules (COHCARRIER_HECKEDATA_TO_ML).                              *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_heckedata_op_alg_hom = new_definition
 `cohcarrier_heckedata_op_alg_hom r (V:B group,e:A->B->B) (gens:G->bool) op =
        poly_extend (r,module_bicommutant_family r (V,e) (IMAGE op gens))
         (\a. RESTRICTION (group_carrier V) (e a))
         (\g. RESTRICTION (group_carrier V) (op g))`;;

let COHCARRIER_HECKEDATA_OP_ALG_HOM = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x))
        ==> ring_homomorphism
             (poly_ring r gens,
              module_bicommutant_family r (V,e) (IMAGE op gens))
             (cohcarrier_heckedata_op_alg_hom r (V,e) gens op) /\
            (!g. g IN gens
                 ==> cohcarrier_heckedata_op_alg_hom r (V,e) gens op
                       (poly_var r g) =
                     RESTRICTION (group_carrier V) (op g)) /\
            (!a. a IN ring_carrier r
                 ==> cohcarrier_heckedata_op_alg_hom r (V,e) gens op
                       (poly_const r a) =
                     RESTRICTION (group_carrier V) (e a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                 `IMAGE (op:G->B->B) gens`]
    MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[cohcarrier_heckedata_op_alg_hom] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_VAR;
               POLY_EXTEND_CONST]);;

let cohcarrier_heckedata_module = new_definition
 `cohcarrier_heckedata_module r (V:B group,e:A->B->B) (gens:G->bool) op =
        V,cohcarrier_heckedata_op_alg_hom r (V,e) gens op`;;

let MODULE_COHCARRIER_HECKEDATA_MODULE = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x))
        ==> module (poly_ring r gens)
                   (cohcarrier_heckedata_module r (V,e) gens op)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_heckedata_module] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (gens:G->bool)`;
    `module_bicommutant_family (r:A ring) (V:B group,e:A->B->B)
       (IMAGE (op:G->B->B) gens)`;
    `cohcarrier_heckedata_op_alg_hom (r:A ring) (V:B group,e:A->B->B)
       (gens:G->bool) (op:G->B->B)`;
    `V:B group`; `I:(B->B)->B->B`] MODULE_RESTRICT_SCALARS) THEN
  REWRITE_TAC[I_THM; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_HECKEDATA_OP_ALG_HOM] THEN
  MATCH_MP_TAC MODULE_BICOMMUTANT_FAMILY_MODULE THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ASM_MESON_TAC[]);;

let COHCARRIER_HECKEDATA_SMUL_CONST = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op a v.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        a IN ring_carrier r /\ v IN group_carrier V
        ==> SND(cohcarrier_heckedata_module r (V,e) gens op)
              (poly_const r a) v = e a v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_heckedata_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let cohcarrier_heckedata_mtheta = new_definition
 `cohcarrier_heckedata_mtheta r (gens:G->bool) (k:K ring) (alg:A->K)
                               thetabar =
        ring_kernel (poly_ring r gens,k) (poly_extend (r,k) alg thetabar)`;;

let COHCARRIER_HECKEDATA_MTHETA_PRIME = prove
 (`!r (gens:G->bool) (k:K ring) (alg:A->K) thetabar.
        field k /\ ring_homomorphism (r,k) alg /\
        (!g. g IN gens ==> thetabar g IN ring_carrier k)
        ==> prime_ideal (poly_ring r gens)
             (cohcarrier_heckedata_mtheta r gens k alg thetabar)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_heckedata_mtheta] THEN
  MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; FIELD_IMP_INTEGRAL_DOMAIN]);;

let cohcarrier_heckedata_ml = new_definition
 `cohcarrier_heckedata_ml r (V:B group,e:A->B->B) (gens:G->bool) op
                          (k:K ring) (alg:A->K) thetabar =
        module_localization (poly_ring r gens)
         (ring_carrier(poly_ring r gens) DIFF
          cohcarrier_heckedata_mtheta r gens k alg thetabar)
         (cohcarrier_heckedata_module r (V,e) gens op)`;;

let MODULE_COHCARRIER_HECKEDATA_ML = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
    thetabar.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!g. g IN gens ==> thetabar g IN ring_carrier k)
        ==> module (ring_localization (poly_ring r gens)
                     (ring_carrier(poly_ring r gens) DIFF
                      cohcarrier_heckedata_mtheta r gens k alg thetabar))
                   (cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_heckedata_ml] THEN
  MATCH_MP_TAC MODULE_MODULE_LOCALIZATION THEN
  ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; COHCARRIER_HECKEDATA_MTHETA_PRIME;
               MODULE_COHCARRIER_HECKEDATA_MODULE]);;

let cohcarrier_heckedata_to_ml = new_definition
 `cohcarrier_heckedata_to_ml r (V:B group,e:A->B->B) (gens:G->bool) op
                             (k:K ring) (alg:A->K) thetabar =
        module_fractionate (poly_ring r gens)
         (ring_carrier(poly_ring r gens) DIFF
          cohcarrier_heckedata_mtheta r gens k alg thetabar)
         (cohcarrier_heckedata_module r (V,e) gens op)`;;

let COHCARRIER_HECKEDATA_TO_ML = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
    thetabar.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!g. g IN gens ==> thetabar g IN ring_carrier k)
        ==> module_homomorphism (poly_ring r gens)
             (cohcarrier_heckedata_module r (V,e) gens op,
              (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
               \c. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                     (ring_fractionate (poly_ring r gens)
                        (ring_carrier(poly_ring r gens) DIFF
                         cohcarrier_heckedata_mtheta r gens k alg thetabar)
                        c)))
             (cohcarrier_heckedata_to_ml r (V,e) gens op k alg thetabar)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_heckedata_ml; cohcarrier_heckedata_to_ml] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_FRACTIONATE THEN
  ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; COHCARRIER_HECKEDATA_MTHETA_PRIME;
               MODULE_COHCARRIER_HECKEDATA_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The operator subalgebra: cohcarrier_heckedata_op_subalgebra, the subring  *)
(* of the bicommutant generated by the op g and the scalars. It is the image *)
(* of cohcarrier_heckedata_op_alg_hom (COHCARRIER_HECKEDATA_OP_SUBALGEBRA,   *)
(* by IMAGE_POLY_EXTEND); it is commutative, as every ring here is.          *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_heckedata_op_subalgebra = new_definition
 `cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B) (gens:G->bool)
                                     op =
        subring_generated (module_bicommutant_family r (V,e) (IMAGE op gens))
         (IMAGE (\g. RESTRICTION (group_carrier V) (op g)) gens UNION
          IMAGE (\a. RESTRICTION (group_carrier V) (e a)) (ring_carrier r))`;;

let COHCARRIER_HECKEDATA_OP_SUBALGEBRA = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op.
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x))
        ==> IMAGE (cohcarrier_heckedata_op_alg_hom r (V,e) gens op)
                  (ring_carrier(poly_ring r gens)) =
            ring_carrier
             (cohcarrier_heckedata_op_subalgebra r (V,e) gens op)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                 `IMAGE (op:G->B->B) gens`]
    MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[cohcarrier_heckedata_op_alg_hom;
              cohcarrier_heckedata_op_subalgebra] THEN
  MATCH_MP_TAC IMAGE_POLY_EXTEND THEN ASM_SIMP_TAC[]);;
