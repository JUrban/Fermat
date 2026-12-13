(* ========================================================================= *)
(* Modularity lifting at p: LEMMAS FOR SQSUB, the first antecedent of the    *)
(* rung at p.                                                                *)
(*                                                                           *)
(* The theorem COHCARRIER_RUNG_AT_P (FLT/cohrungp.ml) has the form           *)
(* (SQSUB) /\ (REFINE) ==> (the rung at p on the side of the Hecke           *)
(* algebras). SQSUB in words: O a complete discrete valuation ring of        *)
(* characteristic 0 with finite residue field of characteristic p; N prime   *)
(* to p, r a prime not dividing N p; on H^1(Gamma_H0(N r), O) a ring ta of   *)
(* operators with an idempotent splitting, a corner cs whose ring is         *)
(* isomorphic by e0 to the local Hecke algebra of HA at theta, compatibly    *)
(* with O and with the T_l (l outside S, not dividing N r); tp a unit of the *)
(* corner ring acting as T_p; piT0 an O-point of the local algebra whose     *)
(* eigenspace in cs is not 0; cs inside the restriction of the parabolic     *)
(* classes of Gamma_0(N r); rho' an adic representation over O with trace    *)
(* piT0(T_l) and determinant l at the Frobenius elements at l (l outside S,  *)
(* not dividing N); at a place (v,m) over p a line (the first column of P0)  *)
(* modulo which inertia acts trivially and every Frobenius element acts by   *)
(* alpha, alpha in O. Then alpha is a unit of O and alpha^2 - piT0(e0 tp)    *)
(* alpha + p = 0.                                                            *)
(*                                                                           *)
(* The lemmas of this file.                                                  *)
(*  (1) An eigenvector. The part of cs killed by the kernel of y = piT0 o e0 *)
(*      contains a z <> 0, and every x of the corner ring acts on z by y(x)  *)
(*      (MLSQ_CORNER_EIGENVECTOR). The projection HA -> T_m takes values in  *)
(*      the carrier at every argument (MLSQ_HECKE_LOCAL_PROJECTION_IN_       *)
(*      CARRIER).                                                            *)
(*  (2) Down to Gamma_0(N r). Restriction commutes with the T_l and is       *)
(*      injective on H^1 with coefficients in O (MLSQ_I_DEG_ONE_INJECTIVE):  *)
(*      a parabolic class z0 that restricts to z has the eigenvalues of z    *)
(*      (MLSQ_EIGENCLASS_DESCENT).                                           *)
(*  (3) Quotient scalars. The quotient scalar of a matrix modulo a line is a *)
(*      root of its characteristic polynomial (MLSQ_SUB_SCALAR_CHARPOLY_     *)
(*      ROOT), and quotient scalars multiply. So at a Frobenius element f    *)
(*      and at f o s0, s0 an inertia element with det <> 1 (MLSQ_INERTIA_    *)
(*      DET_NE_1, every prime p: the determinant is cyclotomic), the         *)
(*      quotient scalars of two representations with the same traces and     *)
(*      determinants are roots of the same two quadratics; if they were      *)
(*      different both determinants would be their product (MLSQ_QUOTIENT_   *)
(*      SCALAR_EQ, MLSQ_FROBENIUS_SCALAR_UNIQUE).                            *)
(*                                                                           *)
(* Needs lines. The numeral priorities are set before the fourth and the     *)
(* fifth line so that every file is read under the priorities of a fresh     *)
(* load of the line that brings it (with the complex numbers last where      *)
(* that load has none). What the text cites:                                 *)
(*   FLT/ml_p_points.ml: MLPT_SUB_SCALAR_MUL, MLPT_DET_CYCLOTOMIC,           *)
(*      MLPT_GALOIS_SUBSETS;                                                 *)
(*   FLT/cohcornerrank.ml: QH_COHCARRIER_I_DEG_ONE_INJECTIVE_TORSION;        *)
(*   FLT/cycloinertia.ml: QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER;           *)
(*   FLT/galrepfrob.ml:                                                      *)
(*      GALOIS_REP_ADIC_TRACE_DET_EQ_OF_FROBENIUS_UNCOND.                    *)
(* No theorem of FLT/ml_aut_point.ml, FLT/ml_inputs.ml or                    *)
(* FLT/cohrungp.ml is cited by name.                                         *)
(*                                                                           *)
(* The first section holds the general lemmas; they do not mention the rung. *)
(* No new constant. The file pins the numeral priorities after its needs     *)
(* lines and restores the interface at its end.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 13 theorems of this file are kept.   *)

let ml_p_sqsub_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_point.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
type_invention_error := false;;
needs "FLT/ml_p_points.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/cohrungp.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/cohcornerrank.ml";;
type_invention_error := false;;
needs "FLT/cycloinertia.ml";;
type_invention_error := false;;
needs "FLT/galrepfrob.ml";;

type_invention_error := true;;

let ml_p_sqsub_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Three helpers for long goals: mlsq_has (a constant occurs in a term),     *)
(* mlsq_label (label the assumption picked by a test), mlsq_fv (the free     *)
(* variable of the goal with a given name).                                  *)
(* ------------------------------------------------------------------------- *)

let mlsq_has c tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = c)) tm;;

let mlsq_label s p =
  FIRST_X_ASSUM(LABEL_TAC s o check (fun th -> p (concl th)));;

let mlsq_fv ((asl,w):goal) s =
  find (fun x -> fst(dest_var x) = s)
       (frees w @ flat (map (fun (_,th) -> frees(concl th)) asl));;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Pure tensors of elements outside the carriers. free_module_basis r k i is *)
(* the zero function for i outside k, so module_tensor x y is the zero of    *)
(* the tensor product as soon as x or y is not in the carrier of its module; *)
(* hence tensor_ring_inl and tensor_ring_inr send an element outside the     *)
(* carrier to the zero of the tensor ring.                                   *)
(* ------------------------------------------------------------------------- *)

let MLSQ_MODULE_TENSOR_OUTSIDE = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (H:C group) (f:A->C->C) x y.
        ~(x IN group_carrier G /\ y IN group_carrier H)
        ==> module_tensor r ((G,e),(H,f)) x y =
            group_id(FST(tensor_module r ((G,e),(H,f))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~((x:B,y:C) IN group_carrier (G:B group) CROSS group_carrier (H:C group))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_CROSS]; ALL_TAC] THEN
  REWRITE_TAC[module_tensor; tensor_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `f:A->C->C`] SUBMODULE_TENSOR_RELATIONS) THEN
  ABBREV_TAC
   `nn = tensor_relations (r:A ring)
           ((G:B group,e:A->B->B),(H:C group,f:A->C->C))` THEN
  ABBREV_TAC
   `ix = group_carrier (G:B group) CROSS group_carrier (H:C group)` THEN
  REWRITE_TAC[FREE_MODULE; quotient_module; FST; submodule] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(nn:((B#C)->A)->bool) normal_subgroup_of
    sum_group ix (\i:B#C. ring_additive_group (r:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUM_GROUP;
                 ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
  SUBGOAL_THEN
   `free_module_basis (r:A ring) ix (x:B,y:C) =
    group_id(sum_group ix (\i:B#C. ring_additive_group r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[free_module_basis; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `j:B#C` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC RIGHT_COSET_ID THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]]);;

let MLSQ_TENSOR_RING_INR_OUTSIDE = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (h:A->B) (k:A->C) y.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ~(y IN ring_carrier t)
        ==> tensor_ring_inr (r,s,t) (h,k) y =
            ring_0(tensor_ring (r,s,t) (h,k))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TENSOR_RING] THEN
  REWRITE_TAC[tensor_ring_inr; algebra_module] THEN
  MATCH_MP_TAC MLSQ_MODULE_TENSOR_OUTSIDE THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The projection HA -> T_m of the local Hecke algebra takes its values in   *)
(* the carrier of T_m at EVERY argument: at an element outside the carrier   *)
(* of HA its value is the zero of T_m.                                       *)
(* ------------------------------------------------------------------------- *)

let MLSQ_HECKE_LOCAL_PROJECTION_IN_CARRIER = prove
 (`!(O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K) a.
        residue_map (O,kf) pl /\ ring_homomorphism(HA,kf) theta
        ==> hecke_local_projection O HA kf pl theta a IN
            ring_carrier(hecke_local_algebra O HA kf pl theta)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_local_projection; hecke_local_algebra; o_THM] THEN
  MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                   `theta:A->K`] HECKE_CHAR_KERNEL_MAXIMAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[hecke_char_kernel] THEN
    MP_TAC(ISPECL
     [`hecke_base_algebra (O:B ring) (HA:A ring)`; `kf:K ring`;
      `hecke_residual_character (O:B ring) (HA:A ring) (kf:K ring) pl theta`]
     RING_LOCALIZATION_KERNEL_LIFT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RESIDUE_MAP_FIELD]; SIMP_TAC[]];
    REWRITE_TAC[hecke_base_algebra] THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier HA` THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `HA:A ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR;
                   RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
      ASM_SIMP_TAC[MLSQ_TENSOR_RING_INR_OUTSIDE;
                   RING_HOMOMORPHISM_INTEGER_RING_OF_INT; RING_0]]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag for invented type variables are restored.      *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_sqsub_saved_interface;;
type_invention_error := ml_p_sqsub_saved_tie;;
