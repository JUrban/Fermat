(* ========================================================================= *)
(* The local Hecke algebra T_m over an abstract finite free Z-algebra HA,    *)
(* loadable without Multivariate. The file needs Algebra/completelocal.ml,   *)
(* Algebra/flatness.ml and FLT/artinlocal.ml.                                *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_STRUCTURE: for a ring O with a residue map          *)
(*   pl : O -> k, Noetherian and adically complete for the kernel of pl,     *)
(*   a ring HA with a finite Z-basis and theta : HA -> k, the localization   *)
(*   T_m = hecke_local_algebra O HA k pl theta of O (x)_Z HA at the kernel   *)
(*   of the residual character has the ring shape of the T-side datum of     *)
(*   FLT/twepsilon.ml: a residue map onto k compatible with O,               *)
(*   Noetherian, adically complete for the kernel of the residue map, with   *)
(*   a finite O-basis; with the map HA -> T_m and its residues.              *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_RESIDUE_PI and                                      *)
(*   HECKE_LOCAL_ALGEBRA_RESIDUE_SURJECTIVE: the residues.                   *)
(*                                                                           *)
(*   hecke_base_algebra, hecke_residual_character, hecke_char_kernel,        *)
(*   hecke_local_algebra, hecke_local_structure, hecke_local_projection,     *)
(*   hecke_local_residue, INTEGER_BASIS_FINITE_FLAT_ALGEBRA,                 *)
(*   HECKE_BASE_ALGEBRA_FINITE_FLAT, HECKE_RESIDUAL_CHARACTER,               *)
(*   HECKE_CHAR_KERNEL_MAXIMAL, RING_LOCALIZATION_KERNEL_LIFT,               *)
(*   RING_LOCALIZATION_KERNEL_RESIDUE_MAP, HECKE_LOCAL_ALGEBRA_RESIDUE.      *)
(*                                                                           *)
(* Proofs. O (x) HA is finite and flat over O by base change; the            *)
(* decomposition FINITE_ALGEBRA_COMPLETE_LOCAL_DECOMPOSITION makes its       *)
(* localization at the maximal kernel local, Noetherian, complete and finite *)
(* over O, and flat as a localization, hence free over the local Noetherian  *)
(* O (FLAT_FINITE_ALGEBRA_NOETHERIAN_LOCAL_FREE); the residual character     *)
(* factors through the localization, as a residue map since T_m is local.    *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

needs "Algebra/completelocal.ml";;
needs "Algebra/flatness.ml";;
needs "FLT/artinlocal.ml";;

(* ------------------------------------------------------------------------- *)
(* The base algebra and the residual character. For a ring HA with a finite  *)
(* Z-basis, HA is a finite flat Z-algebra                                    *)
(* (INTEGER_BASIS_FINITE_FLAT_ALGEBRA), so the base algebra                  *)
(* hecke_base_algebra O HA = O (x)_Z HA (tensor_ring of Algebra/algebras.ml) *)
(* is finite and flat over O (HECKE_BASE_ALGEBRA_FINITE_FLAT). For a residue *)
(* map pl : O -> k and theta : HA -> k, the residual character O (x) HA -> k *)
(* is the tensor_ring_lift of pl and theta (HECKE_RESIDUAL_CHARACTER), an    *)
(* epimorphism onto the field k whose kernel hecke_char_kernel is maximal    *)
(* (HECKE_CHAR_KERNEL_MAXIMAL).                                              *)
(* ------------------------------------------------------------------------- *)

let hecke_base_algebra = new_definition
 `hecke_base_algebra (O:B ring) (HA:A ring) =
    tensor_ring (integer_ring,O,HA) (ring_of_int O,ring_of_int HA)`;;

let hecke_residual_character = new_definition
 `hecke_residual_character (O:B ring) (HA:A ring) (k:K ring) (pl:B->K)
                           (theta:A->K) =
    tensor_ring_lift (integer_ring,O,HA,k)
      (ring_of_int O,ring_of_int HA,ring_of_int k) (pl,theta)`;;

let hecke_char_kernel = new_definition
 `hecke_char_kernel (O:B ring) (HA:A ring) (k:K ring) (pl:B->K)
                    (theta:A->K) =
    ring_kernel (hecke_base_algebra O HA,k)
                (hecke_residual_character O HA k pl theta)`;;

let INTEGER_BASIS_FINITE_FLAT_ALGEBRA = prove
 (`!(HA:A ring) b.
        FINITE b /\
        module_basis integer_ring
          (algebra_module (integer_ring,HA) (ring_of_int HA)) b
        ==> finite_algebra (integer_ring,HA) (ring_of_int HA) /\
            flat_algebra (integer_ring,HA) (ring_of_int HA)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module integer_ring
                  (algebra_module (integer_ring,HA:A ring) (ring_of_int HA))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  REWRITE_TAC[finite_algebra; flat_algebra;
              RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `module_basis integer_ring
       (algebra_module (integer_ring,HA:A ring) (ring_of_int HA))
       (b:A->bool)` THEN
    REWRITE_TAC[algebra_module; finitely_generated_module; module_basis] THEN
    STRIP_TAC THEN EXISTS_TAC `b:A->bool` THEN
    ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET];
    MATCH_MP_TAC(ISPECL
     [`integer_ring`; `free_module integer_ring (b:A->bool)`;
      `algebra_module (integer_ring,HA:A ring) (ring_of_int HA)`]
      FLAT_MODULE_ISOMORPHIC) THEN
    ASM_SIMP_TAC[ISOMORPHIC_MODULE_FREE_MODULE_BASIS; FLAT_MODULE_FREE_MODULE;
                 MODULE_FREE_MODULE]]);;

let HECKE_BASE_ALGEBRA_FINITE_FLAT = prove
 (`!(O:B ring) (HA:A ring).
        (?b. FINITE b /\
             module_basis integer_ring
               (algebra_module (integer_ring,HA) (ring_of_int HA)) b)
        ==> finite_algebra (O,hecke_base_algebra O HA)
              (tensor_ring_inl (integer_ring,O,HA)
                               (ring_of_int O,ring_of_int HA)) /\
            flat_algebra (O,hecke_base_algebra O HA)
              (tensor_ring_inl (integer_ring,O,HA)
                               (ring_of_int O,ring_of_int HA))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool`
    (MP_TAC o MATCH_MP INTEGER_BASIS_FINITE_FLAT_ALGEBRA)) THEN
  STRIP_TAC THEN REWRITE_TAC[hecke_base_algebra] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_ALGEBRA_BASE_CHANGE;
    MATCH_MP_TAC FLAT_ALGEBRA_BASE_CHANGE] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let HECKE_RESIDUAL_CHARACTER = prove
 (`!(O:B ring) (HA:A ring) (k:K ring) pl theta.
        ring_homomorphism(O,k) pl /\ ring_homomorphism(HA,k) theta
        ==> ring_homomorphism(hecke_base_algebra O HA,k)
                             (hecke_residual_character O HA k pl theta) /\
            (!c. c IN ring_carrier O
                 ==> hecke_residual_character O HA k pl theta
                       (tensor_ring_inl (integer_ring,O,HA)
                          (ring_of_int O,ring_of_int HA) c) = pl c) /\
            (!t. t IN ring_carrier HA
                 ==> hecke_residual_character O HA k pl theta
                       (tensor_ring_inr (integer_ring,O,HA)
                          (ring_of_int O,ring_of_int HA) t) = theta t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[hecke_base_algebra; hecke_residual_character] THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `HA:A ring`; `k:K ring`;
                 `ring_of_int (O:B ring)`; `ring_of_int (HA:A ring)`;
                 `ring_of_int (k:K ring)`; `pl:B->K`; `theta:A->K`]
    TENSOR_RING_LIFT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                algebra_homomorphism] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT];
    REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let HECKE_CHAR_KERNEL_MAXIMAL = prove
 (`!(O:B ring) (HA:A ring) (k:K ring) pl theta.
        residue_map (O,k) pl /\ ring_homomorphism(HA,k) theta
        ==> ring_epimorphism(hecke_base_algebra O HA,k)
                            (hecke_residual_character O HA k pl theta) /\
            maximal_ideal (hecke_base_algebra O HA)
                          (hecke_char_kernel O HA k pl theta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_epimorphism(O:B ring,k:K ring) pl /\ field k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; RESIDUE_MAP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`; `theta:A->K`]
    HECKE_RESIDUAL_CHARACTER) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ring_epimorphism]; STRIP_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[ring_epimorphism] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_epimorphism(O:B ring,k:K ring) pl` THEN
    REWRITE_TAC[ring_epimorphism; EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:K` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `tensor_ring_inl (integer_ring,O,HA:A ring)
                  (ring_of_int O,ring_of_int HA) (c:B)` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[hecke_base_algebra] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `O:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    REWRITE_TAC[hecke_char_kernel] THEN
    ASM_MESON_TAC[MAXIMAL_IDEAL_EPIMORPHISM_KERNEL]]);;

(* ------------------------------------------------------------------------- *)
(* Localizing at the kernel of an epimorphism f onto a field k: the          *)
(* complement of the kernel is a multiplicative system and f factors through *)
(* the localization (RING_LOCALIZATION_KERNEL_LIFT); if the localization is  *)
(* local, the factor is a residue map in the sense of FLT/artinlocal.ml      *)
(* (RING_LOCALIZATION_KERNEL_RESIDUE_MAP). Both are generic.                 *)
(* ------------------------------------------------------------------------- *)

let RING_LOCALIZATION_KERNEL_LIFT = prove
 (`!(r:A ring) (k:K ring) f.
        ring_epimorphism(r,k) f /\ field k
        ==> ring_multsys r (ring_carrier r DIFF ring_kernel (r,k) f) /\
            ?g. ring_homomorphism
                  (ring_localization r
                     (ring_carrier r DIFF ring_kernel (r,k) f),k) g /\
                !x. x IN ring_carrier r
                    ==> g(ring_fractionate r
                           (ring_carrier r DIFF ring_kernel (r,k) f) x) = f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_multsys (r:A ring) (ring_carrier r DIFF ring_kernel (r,k:K ring) f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC MAXIMAL_IMP_PRIME_IDEAL THEN
    MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHISM_KERNEL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC RING_LOCALIZATION_UNIVERSAL THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ring_epimorphism]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_DIFF; ring_kernel; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; ring_epimorphism]);;

let RING_LOCALIZATION_KERNEL_RESIDUE_MAP = prove
 (`!(r:A ring) (k:K ring) f g.
        ring_epimorphism(r,k) f /\ field k /\
        local_ring(ring_localization r
                     (ring_carrier r DIFF ring_kernel (r,k) f)) /\
        ring_homomorphism
          (ring_localization r (ring_carrier r DIFF ring_kernel (r,k) f),k)
          g /\
        (!x. x IN ring_carrier r
             ==> g(ring_fractionate r
                    (ring_carrier r DIFF ring_kernel (r,k) f) x) = f x)
        ==> residue_map
              (ring_localization r (ring_carrier r DIFF ring_kernel (r,k) f),k)
              g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = ring_carrier r DIFF ring_kernel (r:A ring,k:K ring) f` THEN
  SUBGOAL_THEN `ring_multsys (r:A ring) S` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_LOCALIZATION_KERNEL_LIFT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_epimorphism(ring_localization (r:A ring) S,k:K ring) g`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_epimorphism] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_epimorphism(r:A ring,k:K ring) f` THEN
    REWRITE_TAC[ring_epimorphism; EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:K` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_fractionate (r:A ring) S a` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESIDUE_MAP_EQ_FIELD] THEN
  X_GEN_TAC `x:(A#A->bool)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_kernel (ring_localization (r:A ring) S,k:K ring) g =
                {y | y IN ring_carrier (ring_localization r S) /\
                     ~ring_unit (ring_localization r S) y}`
  MP_TAC THENL
   [MP_TAC(ISPECL [`ring_localization (r:A ring) S`;
                   `ring_kernel (ring_localization (r:A ring) S,k:K ring) g`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHISM_KERNEL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[EXTENSION; ring_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:(A#A->bool)`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The local Hecke algebra T_m = hecke_local_algebra O HA k pl theta, the    *)
(* localization of O (x) HA at the complement of the kernel of the residual  *)
(* character, with the structure map hecke_local_structure : O -> T_m, the   *)
(* map hecke_local_projection : HA -> T_m and the residue map                *)
(* hecke_local_residue : T_m -> k (HECKE_LOCAL_ALGEBRA_RESIDUE;              *)
(* HECKE_LOCAL_ALGEBRA_RESIDUE_PI and                                        *)
(* HECKE_LOCAL_ALGEBRA_RESIDUE_SURJECTIVE). When O is Noetherian and         *)
(* complete for the kernel of pl, T_m has the ring shape of                  *)
(* FLT/twepsilon.ml (HECKE_LOCAL_ALGEBRA_STRUCTURE): a residue map           *)
(* compatible with O, Noetherian, adically complete for the kernel of the    *)
(* residue map, and a finite O-basis, by                                     *)
(* FINITE_ALGEBRA_COMPLETE_LOCAL_DECOMPOSITION and                           *)
(* FLAT_FINITE_ALGEBRA_NOETHERIAN_LOCAL_FREE.                                *)
(* ------------------------------------------------------------------------- *)

let hecke_local_algebra = new_definition
 `hecke_local_algebra (O:B ring) (HA:A ring) (k:K ring) (pl:B->K)
                      (theta:A->K) =
    ring_localization (hecke_base_algebra O HA)
      (ring_carrier (hecke_base_algebra O HA) DIFF
       hecke_char_kernel O HA k pl theta)`;;

let hecke_local_structure = new_definition
 `hecke_local_structure (O:B ring) (HA:A ring) (k:K ring) (pl:B->K)
                        (theta:A->K) =
    ring_fractionate (hecke_base_algebra O HA)
      (ring_carrier (hecke_base_algebra O HA) DIFF
       hecke_char_kernel O HA k pl theta) o
    tensor_ring_inl (integer_ring,O,HA) (ring_of_int O,ring_of_int HA)`;;

let hecke_local_projection = new_definition
 `hecke_local_projection (O:B ring) (HA:A ring) (k:K ring) (pl:B->K)
                         (theta:A->K) =
    ring_fractionate (hecke_base_algebra O HA)
      (ring_carrier (hecke_base_algebra O HA) DIFF
       hecke_char_kernel O HA k pl theta) o
    tensor_ring_inr (integer_ring,O,HA) (ring_of_int O,ring_of_int HA)`;;

let hecke_local_residue = new_definition
 `hecke_local_residue (O:B ring) (HA:A ring) (k:K ring) (pl:B->K)
                      (theta:A->K) =
    @g. ring_homomorphism(hecke_local_algebra O HA k pl theta,k) g /\
        !x. x IN ring_carrier (hecke_base_algebra O HA)
            ==> g(ring_fractionate (hecke_base_algebra O HA)
                   (ring_carrier (hecke_base_algebra O HA) DIFF
                    hecke_char_kernel O HA k pl theta) x) =
                hecke_residual_character O HA k pl theta x`;;

let HECKE_LOCAL_ALGEBRA_RESIDUE = prove
 (`!(O:B ring) (HA:A ring) (k:K ring) (pl:B->K) (theta:A->K).
        residue_map (O,k) pl /\ ring_homomorphism(HA,k) theta
        ==> ring_homomorphism(hecke_local_algebra O HA k pl theta,k)
                             (hecke_local_residue O HA k pl theta) /\
            (!c. c IN ring_carrier O
                 ==> hecke_local_residue O HA k pl theta
                       (hecke_local_structure O HA k pl theta c) = pl c) /\
            (!t. t IN ring_carrier HA
                 ==> hecke_local_residue O HA k pl theta
                       (hecke_local_projection O HA k pl theta t) = theta t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`; `theta:A->K`]
    HECKE_CHAR_KERNEL_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`; `theta:A->K`]
    HECKE_RESIDUAL_CHARACTER) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[residue_map; ring_epimorphism]; STRIP_TAC] THEN
  SUBGOAL_THEN `field (k:K ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RESIDUE_MAP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(hecke_local_algebra O HA k pl theta,k:K ring)
                     (hecke_local_residue (O:B ring) (HA:A ring) k pl theta) /\
    (!x. x IN ring_carrier (hecke_base_algebra O HA)
         ==> hecke_local_residue O HA k pl theta
               (ring_fractionate (hecke_base_algebra O HA)
                  (ring_carrier (hecke_base_algebra O HA) DIFF
                   hecke_char_kernel O HA k pl theta) x) =
             hecke_residual_character O HA k (pl:B->K) (theta:A->K) x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[hecke_local_residue] THEN CONV_TAC SELECT_CONV THEN
    REWRITE_TAC[hecke_local_algebra; hecke_char_kernel] THEN
    MP_TAC(ISPECL [`hecke_base_algebra (O:B ring) (HA:A ring)`; `k:K ring`;
                   `hecke_residual_character (O:B ring) (HA:A ring) (k:K ring)
                      pl theta`] RING_LOCALIZATION_KERNEL_LIFT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hecke_local_structure; hecke_local_projection; o_THM] THEN
  SUBGOAL_THEN
   `ring_homomorphism(O:B ring,hecke_base_algebra O HA)
      (tensor_ring_inl (integer_ring,O,HA:A ring)
         (ring_of_int O,ring_of_int HA)) /\
    ring_homomorphism(HA:A ring,hecke_base_algebra O HA)
      (tensor_ring_inr (integer_ring,O:B ring,HA)
         (ring_of_int O,ring_of_int HA))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[hecke_base_algebra] THEN
    SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
             RING_HOMOMORPHISM_TENSOR_RING_INR;
             RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  (W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) (ASSUME
    `!x. x IN ring_carrier (hecke_base_algebra O HA)
         ==> hecke_local_residue O HA k pl theta
               (ring_fractionate (hecke_base_algebra O HA)
                  (ring_carrier (hecke_base_algebra O HA) DIFF
                   hecke_char_kernel O HA k pl theta) x) =
             hecke_residual_character (O:B ring) (HA:A ring) (k:K ring)
               (pl:B->K) (theta:A->K) x`) (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]));;

let HECKE_LOCAL_ALGEBRA_RESIDUE_SURJECTIVE = prove
 (`!(O:B ring) (HA:A ring) (k:K ring) (pl:B->K) (theta:A->K).
        residue_map (O,k) pl /\ ring_homomorphism(HA,k) theta
        ==> IMAGE (hecke_local_residue O HA k pl theta o
                   hecke_local_structure O HA k pl theta)
                  (ring_carrier O) =
            ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`; `theta:A->K`]
    HECKE_LOCAL_ALGEBRA_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `IMAGE (pl:B->K) (ring_carrier O)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN ASM_MESON_TAC[];
    ASM_SMT_TAC[residue_map; ring_epimorphism]]);;

let HECKE_LOCAL_ALGEBRA_STRUCTURE = prove
 (`!(O:B ring) (HA:A ring) (k:K ring) (pl:B->K) (theta:A->K).
        residue_map (O,k) pl /\ noetherian_ring O /\
        adically_complete O (ring_kernel (O,k) pl) /\
        ring_homomorphism(HA,k) theta /\
        (?b. FINITE b /\
             module_basis integer_ring
               (algebra_module (integer_ring,HA) (ring_of_int HA)) b)
        ==> residue_map (hecke_local_algebra O HA k pl theta,k)
                        (hecke_local_residue O HA k pl theta) /\
            ring_homomorphism(O,hecke_local_algebra O HA k pl theta)
                             (hecke_local_structure O HA k pl theta) /\
            (!c. c IN ring_carrier O
                 ==> hecke_local_residue O HA k pl theta
                       (hecke_local_structure O HA k pl theta c) = pl c) /\
            noetherian_ring (hecke_local_algebra O HA k pl theta) /\
            adically_complete (hecke_local_algebra O HA k pl theta)
              (ring_kernel (hecke_local_algebra O HA k pl theta,k)
                           (hecke_local_residue O HA k pl theta)) /\
            (?s. FINITE s /\
                 module_basis O
                   (ring_additive_group (hecke_local_algebra O HA k pl theta),
                    \c t. ring_mul (hecke_local_algebra O HA k pl theta)
                            (hecke_local_structure O HA k pl theta c) t) s) /\
            ring_homomorphism(HA,hecke_local_algebra O HA k pl theta)
                             (hecke_local_projection O HA k pl theta) /\
            (!t. t IN ring_carrier HA
                 ==> hecke_local_residue O HA k pl theta
                       (hecke_local_projection O HA k pl theta t) = theta t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`] HECKE_BASE_ALGEBRA_FINITE_FLAT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`; `theta:A->K`]
    HECKE_CHAR_KERNEL_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`; `theta:A->K`]
    HECKE_RESIDUAL_CHARACTER) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[residue_map; ring_epimorphism]; STRIP_TAC] THEN
  SUBGOAL_THEN `field (k:K ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RESIDUE_MAP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(hecke_local_algebra O HA k pl theta,k:K ring)
                     (hecke_local_residue (O:B ring) (HA:A ring) k pl theta) /\
    (!x. x IN ring_carrier (hecke_base_algebra O HA)
         ==> hecke_local_residue O HA k pl theta
               (ring_fractionate (hecke_base_algebra O HA)
                  (ring_carrier (hecke_base_algebra O HA) DIFF
                   hecke_char_kernel O HA k pl theta) x) =
             hecke_residual_character O HA k (pl:B->K) (theta:A->K) x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[hecke_local_residue] THEN CONV_TAC SELECT_CONV THEN
    REWRITE_TAC[hecke_local_algebra; hecke_char_kernel] THEN
    MP_TAC(ISPECL [`hecke_base_algebra (O:B ring) (HA:A ring)`; `k:K ring`;
                   `hecke_residual_character (O:B ring) (HA:A ring) (k:K ring)
                      pl theta`] RING_LOCALIZATION_KERNEL_LIFT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `hecke_base_algebra (O:B ring) (HA:A ring)`;
               `tensor_ring_inl (integer_ring,O:B ring,HA:A ring)
                  (ring_of_int O,ring_of_int HA)`;
               `ring_kernel (O:B ring,k:K ring) pl`]
    FINITE_ALGEBRA_COMPLETE_LOCAL_DECOMPOSITION) THEN
  ASM_SIMP_TAC[RESIDUE_MAP_MAXIMAL_IDEAL] THEN
  DISCH_THEN(MP_TAC o SPEC
    `hecke_char_kernel (O:B ring) (HA:A ring) (k:K ring) pl theta` o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hecke_char_kernel; hecke_local_algebra]) THEN
  REWRITE_TAC[hecke_local_algebra; hecke_local_structure;
              hecke_local_projection; hecke_char_kernel] THEN
  ABBREV_TAC `pT = hecke_local_residue (O:B ring) (HA:A ring) (k:K ring)
                     pl theta` THEN
  ABBREV_TAC `chi = hecke_residual_character (O:B ring) (HA:A ring)
                      (k:K ring) pl theta` THEN
  ABBREV_TAC `BA = hecke_base_algebra (O:B ring) (HA:A ring)` THEN
  ABBREV_TAC `S = ring_carrier (BA:((B#A->int)->bool) ring) DIFF
                  ring_kernel (BA,k:K ring) (chi:((B#A->int)->bool)->K)` THEN
  SUBGOAL_THEN `ring_multsys BA (S:((B#A->int)->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MP_TAC(ISPECL
     [`BA:((B#A->int)->bool) ring`; `k:K ring`; `chi:((B#A->int)->bool)->K`]
      RING_LOCALIZATION_KERNEL_LIFT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(O:B ring,BA)
      (tensor_ring_inl (integer_ring,O,HA:A ring)
         (ring_of_int O,ring_of_int HA)) /\
    ring_homomorphism(HA:A ring,BA)
      (tensor_ring_inr (integer_ring,O:B ring,HA)
         (ring_of_int O,ring_of_int HA)) /\
    ring_homomorphism(BA,ring_localization BA S)
      (ring_fractionate BA (S:((B#A->int)->bool)->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE] THEN EXPAND_TAC "BA" THEN
    REWRITE_TAC[hecke_base_algebra] THEN
    SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
             RING_HOMOMORPHISM_TENSOR_RING_INR;
             RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `residue_map (ring_localization BA S,k:K ring)
      (pT:((((B#A->int)->bool)#((B#A->int)->bool)->bool)->K))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC RING_LOCALIZATION_KERNEL_RESIDUE_MAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(O:B ring,ring_localization BA S)
      (ring_fractionate BA (S:((B#A->int)->bool)->bool) o
       tensor_ring_inl (integer_ring,O,HA:A ring)
         (ring_of_int O,ring_of_int HA)) /\
    ring_homomorphism(HA:A ring,ring_localization BA S)
      (ring_fractionate BA (S:((B#A->int)->bool)->bool) o
       tensor_ring_inr (integer_ring,O:B ring,HA)
         (ring_of_int O,ring_of_int HA))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `BA:((B#A->int)->bool) ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[o_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `tensor_ring_inl (integer_ring,O:B ring,HA:A ring)
        (ring_of_int O,ring_of_int HA) c IN ring_carrier BA`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `ring_kernel (ring_localization (BA:((B#A->int)->bool) ring)
                    (S:((B#A->int)->bool)->bool),k:K ring)
                  (pT:((((B#A->int)->bool)#((B#A->int)->bool)->bool)->K)) =
      {x | x IN ring_carrier (ring_localization BA S) /\
           ~ring_unit (ring_localization BA S) x}`
    SUBST1_TAC THENL
     [MP_TAC(ASSUME
       `residue_map (ring_localization (BA:((B#A->int)->bool) ring)
                      (S:((B#A->int)->bool)->bool),k:K ring)
          (pT:((((B#A->int)->bool)#((B#A->int)->bool)->bool)->K))`) THEN
      SIMP_TAC[residue_map];
      ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `local_ring (O:B ring)` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `flat_algebra(O:B ring,ring_localization BA S)
        (ring_fractionate BA (S:((B#A->int)->bool)->bool) o
         tensor_ring_inl (integer_ring,O,HA:A ring)
           (ring_of_int O,ring_of_int HA))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FLAT_ALGEBRA_TRANS THEN
      EXISTS_TAC `BA:((B#A->int)->bool) ring` THEN
      ASM_SIMP_TAC[FLAT_ALGEBRA_LOCALIZATION];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`O:B ring`;
      `ring_localization (BA:((B#A->int)->bool) ring)
                         (S:((B#A->int)->bool)->bool)`;
      `ring_fractionate (BA:((B#A->int)->bool) ring)
                        (S:((B#A->int)->bool)->bool) o
       tensor_ring_inl (integer_ring,O:B ring,HA:A ring)
         (ring_of_int O,ring_of_int HA)`]
      FLAT_FINITE_ALGEBRA_NOETHERIAN_LOCAL_FREE) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[finite_algebra; flat_algebra]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[algebra_module; o_THM]];
    X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `tensor_ring_inr (integer_ring,O:B ring,HA:A ring)
        (ring_of_int O,ring_of_int HA) t IN ring_carrier BA`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]]]);;
