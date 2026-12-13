(* ========================================================================= *)
(* Three small lemmas on modules with a finite basis and on reductions of    *)
(* lifts of a representation.                                                *)
(*                                                                           *)
(*  ML_FREE_OF_TWO_COPIES                                                    *)
(*      a module isomorphic to the product of two copies of a module with a  *)
(*      finite basis has a finite basis                                      *)
(*  ML_RT_ARTINIAN_QUOTIENT_POW                                              *)
(*      for a noetherian local algebra a over l with the residue field of l: *)
(*      the quotient of a by a power of its maximal ideal is an Artinian     *)
(*      local algebra over l                                                 *)
(*  ML_RT_REDUCTION_LIFT                                                     *)
(*      for a representation into GL_n(a) that lifts r along p : a -> k and  *)
(*      an ideal j inside the kernel of p: its reduction modulo j is a       *)
(*      representation into GL_n(a / j) that lifts r                         *)
(*                                                                           *)
(* The theorems are those of FLT/ml_rt_ladder.ml, with the same names,       *)
(* statements and proofs; here they need the files on Artinian local         *)
(* algebras and on matrices over quotient rings only.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let ml_rt_small_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/artinlocal.ml";;
type_invention_error := false;;
needs "FLT/matrixdeformations.ml";;
type_invention_error := false;;
needs "FLT/schlessinger.ml";;
type_invention_error := false;;
needs "FLT/universalrep.ml";;
type_invention_error := ml_rt_small_saved_tie;;

let ml_rt_small_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The quotient of a noetherian local l-algebra by a power of its maximal    *)
(* ideal as an Artinian local algebra: the power is an ideal inside the      *)
(* maximal ideal, and the quotient is Artinian local.                        *)
(* ------------------------------------------------------------------------- *)

let ML_RT_ARTINIAN_QUOTIENT_POW = prove
 (`!(l:L ring) (k:K ring) (pl:L->K) (a:A ring) (h:L->A) (p:A->K) n.
        residue_map (l,k) pl /\ residue_map (a,k) p /\ noetherian_ring a /\
        ring_homomorphism (l,a) h /\
        (!x. x IN ring_carrier l ==> p (h x) = pl x)
        ==> ring_ideal a (ideal_pow a (ring_kernel (a,k) p) (SUC n)) /\
            ideal_pow a (ring_kernel (a,k) p) (SUC n) SUBSET
            ring_kernel (a,k) p /\
            artinian_local_algebra (l,k,pl)
             (quotient_ring a (ideal_pow a (ring_kernel (a,k) p) (SUC n)),
              ring_coset a (ideal_pow a (ring_kernel (a,k) p) (SUC n)) o h,
              ring_quotient_lift a
                (ideal_pow a (ring_kernel (a,k) p) (SUC n)) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `local_ring (a:A ring) /\
    maximal_ideal a (ring_kernel (a,k:K ring) (p:A->K)) /\
    ring_ideal a (ring_kernel (a,k) p) /\
    ring_homomorphism (a,k) p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RESIDUE_MAP_MAXIMAL_IDEAL;
                 RESIDUE_MAP_IMP_RING_HOMOMORPHISM] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RESIDUE_MAP_IMP_LOCAL_RING];
      MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
      ASM_SIMP_TAC[RESIDUE_MAP_IMP_RING_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_pow a (ring_kernel (a,k:K ring) (p:A->K)) (SUC n) SUBSET
    ring_kernel (a:A ring,k) p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `ring_kernel (a:A ring,k:K ring) (p:A->K)`;
                   `1`; `SUC n`] IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IMP_SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  MATCH_MP_TAC ARTINIAN_LOCAL_ALGEBRA_ARTINIAN_QUOTIENT THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  MATCH_MP_TAC ARTINIAN_QUOTIENT_RING_LOCAL_POW THEN
  MAP_EVERY EXISTS_TAC
   [`ring_kernel (a:A ring,k:K ring) (p:A->K)`; `SUC n`] THEN
  ASM_REWRITE_TAC[SUBSET_REFL; RING_IDEAL_IDEAL_POW]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of a representation modulo an ideal inside the kernel of    *)
(* the residue map: a homomorphism into GL_n of the quotient ring whose      *)
(* matrices map to those of the residual representation.                     *)
(* ------------------------------------------------------------------------- *)

let ML_RT_REDUCTION_LIFT = prove
 (`!(G:H group) (k:K ring) (r:H->K^N^N) (a:A ring) (p:A->K) j
    (ra:H->A^N^N).
        ring_homomorphism (a,k) p /\ ring_ideal a j /\
        j SUBSET ring_kernel (a,k) p /\
        group_homomorphism (G,general_linear_group a) ra /\
        (!g. g IN group_carrier G ==> ring_matrix_map p (ra g) = r g)
        ==> group_homomorphism (G,general_linear_group (quotient_ring a j))
              (\g. ring_matrix_map (ring_coset a j) (ra g)) /\
            (!g. g IN group_carrier G
                 ==> ring_matrix_map (ring_quotient_lift a j p)
                       (ring_matrix_map (ring_coset a j) (ra g)) = r g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `ring_matrix_map (p:A->K) ((ra:H->A^N^N) g)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `a:A ring` THEN CONJ_TAC THENL
     [MP_TAC(ASSUME
       `group_homomorphism (G:H group,general_linear_group (a:A ring))
                           (ra:H->A^N^N)`) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `j:A->bool`; `p:A->K`]
        RING_QUOTIENT_LIFT) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MP_TAC(ASSUME
         `(j:A->bool) SUBSET ring_kernel (a:A ring,k:K ring) p`) THEN
        REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN SIMP_TAC[];
        SIMP_TAC[]]]]);;

the_interface := ml_rt_small_saved_interface;;
type_invention_error := ml_rt_small_saved_tie;;
