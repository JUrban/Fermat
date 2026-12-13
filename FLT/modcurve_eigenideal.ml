(* ========================================================================= *)
(* Eigen-ideals of the Hecke algebra (eigen_ideal, eisenstein_system and     *)
(* eisenstein_ideal with their lemmas MEM_EIGEN_IDEAL_IFF,                   *)
(* EISENSTEIN_SYSTEM_OF_DVD and EISENSTEIN_SYSTEM_OF_NOT_DVD) and the        *)
(* theorems HECKE_ALG_SMUL_COMM_OF_FORALL_GEN, EIGEN_IDEAL_IS_MAXIMAL,       *)
(* EXISTS_SUB_C_MEM_EISENSTEIN_IDEAL and                                     *)
(* EXISTS_RING_HOMOMORPHISM_ZMOD_OF_EISENSTEIN_INJECTIVE.                    *)
(* The file needs                                                            *)
(* FLT/modcurve_eisannihil.ml (hecke_gen, and through it Library/modules.ml  *)
(* and FLT/mf_heckeproj.ml with hecke_alg).                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 7 theorems of this file are kept.    *)

needs "FLT/modcurve_eisannihil.ml";;

(* ------------------------------------------------------------------------- *)
(* eigen_ideal: the kernel of the evaluation of hecke_alg = Z[X_l : l prime] *)
(* at a system a of eigenvalues in a ring k; a is a function on num and the  *)
(* theorems assume a l IN ring_carrier k for prime l.                        *)
(* ------------------------------------------------------------------------- *)

let eigen_ideal = new_definition
 `eigen_ideal (k:K ring) (a:num->K) =
        ring_kernel (hecke_alg,k)
                    (poly_extend (integer_ring,k) (ring_of_int k) a)`;;

(* ------------------------------------------------------------------------- *)
(* eisenstein_system: the Eisenstein eigenvalues, 1 at the primes            *)
(* dividing N and 1 + l at the others.                                       *)
(* ------------------------------------------------------------------------- *)

let eisenstein_system = new_definition
 `eisenstein_system (N:num) (l:num) =
        if l divides N then &1 else &1 + &l:int`;;

(* ------------------------------------------------------------------------- *)
(* eisenstein_ideal: the eigen-ideal of the Eisenstein system in             *)
(* the integers.                                                             *)
(* ------------------------------------------------------------------------- *)

let eisenstein_ideal = new_definition
 `eisenstein_ideal N = eigen_ideal integer_ring (eisenstein_system N)`;;

(* ------------------------------------------------------------------------- *)
(* MEM_EIGEN_IDEAL_IFF.                                                      *)
(* ------------------------------------------------------------------------- *)

let MEM_EIGEN_IDEAL_IFF = prove
 (`!(k:K ring) a t.
    t IN ring_carrier hecke_alg
    ==> (t IN eigen_ideal k a <=>
         poly_extend (integer_ring,k) (ring_of_int k) a t = ring_0 k)`,
  SIMP_TAC[eigen_ideal; ring_kernel; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* EISENSTEIN_SYSTEM_OF_NOT_DVD.                                             *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_SYSTEM_OF_NOT_DVD = prove
 (`!N l. ~((l:num) divides N) ==> eisenstein_system N l = &1 + &l`,
  SIMP_TAC[eisenstein_system]);;

(* ------------------------------------------------------------------------- *)
(* HECKE_ALG_SMUL_COMM_OF_FORALL_GEN: a group homomorphism of                *)
(* hecke_alg-modules that commutes with every generator X_l commutes with    *)
(* every Hecke operator. Proof: induction over the polynomial ring           *)
(* (constants act as integer multiples).                                     *)
(* ------------------------------------------------------------------------- *)

let HECKE_ALG_SMUL_COMM_OF_FORALL_GEN = prove
 (`!G (e:((num->num)->int)->B->B) G' (e':((num->num)->int)->C->C) sp t x.
    module hecke_alg (G:B group,e) /\ module hecke_alg (G':C group,e') /\
    group_homomorphism (G,G') sp /\
    (!q x. prime q /\ x IN group_carrier G
           ==> sp (e (hecke_gen q) x) = e' (hecke_gen q) (sp x)) /\
    t IN ring_carrier hecke_alg /\ x IN group_carrier G
    ==> sp (e t x) = e' t (sp x)`,
  let pc = REWRITE_RULE[INTEGER_RING_OF_INT; I_THM; GSYM hecke_alg]
   (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ISPECL [`integer_ring`; `{l:num | prime l}`]
             RING_HOMOMORPHISM_POLY_CONST))
  and m1 = ASSUME `module hecke_alg (G:B group,e:((num->num)->int)->B->B)`
  and m2 = ASSUME `module hecke_alg (G':C group,e':((num->num)->int)->C->C)` in
  let mr r = [MATCH_MP r m1; MATCH_MP r m2] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!a:B. a IN group_carrier G ==> (sp:B->C) a IN group_carrier G') /\
    (!a b. a IN group_carrier G /\ b IN group_carrier G
           ==> sp (group_mul G a b) = group_mul G' (sp a) (sp b))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg
        ==> t IN ring_carrier hecke_alg /\
            !z:B. z IN group_carrier G ==> (sp:B->C) (e t z) = e' t (sp z)`
   (fun th -> ASM_MESON_TAC[th]) THEN
  REWRITE_TAC[hecke_alg] THEN MATCH_MP_TAC POLY_RING_INDUCT THEN
  REWRITE_TAC[GSYM hecke_alg; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC([pc; RING_OF_INT; GROUP_HOMOMORPHISM_ZPOW] @
                 mr MODULE_OF_INT_SMUL);
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[hecke_alg; POLY_VAR; IN_ELIM_THM];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `z:B`]) THEN
      ASM_REWRITE_TAC[hecke_gen]];
    MAP_EVERY X_GEN_TAC [`u:(num->num)->int`; `v:(num->num)->int`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC([RING_ADD] @ mr MODULE_ADD_SMUL @
                                 mr MODULE_SMUL);
    MAP_EVERY X_GEN_TAC [`u:(num->num)->int`; `v:(num->num)->int`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC([RING_MUL] @ mr MODULE_MUL_SMUL @
                                 mr MODULE_SMUL)]);;

