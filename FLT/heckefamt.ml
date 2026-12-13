(* ========================================================================= *)
(* The Hecke families of T_l and of the diamonds. Gamma_H(M) embeds in GL2   *)
(* over the reals by iota = entrywise real_of_int, an injective              *)
(* homomorphism, and alpha = diag(1,l). The left cosets X of Gamma_H(M) n    *)
(* Gamma^0(l) in Gamma_H(M), with delta X = iota(alpha r(X)^-1) for the      *)
(* chosen representative r(X), act X g = g^-1 X and eta X g =                *)
(* cohcarrier_conj_upper l (t(g, g^-1 X)), form a distinct Hecke family      *)
(* whose operator is T_l; alpha Gamma_H(M) lies in the union of its cosets.  *)
(* For s in Gamma_0(M) the singleton {s} with delta = iota, the trivial      *)
(* action and conjugation by s is a family whose operator is                 *)
(* cohcarrier_diamond_raw s. The file needs FLT/heckefamily.ml,              *)
(* FLT/cohlower.ml, FLT/cohcarrier_base.ml and                               *)
(* FLT/cohcarrier_calculus.ml.                                               *)
(*                                                                           *)
(*   cohcarrier_iota_q and COHCARRIER_IOTA_Q_MONOMORPHISM: the embedding.    *)
(*                                                                           *)
(*   cohcarrier_alpha_z and COHCARRIER_ALPHA_Z_MUL_CONJ_UPPER: alpha.        *)
(*                                                                           *)
(*   cohcarrier_famt_cosets, cohcarrier_famt_delta, cohcarrier_famt_act,     *)
(*   cohcarrier_famt_eta, COHCARRIER_FAMT_HECKE_FAMILY,                      *)
(*   COHCARRIER_FAMT_DISTINCT, COHCARRIER_HECKE_T_EQ_FAMT and                *)
(*   COHCARRIER_FAMT_COVER: the family of T_l.                               *)
(*                                                                           *)
(*   COHCARRIER_FAMD_HECKE_FAMILY and COHCARRIER_DIAMOND_RAW_EQ_FAMD: the    *)
(*   families of the diamonds.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 19 theorems of this file are kept.  *)

needs "FLT/heckefamily.ml";;
needs "FLT/cohlower.ml";;
needs "FLT/cohcarrier_base.ml";;
needs "FLT/cohcarrier_calculus.ml";;

(* ------------------------------------------------------------------------- *)
(* The embedding. Every integer matrix is a ring matrix                      *)
(* (RING_MATRIX_INTEGER_RING), and real_of_int is a ring monomorphism from   *)
(* the integers to the reals (RING_MONOMORPHISM_REAL_OF_INT).                *)
(* cohcarrier_iota_q: the entrywise real_of_int on 2 x 2 matrices; it turns  *)
(* products of integer matrices into products in GL2 over the reals          *)
(* (COHCARRIER_IOTA_Q_MUL), is injective (COHCARRIER_IOTA_Q_EQ), lands in    *)
(* GL2 exactly for nonzero determinant (COHCARRIER_IOTA_Q_IN_GL), and so is  *)
(* a group monomorphism on Gamma_H(M) (COHCARRIER_IOTA_Q_MONOMORPHISM). Only *)
(* injectivity and the group structure are used.                             *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_INTEGER_RING = prove
 (`!m:int^N^M. ring_matrix integer_ring m`,
  REWRITE_TAC[ring_matrix; INTEGER_RING; IN_UNIV]);;

let RING_MONOMORPHISM_REAL_OF_INT = prove
 (`ring_monomorphism(integer_ring,real_ring) real_of_int`,
  REWRITE_TAC[ring_monomorphism; RING_HOMOMORPHISM; INTEGER_RING;
              REAL_RING_CLAUSES; SUBSET_UNIV; IN_UNIV; int_add_th; int_mul_th;
              int_of_num_th; GSYM int_eq]);;

let cohcarrier_iota_q = new_definition
 `cohcarrier_iota_q (m:int^2^2) = ring_matrix_map real_of_int m:real^2^2`;;

let COHCARRIER_IOTA_Q_MUL = prove
 (`!x y:int^2^2.
        cohcarrier_iota_q (ring_matrix_mul integer_ring x y) =
        group_mul (general_linear_group real_ring)
          (cohcarrier_iota_q x) (cohcarrier_iota_q y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_iota_q; GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
  REWRITE_TAC[RING_MATRIX_INTEGER_RING] THEN
  MESON_TAC[RING_MONOMORPHISM_REAL_OF_INT; ring_monomorphism]);;

let COHCARRIER_IOTA_Q_EQ = prove
 (`!x y:int^2^2. cohcarrier_iota_q x = cohcarrier_iota_q y <=> x = y`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[cohcarrier_iota_q] THEN
  DISCH_TAC THEN MATCH_MP_TAC(ISPECL [`integer_ring`; `real_ring`;
    `real_of_int`] RING_MATRIX_MAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[RING_MATRIX_INTEGER_RING; RING_MONOMORPHISM_REAL_OF_INT]);;

let COHCARRIER_IOTA_Q_IN_GL = prove
 (`!x:int^2^2.
        cohcarrier_iota_q x IN
        group_carrier(general_linear_group real_ring) <=>
        ~(ring_matrix_det integer_ring x = &0)`,
  GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; cohcarrier_iota_q] THEN
  MP_TAC(CONJUNCT1(REWRITE_RULE[ring_monomorphism]
    RING_MONOMORPHISM_REAL_OF_INT)) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_INTEGER_RING;
    ISPECL [`integer_ring`; `real_ring`; `real_of_int`] RING_MATRIX_MAP;
    ISPECL [`integer_ring`; `real_ring`; `real_of_int`]
      RING_MATRIX_DET_MAP] THEN
  SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[int_eq; int_of_num_th]);;

let COHCARRIER_IOTA_Q_MONOMORPHISM = prove
 (`!M (H:int->bool).
        H subgroup_of unit_group(integer_mod_ring M)
        ==> group_monomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H),
              general_linear_group real_ring) cohcarrier_iota_q`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; COHCARRIER_IOTA_Q_EQ] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; COHCARRIER_IOTA_Q_MUL] THEN
  REWRITE_TAC[COHCARRIER_IOTA_Q_IN_GL] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  MP_TAC THENL
   [ASM_SMT_TAC[COHCARRIER_GAMMA_H_SUBGROUP; subgroup_of; SUBSET];
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; INTEGER_RING] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* alpha. cohcarrier_alpha_z l = diag(1,l), of determinant l                 *)
(* (COHCARRIER_ALPHA_Z_DET). For t with l dividing its upper right entry,    *)
(* alpha t = (cohcarrier_conj_upper l t) alpha                               *)
(* (COHCARRIER_ALPHA_Z_MUL_CONJ_UPPER), and alpha m = e alpha forces l to    *)
(* divide the upper right entry of m, which is l times that of e             *)
(* (COHCARRIER_ALPHA_Z_MUL_EQ_DIVIDES).                                      *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_alpha_z = new_definition
 `cohcarrier_alpha_z l = ring_mat2 (&1) (&0) (&0) (&l):int^2^2`;;

let COHCARRIER_ALPHA_Z_DET = prove
 (`!l. ring_matrix_det integer_ring (cohcarrier_alpha_z l) = &l`,
  SIMP_TAC[cohcarrier_alpha_z; RING_MATRIX_DET_MAT2; INTEGER_RING; IN_UNIV;
           ring_sub] THEN
  INT_ARITH_TAC);;

let COHCARRIER_ALPHA_Z_MUL_CONJ_UPPER = prove
 (`!l t:int^2^2.
        ~(l = 0) /\ &l divides t$1$2
        ==> ring_matrix_mul integer_ring (cohcarrier_alpha_z l) t =
            ring_matrix_mul integer_ring (cohcarrier_conj_upper l t)
              (cohcarrier_alpha_z l)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              COHCARRIER_CONJ_UPPER_MAT2; cohcarrier_alpha_z] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `beta:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides]) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_RING; IN_UNIV; RING_MAT2_EQ] THEN
  INT_ARITH_TAC);;

let COHCARRIER_ALPHA_Z_MUL_EQ_DIVIDES = prove
 (`!l m e:int^2^2.
        ring_matrix_mul integer_ring (cohcarrier_alpha_z l) m =
        ring_matrix_mul integer_ring e (cohcarrier_alpha_z l)
        ==> &l divides m$1$2`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; cohcarrier_alpha_z; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_RING; IN_UNIV; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[int_divides] THEN
  EXISTS_TAC `b':int` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `b':int`)) (concl th))) THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The family of T_l. LEFT_COSETS_LEFT_MUL_INV: g^-1 X is again a left coset *)
(* and g(g^-1 X) = X. cohcarrier_famt_cosets M H l: the left cosets of       *)
(* Gamma_H(M) n Gamma^0(l) in Gamma_H(M), the index set of                   *)
(* cohcarrier_hecke_t; cohcarrier_famt_delta l X = iota(alpha r(X)^-1) with  *)
(* r(X) = @y. y IN X; cohcarrier_famt_act M H X g = g^-1 X;                  *)
(* cohcarrier_famt_eta M H l X g = cohcarrier_conj_upper l (t(g, g^-1 X)), t *)
(* the transfer element. COHCARRIER_FAMT_COSETS collects the coset facts.    *)
(* COHCARRIER_FAMT_HECKE_FAMILY: the transport law is alpha r(X)^-1 g =      *)
(* (cohcarrier_conj_upper l t) alpha r(g^-1 X)^-1, from r(X) t = g r(g^-1 X) *)
(* (GROUP_TRANSFER_ELEMENT) and alpha t = (cohcarrier_conj_upper l t) alpha. *)
(* COHCARRIER_FAMT_DISTINCT: alpha r(X)^-1 = e alpha r(X')^-1 gives alpha    *)
(* (r(X)^-1 r(X')) = e alpha, so r(X)^-1 r(X') lies in Gamma^0(l) and X =    *)
(* X'. COHCARRIER_HECKE_T_EQ_FAMT: T_l f g is the operator of the family at  *)
(* g, reindexing the cosets by X |-> g^-1 X (GROUP_SUM_IMAGE; the group      *)
(* abelian). COHCARRIER_FAMT_COVER: for h in Gamma_H(M), alpha h =           *)
(* (cohcarrier_conj_upper l u) alpha r(X)^-1 with X = h^-1 (Gamma_H(M) n     *)
(* Gamma^0(l)) and u = h r(X) in that group. The cosets are left cosets as   *)
(* in cohcarrier_hecke_t, whence the inverses.                               *)
(* ------------------------------------------------------------------------- *)

let LEFT_COSETS_LEFT_MUL_INV = prove
 (`!G h X (g:A).
        h subgroup_of G /\ g IN group_carrier G /\
        X IN {left_coset G x h |x| x IN group_carrier G}
        ==> left_coset G (group_inv G g) X IN
            {left_coset G x h |x| x IN group_carrier G} /\
            left_coset G g (left_coset G (group_inv G g) X) = X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `group_inv G (g:A)`]
    LEFT_COSETS_LEFT_MUL) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `X IN {left_coset G x h |x| x IN group_carrier (G:A group)}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET; GROUP_INV; GROUP_MUL;
               SUBGROUP_OF_IMP_SUBSET] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]);;

let cohcarrier_famt_cosets = new_definition
 `cohcarrier_famt_cosets M (H:int->bool) l =
        {left_coset (subgroup_generated (special_linear_group integer_ring)
                       (cohcarrier_gamma_h M H)) x
           (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
         x IN cohcarrier_gamma_h M H}`;;

let cohcarrier_famt_delta = new_definition
 `cohcarrier_famt_delta l (X:int^2^2->bool) =
        cohcarrier_iota_q
         (ring_matrix_mul integer_ring (cohcarrier_alpha_z l)
           (group_inv (special_linear_group integer_ring) (@y. y IN X)))`;;

let cohcarrier_famt_act = new_definition
 `cohcarrier_famt_act M (H:int->bool) (X:int^2^2->bool) g =
        left_coset (subgroup_generated (special_linear_group integer_ring)
                      (cohcarrier_gamma_h M H))
                   (group_inv (special_linear_group integer_ring) g) X`;;

let cohcarrier_famt_eta = new_definition
 `cohcarrier_famt_eta M (H:int->bool) l (X:int^2^2->bool) g =
        cohcarrier_conj_upper l
         (group_transfer_element
           (subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h M H)) g (cohcarrier_famt_act M H X g))`;;

let COHCARRIER_FAMT_COSETS = prove
 (`!M (H:int->bool) l.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> FINITE(cohcarrier_famt_cosets M H l) /\
            (!X. X IN cohcarrier_famt_cosets M H l
                 ==> (@y. y IN X) IN cohcarrier_gamma_h M H /\
                     left_coset
                      (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h M H)) (@y. y IN X)
                      (cohcarrier_gamma_h M H INTER
                       cohcarrier_gamma0_upper l) = X) /\
            (!X g. X IN cohcarrier_famt_cosets M H l /\
                   g IN cohcarrier_gamma_h M H
                   ==> cohcarrier_famt_act M H X g IN
                       cohcarrier_famt_cosets M H l /\
                       left_coset
                        (subgroup_generated (special_linear_group integer_ring)
                           (cohcarrier_gamma_h M H)) g
                        (cohcarrier_famt_act M H X g) = X /\
                       cohcarrier_famt_eta M H l X g IN
                       cohcarrier_gamma_h M H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_HECKE_T_COSETS) THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF) THEN
  ASM_REWRITE_TAC[GSYM cohcarrier_famt_cosets] THEN
  DISCH_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M H)) = cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_famt_cosets M H l =
    {left_coset (subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M H)) x
       (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
     x IN group_carrier(subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M H))}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cohcarrier_famt_cosets]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `X:int^2^2->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M (H:int->bool)):(int^2^2)group`;
      `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l`;
      `X:int^2^2->bool`] LEFT_COSETS_REPRESENTATIVE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:int^2^2->bool`; `g:int^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M (H:int->bool)):(int^2^2)group`;
    `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l`;
    `X:int^2^2->bool`; `g:int^2^2`] LEFT_COSETS_LEFT_MUL_INV) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; GSYM cohcarrier_famt_act] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `cohcarrier_famt_cosets M H l`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[cohcarrier_famt_eta] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let COHCARRIER_FAMT_HECKE_FAMILY = prove
 (`!M (H:int->bool) l.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> hecke_family
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H),
              general_linear_group real_ring,cohcarrier_iota_q)
             (cohcarrier_famt_cosets M H l) (cohcarrier_famt_delta l)
             (cohcarrier_famt_act M H) (cohcarrier_famt_eta M H l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`] COHCARRIER_FAMT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[hecke_family] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_IOTA_Q_MONOMORPHISM) THEN
    ASM_SIMP_TAC[group_monomorphism];
    X_GEN_TAC `X:int^2^2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[cohcarrier_famt_delta; COHCARRIER_IOTA_Q_IN_GL] THEN
    SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_INTEGER_RING;
             COHCARRIER_ALPHA_Z_DET] THEN
    SUBGOAL_THEN
     `group_inv (special_linear_group integer_ring) (@y:int^2^2. y IN X) IN
      group_carrier(special_linear_group integer_ring)`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN
      ASM_SMT_TAC[COHCARRIER_GAMMA_H_SUBGROUP; subgroup_of; SUBSET];
      SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; INTEGER_RING] THEN
      ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_EQ]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:int^2^2->bool`; `g:int^2^2`] THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_famt_delta; GSYM COHCARRIER_IOTA_Q_MUL;
              COHCARRIER_IOTA_Q_EQ; cohcarrier_famt_eta] THEN
  ABBREV_TAC `X' = cohcarrier_famt_act M (H:int->bool) X g` THEN
  SUBGOAL_THEN
   `(X':int^2^2->bool) IN cohcarrier_famt_cosets M H l /\
    left_coset (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h M H)) g X' = X`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "X'" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M (H:int->bool)):(int^2^2)group`;
    `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l`;
    `g:int^2^2`; `X':int^2^2->bool`] GROUP_TRANSFER_ELEMENT) THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[GSYM cohcarrier_famt_cosets] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = group_transfer_element
      (subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))) g X'` THEN
  ABBREV_TAC `rX = @y:int^2^2. y IN X` THEN
  ABBREV_TAC `rX' = @y:int^2^2. y IN X'` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(rX:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (rX':int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (g:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (t:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    &l divides t$1$2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(rX:int^2^2) IN cohcarrier_gamma_h M H /\
      (rX':int^2^2) IN cohcarrier_gamma_h M H`
    MP_TAC THENL
     [MAP_EVERY EXPAND_TAC ["rX"; "rX'"] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `(t:int^2^2) IN
      cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l` THEN
    UNDISCH_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H` THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; cohcarrier_gamma0_upper] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
      (group_inv (special_linear_group integer_ring) rX) g =
    group_mul (special_linear_group integer_ring) t
      (group_inv (special_linear_group integer_ring) (rX':int^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `special_linear_group integer_ring:(int^2^2)group`
      GROUP_MUL_RCANCEL_IMP) THEN
    EXISTS_TAC `rX':int^2^2` THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `t:int^2^2`)) (concl th) &&
      can (find_term ((=) `rX:int^2^2`)) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul integer_ring (cohcarrier_alpha_z l)
      (group_mul (special_linear_group integer_ring)
        (group_inv (special_linear_group integer_ring) rX) (g:int^2^2))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
    SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INTEGER_RING];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    rand(lhs(concl th)) = `g:int^2^2`)) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
  SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INTEGER_RING] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC COHCARRIER_ALPHA_Z_MUL_CONJ_UPPER THEN ASM_REWRITE_TAC[]);;

let COHCARRIER_FAMT_DISTINCT = prove
 (`!M (H:int->bool) l.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> hecke_family_distinct
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H),
              general_linear_group real_ring,cohcarrier_iota_q)
             (cohcarrier_famt_cosets M H l) (cohcarrier_famt_delta l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`] COHCARRIER_FAMT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[hecke_family_distinct] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  MAP_EVERY X_GEN_TAC [`X:int^2^2->bool`; `X':int^2^2->bool`; `e:int^2^2`] THEN
  REWRITE_TAC[cohcarrier_famt_delta; GSYM COHCARRIER_IOTA_Q_MUL;
              COHCARRIER_IOTA_Q_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(@y:int^2^2. y IN X) IN cohcarrier_gamma_h M H /\
    (@y:int^2^2. y IN X') IN cohcarrier_gamma_h M H`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `rX = @y:int^2^2. y IN X` THEN
  ABBREV_TAC `rX' = @y:int^2^2. y IN X'` THEN
  SUBGOAL_THEN
   `(rX:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (rX':int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    group_mul (special_linear_group integer_ring)
      (group_inv (special_linear_group integer_ring) rX) rX' IN
    cohcarrier_gamma_h M H`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`;
    `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l`;
    `rX:int^2^2`; `rX':int^2^2`] COHCARRIER_GAMMA_H_LEFT_COSET_EQ) THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF] THEN
  MAP_EVERY EXPAND_TAC ["rX"; "rX'"] THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MATCH_MP_TAC COHCARRIER_ALPHA_Z_MUL_EQ_DIVIDES THEN
  EXISTS_TAC `e:int^2^2` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && can (find_term ((=) `e:int^2^2`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN DISCH_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INTEGER_RING] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INTEGER_RING] THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `rX':int^2^2`] GROUP_MUL_LINV) THEN
  ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_RID; RING_MATRIX_INTEGER_RING]);;

let COHCARRIER_HECKE_T_EQ_FAMT = prove
 (`!M (H:int->bool) l (A:B group#(R->B->B)) f g.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        abelian_group(FST A) /\ g IN cohcarrier_gamma_h M H
        ==> cohcarrier_hecke_t M H l A f g =
            hecke_family_t (FST A) (cohcarrier_famt_cosets M H l)
              (cohcarrier_famt_eta M H l) f g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY; hecke_family_t;
               GSYM cohcarrier_famt_cosets; cohcarrier_famt_eta] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M H)) = cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M (H:int->bool)):(int^2^2)group`;
    `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l`;
    `group_inv (special_linear_group integer_ring) (g:int^2^2)`]
   LEFT_COSETS_LEFT_MUL) THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
    ASM_SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM cohcarrier_famt_cosets] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  REWRITE_TAC[cohcarrier_famt_act] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
    [SYM th]) o check (fun th -> is_eq(concl th) &&
      (let f,_ = strip_comb(lhs(concl th)) in
       is_const f && fst(dest_const f) = "IMAGE"))) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_DEF]);;

let COHCARRIER_FAMT_COVER = prove
 (`!M (H:int->bool) l h.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        h IN cohcarrier_gamma_h M H
        ==> ?X e. X IN cohcarrier_famt_cosets M H l /\
                  e IN cohcarrier_gamma_h M H /\
                  cohcarrier_iota_q
                   (ring_matrix_mul integer_ring (cohcarrier_alpha_z l) h) =
                  group_mul (general_linear_group real_ring)
                   (cohcarrier_iota_q e) (cohcarrier_famt_delta l X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`] COHCARRIER_FAMT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `X = left_coset (subgroup_generated
      (special_linear_group integer_ring) (cohcarrier_gamma_h M H))
      (group_inv (special_linear_group integer_ring) h)
      (cohcarrier_gamma_h M (H:int->bool) INTER
       cohcarrier_gamma0_upper l)` THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring) h IN cohcarrier_gamma_h M H`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `X IN cohcarrier_famt_cosets M H l` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[cohcarrier_famt_cosets; IN_ELIM_THM] THEN
    EXISTS_TAC `group_inv (special_linear_group integer_ring) (h:int^2^2)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(@y:int^2^2. y IN X) IN cohcarrier_gamma_h M H /\
    left_coset (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h M H)) (@y:int^2^2. y IN X)
      (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) = X`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `rX = @y:int^2^2. y IN X` THEN
  ABBREV_TAC
   `u = group_mul (special_linear_group integer_ring) (h:int^2^2) rX` THEN
  SUBGOAL_THEN
   `(u:int^2^2) IN cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `H:int->bool`;
      `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l`;
      `group_inv (special_linear_group integer_ring) (h:int^2^2)`;
      `rX:int^2^2`] COHCARRIER_GAMMA_H_LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF] THEN
    SUBGOAL_THEN
     `(h:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:int^2^2) IN cohcarrier_gamma_h M H /\ &l divides u$1$2 /\
    (h:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (rX:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(u:int^2^2) IN
      cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l` THEN
    REWRITE_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
    SIMP_TAC[] THEN ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`X:int^2^2->bool`; `cohcarrier_conj_upper l u`] THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_IN_GAMMA_H] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN
    ASM_REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_famt_delta; GSYM COHCARRIER_IOTA_Q_MUL;
              COHCARRIER_IOTA_Q_EQ] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `h = group_mul (special_linear_group integer_ring) u
          (group_inv (special_linear_group integer_ring) (rX:int^2^2))`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                 GROUP_INV];
    ALL_TAC] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
  SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INTEGER_RING] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC COHCARRIER_ALPHA_Z_MUL_CONJ_UPPER THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The families of the diamonds. For s in Gamma_0(M), the singleton {s} with *)
(* delta = iota, act k g = k and eta k g = k g k^-1 is a family              *)
(* (COHCARRIER_FAMD_HECKE_FAMILY; Gamma_H(M) is normalized by Gamma_0(M),    *)
(* COHCARRIER_GAMMA_H_NORMAL), trivially distinct                            *)
(* (COHCARRIER_FAMD_DISTINCT), and its operator at g is                      *)
(* cohcarrier_diamond_raw s f g (COHCARRIER_DIAMOND_RAW_EQ_FAMD).            *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_FAMD_HECKE_FAMILY = prove
 (`!M (H:int->bool) s.
        H subgroup_of unit_group(integer_mod_ring M) /\
        s IN congruence_subgroup_0 M
        ==> hecke_family
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H),
              general_linear_group real_ring,cohcarrier_iota_q)
             {s} cohcarrier_iota_q (\k g. k)
             (\k g. group_mul (special_linear_group integer_ring) k
                     (group_mul (special_linear_group integer_ring) g
                       (group_inv (special_linear_group integer_ring) k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONGRUENCE_SUBGROUP_0; subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[hecke_family; FINITE_SING; IN_SING] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_IOTA_Q_MONOMORPHISM) THEN
    ASM_SIMP_TAC[group_monomorphism];
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COHCARRIER_IOTA_Q_IN_GL] THEN
    UNDISCH_TAC
     `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; INTEGER_RING] THEN
    INT_ARITH_TAC;
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_NORMAL];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    REWRITE_TAC[GSYM COHCARRIER_IOTA_Q_MUL; COHCARRIER_IOTA_Q_EQ] THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
      (ISPEC `integer_ring` (REWRITE_RULE[AND_FORALL_THM]
        SPECIAL_LINEAR_GROUP:thm)))))] THEN
    SUBGOAL_THEN
     `(g:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    MP_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    UNDISCH_TAC
     `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)` THEN
    REWRITE_TAC[IMP_IMP] THEN GROUP_TAC]);;

let COHCARRIER_DIAMOND_RAW_EQ_FAMD = prove
 (`!M (H:int->bool) s (V:B group) f g.
        s IN congruence_subgroup_0 M /\
        (!x. x IN cohcarrier_gamma_h M H ==> f x IN group_carrier V) /\
        g IN cohcarrier_gamma_h M H
        ==> cohcarrier_diamond_raw M H s f g =
            hecke_family_t V {s}
             (\k g. group_mul (special_linear_group integer_ring) k
                     (group_mul (special_linear_group integer_ring) g
                       (group_inv (special_linear_group integer_ring) k)))
             f g`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[hecke_family_t; GROUP_SUM_SING; cohcarrier_diamond_raw;
                  RESTRICTION] THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_NORMAL]);;
