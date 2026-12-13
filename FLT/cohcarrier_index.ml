(* ========================================================================= *)
(* Index identities for the level maps and the Hecke operators on the        *)
(* carrier H1 = Hom(Gamma_H(M),A), and two theorems on T_l at Gamma_0(N).    *)
(*                                                                           *)
(*  COHCARRIER_J_DEG_I_DEG_CORES                                             *)
(*      j_deg d o i_deg d' is the index of the image K of conj_lower d in a  *)
(*      subgroup L of Gamma_H(M) times the map of a correspondence (L,c)     *)
(*  COHCARRIER_J_DEG_I_DEG_SELF                                              *)
(*      j_deg d o i_deg d is the index of K in Gamma_H(M)                    *)
(*  COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_T,                                    *)
(*  COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_LOWER                                 *)
(*      for d = d' q an index times T_q; for d' = d q, with q a prime not    *)
(*      dividing M, an index times the lower operator                        *)
(*  COHCARRIER_HECKE_T_I_DEG_Q_EQ_SMUL                                       *)
(*      at the level N q: T_q o i_deg q = q i_deg 1                          *)
(*  COHCARRIER_I_DEG_ONE_INJECTIVE_OF_UNIT                                   *)
(*      for H inside H', i_deg 1 from H1(M,H') to H1(M,H) is injective when  *)
(*      CARD H' DIV CARD H is a unit of the ring of scalars                  *)
(*  COHCARRIER_J_DEG_MEM_PARABOLIC_HOMS                                      *)
(*      j_deg maps parabolic homomorphisms to parabolic homomorphisms        *)
(*  COHCARRIER_HECKE_T_TOP_APPLY_EQ_SMUL_OF_IS_OF_FIN_ORDER                  *)
(*      for a prime l not dividing N, T_l f on Gamma_0(N) takes the value    *)
(*      f(g)^(l + 1) at an element g of finite order                         *)
(*  COHCARRIER_HECKE_T_EQ_SMUL_OF_FORALL_MEM_GAMMA_APPLY_EQ_ZERO_OF_NOT_DVD  *)
(*      for f trivial on Gamma_0(N) n Gamma(M) and a prime l that divides    *)
(*      neither N nor M, T_l f = f^(l + 1)                                   *)
(*                                                                           *)
(* The index identities are instances of COHCARRIER_CORES_POW_INDEX and      *)
(* COHCARRIER_CORES_POW_INDEX_GEN of FLT/cohcarrier_calculus.ml: the         *)
(* map of a correspondence (k,c) sends f to a multiple by an index when      *)
(* f o c extends from k to a larger subgroup. The statements are those of    *)
(* the same names in cohdegtable.ml, cohuq.ml, cohlevelpara.ml, cohuqtop.ml  *)
(* and cohheckegamma.ml of FLT.                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

let cohcarrier_index_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohcarrier_calculus.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_matrices.ml";;
type_invention_error := false;;
needs "FLT/cohparabolic.ml";;
type_invention_error := false;;
needs "FLT/cohparaeis.ml";;
type_invention_error := cohcarrier_index_saved_tie;;

let cohcarrier_index_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* j_deg d after i_deg d'. j_deg d is the map of the correspondence (K,      *)
(* conj_upper d), K the image of Gamma_H'(M') under conj_lower d, and i_deg  *)
(* d' f is f o conj_lower d' on Gamma_H'(M'). If K lies in a subgroup L of   *)
(* Gamma_H(M) and c is a homomorphism from L to Gamma_H(M) with conj_lower   *)
(* d' z = c(conj_lower d z) on Gamma_H'(M'), then i_deg d' f o conj_upper d  *)
(* agrees on K with f o c, so the composite is the index of K in L times the *)
(* map of (L,c) (COHCARRIER_J_DEG_I_DEG_CORES). For d' = d it agrees on K    *)
(* with f itself: the composite is the index of K in Gamma_H(M) times the    *)
(* identity (COHCARRIER_J_DEG_I_DEG_SELF).                                   *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_I_DEG_CORES = prove
 (`!r M (H:int->bool) M' (H':int->bool) d d' L c (V:B group) (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        L subgroup_of subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h M H) /\
        IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') SUBSET L /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) L,
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M H)) c /\
        (!z. z IN cohcarrier_gamma_h M' H'
             ==> cohcarrier_conj_lower d' z = c(cohcarrier_conj_lower d z)) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_j_deg M H M' H' d (V,e) (cohcarrier_i_deg M' H' d' f) =
            SND(cohcarrier_h1 M H (V,e))
             (ring_of_num r
               (CARD {left_coset (subgroup_generated
                                    (special_linear_group integer_ring)
                                    (cohcarrier_gamma_h M H)) x
                        (IMAGE (cohcarrier_conj_lower d)
                               (cohcarrier_gamma_h M' H')) |x|
                      x IN L}))
             (cohcarrier_cores M H L c (V,e) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`]
    COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (special_linear_group integer_ring)
                     (cohcarrier_gamma_h M H)) =
    cohcarrier_gamma_h M (H:int->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `L SUBSET cohcarrier_gamma_h M (H:int->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))`; `L:int^2^2->bool`]
     SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COHCARRIER_J_DEG_CORES] THEN
  MATCH_MP_TAC COHCARRIER_CORES_POW_INDEX_GEN THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))`;
      `IMAGE (cohcarrier_conj_lower d)
             (cohcarrier_gamma_h M' (H':int->bool))`;
      `L:int^2^2->bool`] FINITE_LEFT_COSETS_SUBGROUP_MONO) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{left_coset (subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h M H)) x
        (IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')) |x|
       x IN cohcarrier_gamma_h M H}` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M (H:int->bool))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_H1_IMP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `e:R->B->B`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `z:int^2^2` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `cohcarrier_conj_upper d (cohcarrier_conj_lower d z) = z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_LEVEL_LE_DVD_ENTRY THEN
      MAP_EVERY EXISTS_TAC
       [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`] THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[cohcarrier_i_deg; RESTRICTION; o_THM]]]);;

let COHCARRIER_J_DEG_I_DEG_SELF = prove
 (`!r M (H:int->bool) M' (H':int->bool) d (V:B group) (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_j_deg M H M' H' d (V,e) (cohcarrier_i_deg M' H' d f) =
            SND(cohcarrier_h1 M H (V,e))
             (ring_of_num r
               (CARD {left_coset (subgroup_generated
                                    (special_linear_group integer_ring)
                                    (cohcarrier_gamma_h M H)) x
                        (IMAGE (cohcarrier_conj_lower d)
                               (cohcarrier_gamma_h M' H')) |x|
                      x IN cohcarrier_gamma_h M H}))
             f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`]
    COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[COHCARRIER_J_DEG_CORES] THEN
  MATCH_MP_TAC COHCARRIER_CORES_POW_INDEX THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `cohcarrier_conj_upper d (cohcarrier_conj_lower d z) = z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_LEVEL_LE_DVD_ENTRY THEN
    MAP_EVERY EXISTS_TAC
     [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[cohcarrier_i_deg; RESTRICTION; o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The cross relations. For d = d' q, L the upper group Gamma_H(M) n         *)
(* Gamma^0(q) and c = conj_upper q, the map of (L,c) is T_q; for d' = d q    *)
(* with q a prime not dividing M and d q dividing M', L the lower group      *)
(* Gamma_H(M) n Gamma_0(q M) and c = conj_lower q, it is the lower operator. *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_T = prove
 (`!r M (H:int->bool) M' (H':int->bool) d d' q (V:B group) (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\
        ~(M' = 0) /\ ~(d' = 0) /\ ~(q = 0) /\ d = d' * q /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_j_deg M H M' H' d (V,e) (cohcarrier_i_deg M' H' d' f) =
            SND(cohcarrier_h1 M H (V,e))
             (ring_of_num r
               (CARD {left_coset (subgroup_generated
                                    (special_linear_group integer_ring)
                                    (cohcarrier_gamma_h M H)) x
                        (IMAGE (cohcarrier_conj_lower d)
                               (cohcarrier_gamma_h M' H')) |x|
                      x IN cohcarrier_gamma_h M H INTER
                           cohcarrier_gamma0_upper q}))
             (cohcarrier_hecke_t M H q (V,e) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> concl th = `d = d' * q:num`)) THEN
  SUBGOAL_THEN `~(d' * q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN cohcarrier_gamma_h M' H'
        ==> cohcarrier_conj_lower (d' * q) z IN
            cohcarrier_gamma_h M (H:int->bool) /\
            &(d' * q) divides (z:int^2^2)$2$1`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
      MAP_EVERY EXISTS_TAC [`M':num`; `H':int->bool`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COHCARRIER_LEVEL_LE_DVD_ENTRY THEN
      MAP_EVERY EXISTS_TAC
       [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (cohcarrier_conj_lower (d' * q)) (cohcarrier_gamma_h M' H') SUBSET
    cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper q`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
    X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:int^2^2`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM] THEN CONJ_TAC THENL
     [UNDISCH_TAC `cohcarrier_conj_lower (d' * q) z IN
                   cohcarrier_gamma_h M (H:int->bool)` THEN
      SIMP_TAC[cohcarrier_gamma_h; congruence_subgroup_0; IN_ELIM_THM];
      REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT;
                  GSYM INT_OF_NUM_MUL] THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[COHCARRIER_HECKE_T_CORES] THEN
  MATCH_MP_TAC COHCARRIER_J_DEG_I_DEG_CORES THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
               COHCARRIER_CONJ_UPPER_HOMOMORPHISM] THEN
  X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER_MUL THEN ASM_SIMP_TAC[]);;

let COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_LOWER = prove
 (`!r M (H:int->bool) M' (H':int->bool) d d' q (V:B group) (e:R->B->B) f.
        prime q /\ ~(q divides M) /\ cohcarrier_level_le M M' H H' d /\
        ~(M' = 0) /\ ~(d = 0) /\ &(d * q) divides &M' /\ d' = d * q /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_j_deg M H M' H' d (V,e) (cohcarrier_i_deg M' H' d' f) =
            SND(cohcarrier_h1 M H (V,e))
             (ring_of_num r
               (CARD {left_coset (subgroup_generated
                                    (special_linear_group integer_ring)
                                    (cohcarrier_gamma_h M H)) x
                        (IMAGE (cohcarrier_conj_lower d)
                               (cohcarrier_gamma_h M' H')) |x|
                      x IN cohcarrier_gamma_h M H INTER
                           congruence_subgroup_0 (q * M)}))
             (cohcarrier_hecke_lower M H q (V,e) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> concl th = `d' = d * q:num`)) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(q:num,M)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN cohcarrier_gamma_h M' H'
        ==> cohcarrier_conj_lower d z IN cohcarrier_gamma_h M (H:int->bool) /\
            &(d * q) divides (z:int^2^2)$2$1`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
      MAP_EVERY EXISTS_TAC [`M':num`; `H':int->bool`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INT_DIVIDES_TRANS THEN EXISTS_TAC `&M':int` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(z:int^2^2) IN cohcarrier_gamma_h M' H'` THEN
      SIMP_TAC[cohcarrier_gamma_h; congruence_subgroup_0; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') SUBSET
    cohcarrier_gamma_h M (H:int->bool) INTER congruence_subgroup_0 (q * M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
    X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:int^2^2`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`M:num`; `H:int->bool`; `q:num`;
                  `cohcarrier_conj_lower d z`]
      COHCARRIER_GAMMA_H_LOWER_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `&(d * q) divides (z:int^2^2)$2$1` THEN
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:int` ASSUME_TAC) THEN
    ASM_REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_MUL_ASSOC] THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
    MESON_TAC[INT_MUL_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_hecke_lower] THEN
  MATCH_MP_TAC COHCARRIER_J_DEG_I_DEG_CORES THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF;
               COHCARRIER_CONJ_LOWER_L_HOMOMORPHISM] THEN
  X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC COHCARRIER_CONJ_LOWER_CONJ_LOWER_MUL THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* T_q after i_deg q at the level N q. On the upper group U of Gamma_H'(N q) *)
(* the map conj_lower q o conj_upper q is the identity, so i_deg q f o       *)
(* conj_upper q agrees on U with i_deg 1 f, and U has index q                *)
(* (COHCARRIER_INDEX_GAMMA_H_UPPER_DVD).                                     *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_I_DEG_Q_EQ_SMUL = prove
 (`!r N q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) f.
        ~(N = 0) /\ ~(q = 0) /\
        cohcarrier_level_le N (N * q) H H' 1 /\
        cohcarrier_level_le N (N * q) H H' q /\
        H subgroup_of unit_group(integer_mod_ring N) /\
        H' subgroup_of unit_group(integer_mod_ring (N * q)) /\
        module r (V,e) /\ f IN group_carrier(FST(cohcarrier_h1 N H (V,e)))
        ==> cohcarrier_hecke_t (N * q) H' q (V,e)
              (cohcarrier_i_deg (N * q) H' q f) =
            SND(cohcarrier_h1 (N * q) H' (V,e)) (ring_of_num r q)
              (cohcarrier_i_deg (N * q) H' 1 f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COHCARRIER_HECKE_T_CORES] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `N * q:num`; `H':int->bool`;
    `cohcarrier_gamma_h (N * q) H' INTER cohcarrier_gamma0_upper q`;
    `cohcarrier_conj_upper q`; `V:B group`; `e:R->B->B`;
    `cohcarrier_i_deg (N * q) H' q (f:int^2^2->B)`;
    `cohcarrier_i_deg (N * q) H' 1 (f:int^2^2->B)`]
   COHCARRIER_CORES_POW_INDEX) THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
               COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE;
               COHCARRIER_INDEX_GAMMA_H_UPPER_DVD;
               DIVIDES_LMUL; DIVIDES_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `N:num`; `N * q:num`; `H:int->bool`;
                   `H':int->bool`; `1`; `V:B group`; `e:R->B->B`]
      COHCARRIER_I_DEG_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_INTER] THEN X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cohcarrier_conj_upper q x IN cohcarrier_gamma_h (N * q) H'`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[cohcarrier_i_deg; RESTRICTION; o_THM;
                    COHCARRIER_CONJ_LOWER_1; I_THM] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC COHCARRIER_CONJ_LOWER_CONJ_UPPER THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:int^2^2) IN cohcarrier_gamma0_upper q` THEN
    SIMP_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* j_deg from the level (M',H') to the level (M,H) maps parabolic            *)
(* homomorphisms to parabolic homomorphisms: the transfer at a parabolic g   *)
(* is a product of values at conjugates of powers of g                       *)
(* (GROUP_TRANSFER_SUM_EQ_ID_OF_POWERS), which are parabolic, and conj_upper *)
(* d keeps the trace.                                                        *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_MEM_PARABOLIC_HOMS = prove
 (`!r M (H:int->bool) M' (H':int->bool) d (V:B group) (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        f IN period_parabolic_homs (cohcarrier_gamma_h M' H') (V,e)
        ==> cohcarrier_j_deg M H M' H' d (V,e) f IN
            period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:int^2^2->B) IN EXTENSIONAL (cohcarrier_gamma_h M' H') /\
    group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M' H'),V) f /\
    (!g. g IN cohcarrier_gamma_h M' H' /\
         ring_matrix_trace integer_ring g pow 2 = &4
         ==> f g = group_id V)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN period_parabolic_homs (cohcarrier_gamma_h M' H')
             (V:B group,e:R->B->B)` THEN
    REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
                FST] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:int^2^2->B) IN group_carrier(FST(cohcarrier_h1 M' H' (V,e:R->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M':num`; `H':int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `M':num`;
                 `H':int->bool`; `d:num`; `V:B group`; `e:R->B->B`;
                 `f:int^2^2->B`] COHCARRIER_J_DEG_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM; FST] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `M':num`; `H:int->bool`; `H':int->bool`; `d:num`]
    COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') SUBSET
    cohcarrier_gamma_h M (H:int->bool)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
      check (fun th -> can (term_match [] `s subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M (H:int->bool))`) (concl th))) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') subgroup_of
    special_linear_group integer_ring`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')),V)
     ((f:int^2^2->B) o cohcarrier_conj_upper d)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M' (H':int->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')
         ==> (f:int^2^2->B)(cohcarrier_conj_upper d x) IN group_carrier V) /\
    (!x y. x IN IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H') /\
           y IN IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')
           ==> f(cohcarrier_conj_upper d
                  (group_mul (special_linear_group integer_ring) x y)) =
               group_mul V (f(cohcarrier_conj_upper d x))
                           (f(cohcarrier_conj_upper d y)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated (special_linear_group integer_ring)
          (IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')),V)
       ((f:int^2^2->B) o cohcarrier_conj_upper d)` THEN
    ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED; o_THM; SUBSET; IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')
        ==> cohcarrier_conj_upper d x IN cohcarrier_gamma_h M' H'`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`d:num`; `s:int^2^2`] COHCARRIER_CONJ_UPPER_CONJ_LOWER) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[COHCARRIER_LEVEL_LE_DVD_ENTRY];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(V:B group)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `V:B group`; `e:R->B->B`]
      MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
              FST] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_J_DEG_APPLY; FST] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M H)`;
    `IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')`;
    `V:B group`; `\t. (f:int^2^2->B)(cohcarrier_conj_upper d t)`;
    `g:int^2^2`] GROUP_TRANSFER_SUM_EQ_ID_OF_POWERS) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; GROUP_POW_SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`X:int^2^2->bool`; `n:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M H)`;
    `IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H')`;
    `group_pow (special_linear_group integer_ring) (g:int^2^2) n`;
    `X:int^2^2->bool`] GROUP_TRANSFER_ELEMENT) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; GROUP_POW_SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN
   `group_pow (special_linear_group integer_ring) (g:int^2^2) n IN
    cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[GROUP_POW_SUBGROUP_GENERATED;
      MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
       (UNDISCH(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP))]
     (ISPECL [`subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H)`; `g:int^2^2`] GROUP_POW)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `t = group_transfer_element
                   (subgroup_generated (special_linear_group integer_ring)
                     (cohcarrier_gamma_h M H))
                   (group_pow (special_linear_group integer_ring) g n)
                   (X:int^2^2->bool)` THEN
  BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_COHCARRIER_CONJ_UPPER] THEN
  ABBREV_TAC `y = @y. y IN (X:int^2^2->bool)` THEN
  SUBGOAL_THEN
   `(y:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (g:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (t:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:int^2^2) = group_mul (special_linear_group integer_ring)
          (group_inv (special_linear_group integer_ring) (y:int^2^2))
          (group_mul (special_linear_group integer_ring)
             (group_pow (special_linear_group integer_ring) (g:int^2^2) n) y)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) =
        `group_mul (special_linear_group integer_ring)
           (group_pow (special_linear_group integer_ring) (g:int^2^2) n)
           (y:int^2^2)`)) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ASM_SIMP_TAC[RING_MATRIX_TRACE_SL2_CONJUGATE; GROUP_POW;
                 RING_MATRIX_TRACE_SL2_POW_PARABOLIC]]);;

(* ------------------------------------------------------------------------- *)
(* T_l at an element of finite order. An element of finite order of SL_2(Z)  *)
(* is diagonal or has a trace t with abs t <= 1 (the powers of a matrix are  *)
(* linear in the matrix). In the second case, for k = [a,b;c,d] in           *)
(* Gamma_0(N) n Gamma^0(l) with l prime, a is a root of X^2 - t X + 1 mod l; *)
(* a pigeonhole argument gives x, y of square less than l, not both zero,    *)
(* with l dividing x + a y, so that x^2 + t x y + y^2 is a multiple of l     *)
(* less than 3 l and not 2 l, hence l; and from x, y one makes u in          *)
(* Gamma_0(N) with k u = u (conj_upper l k). So f(conj_upper l k) = f k for  *)
(* k of finite order in the upper group. The quotient of f o conj_upper l by *)
(* f is a homomorphism of the upper group that is trivial on the conjugates  *)
(* of powers of g in it, so its transfer is trivial at g, and T_l f (g) is   *)
(* the transfer of f at g: f(g) to the power l + 1.                          *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_TOP_APPLY_EQ_SMUL_OF_IS_OF_FIN_ORDER =
  let mc90_sl2_pow_linear = prove
   (`!a b c d:int n.
          a * d - b * c = &1
          ==> ?u v. group_pow (special_linear_group integer_ring)
                      (ring_mat2 a b c d) (SUC n) =
                    ring_mat2 (u * a + v) (u * b) (u * c) (u * d + v) /\
                    (&2 <= abs(a + d) ==> &(SUC n) <= abs u /\ abs v < abs u)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THENL
     [MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`] THEN
      REWRITE_TAC[group_pow] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
      REWRITE_TAC[INT_MUL_LID; INT_ADD_RID; ARITH_RULE `SUC 0 = 1`] THEN
      INT_ARITH_TAC;
      FIRST_X_ASSUM(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`u * (a + d) + v:int`; `--u:int`] THEN
      ONCE_REWRITE_TAC[group_pow] THEN
      ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[RING_MAT2_EQ] THEN
        UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING;
        DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        SUBGOAL_THEN `abs(u:int) * &2 <= abs u * abs(a + d)` MP_TAC THENL
         [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_ABS_POS];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`u:int`; `a + d:int`] INT_ABS_MUL) THEN
        UNDISCH_TAC `&(SUC n) <= abs(u:int)` THEN
        UNDISCH_TAC `abs(v:int) < abs u` THEN
        REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC]]) in
  let mc90_sl2_finite_order_offdiag = prove
   (`!g:int^2^2 n.
          g IN group_carrier(special_linear_group integer_ring) /\ ~(n = 0) /\
          group_pow (special_linear_group integer_ring) g n =
          group_id (special_linear_group integer_ring)
          ==> (g$1$2 = &0 /\ g$2$1 = &0) \/ abs(g$1$1 + g$2$2) <= &1`,
    REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                RING_MAT2_COMPONENT] THEN
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `abs(a + d:int) <= &1` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
      MATCH_MP (MESON[num_CASES] `~(n = 0) ==> ?m. n = SUC m`)) THEN
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`; `m:num`]
      mc90_sl2_pow_linear) THEN
    ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[INT_ARITH `~(abs x <= &1) ==> &2 <= abs(x:int)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(u:int = &0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `&(SUC m) <= abs(&0:int)` THEN
      REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_LE] THEN ARITH_TAC;
      ASM_MESON_TAC[INT_ENTIRE]]) in
  let mc90_norm_form_ne_twice_prime = prove
   (`!l (t:int) (a:int) (x:int) (y:int).
          prime l /\ (t = &1 \/ t = -- &1) /\
          &l divides a pow 2 - t * a + &1 /\
          x pow 2 + t * x * y + y pow 2 = &2 * &l
          ==> F`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `~((&2:int) divides &1) /\ ~((&2:int) divides &3)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_REM_2_DIVIDES] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `!z:int. (z == &0) (mod &2) \/ (z == &1) (mod &2)`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV
         THEN
      REWRITE_TAC[INT_REM_2_CASES];
      ALL_TAC] THEN
    SUBGOAL_THEN `((t:int) == &1) (mod &2)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
      REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 divides ((x:int) pow 2 + (t:int) * x * (y:int) + y pow 2)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[int_divides] THEN MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o SPEC `x:int`) THEN
    FIRST_ASSUM(DISJ_CASES_TAC o SPEC `y:int`) THENL
     [ALL_TAC;
      MP_TAC(SPECL [`&2:int`; `x:int`; `y:int`; `t:int`] (INTEGER_RULE
       `!d x y t:int. (x == &0) (mod d) /\ (y == &1) (mod d) /\
                      d divides (x pow 2 + t * x * y + y pow 2)
                      ==> d divides &1`)) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`&2:int`; `x:int`; `y:int`; `t:int`] (INTEGER_RULE
       `!d x y t:int. (x == &1) (mod d) /\ (y == &0) (mod d) /\
                      d divides (x pow 2 + t * x * y + y pow 2)
                      ==> d divides &1`)) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`&2:int`; `x:int`; `y:int`; `t:int`] (INTEGER_RULE
       `!d x y t:int. (x == &1) (mod d) /\ (y == &1) (mod d) /\
                      (t == &1) (mod d) /\
                      d divides (x pow 2 + t * x * y + y pow 2)
                      ==> d divides &3`)) THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `?p q:int. (x:int) = &2 * p /\ (y:int) = &2 * q`
    (X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
      (CONJUNCTS_THEN SUBST_ALL_TAC))) THENL
     [MP_TAC(SPECL [`&2:int`; `x:int`] (INTEGER_RULE
        `!d x:int. (x == &0) (mod d) ==> d divides x`)) THEN
      MP_TAC(SPECL [`&2:int`; `y:int`] (INTEGER_RULE
        `!d x:int. (x == &0) (mod d) ==> d divides x`)) THEN
      ASM_REWRITE_TAC[int_divides] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&l:int = &2 * ((p:int) pow 2 + (t:int) * p * (q:int) + q pow 2)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        free_in `l:num` (concl th))) THEN
      MP_TAC(INT_RING `(&2 * p) pow 2 + t * (&2 * p) * (&2 * q) + (&2 * q) pow
          2 =
        &4 * ((p:int) pow 2 + (t:int) * p * (q:int) + q pow 2)`) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `l = 2` SUBST_ALL_TAC THENL
     [SUBGOAL_THEN `2 divides l` MP_TAC THENL
       [REWRITE_TAC[num_divides; int_divides] THEN
        EXISTS_TAC `(p:int) pow 2 + (t:int) * p * (q:int) + q pow 2` THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `prime l` THEN REWRITE_TAC[prime] THEN
      MESON_TAC[ARITH_RULE `~(2 = 1)`];
      ALL_TAC] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o SPEC `a:int`) THENL
     [MP_TAC(SPECL [`&2:int`; `a:int`; `t:int`] (INTEGER_RULE
       `!d a t:int. (a == &0) (mod d) /\ d divides (a pow 2 - t * a + &1)
                    ==> d divides &1`)) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`&2:int`; `a:int`; `t:int`] (INTEGER_RULE
       `!d a t:int. (a == &1) (mod d) /\ (t == &1) (mod d) /\
                    d divides (a pow 2 - t * a + &1)
                    ==> d divides &1`)) THEN ASM_REWRITE_TAC[]]) in
  let mc90_thue_prime = prove
   (`!l (a:int).
          prime l
          ==> ?m (x:int) (y:int).
                m EXP 2 < l /\ ~(x = &0 /\ y = &0) /\
                abs x <= &m /\ abs y <= &m /\ &l divides x + a * y`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN `?m. m EXP 2 < l /\ l < (m + 1) EXP 2` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `\k. l < (k + 1) EXP 2` num_WOP) THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
      CONJ_TAC THENL
       [EXISTS_TAC `l:num` THEN
        REWRITE_TAC[EXP_2; LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES]
            THEN
        ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `m = 0` THENL
       [UNDISCH_TAC `l < (m + 1) EXP 2` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN
      ASM_SIMP_TAC[ARITH_RULE `~(m = 0) ==> m - 1 < m /\ m - 1 + 1 = m`] THEN
      REWRITE_TAC[NOT_LT; LT_LE] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        UNDISCH_TAC `prime l` THEN REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[PRIME_EXP] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?i1 j1 i2 j2. i1 <= m /\ j1 <= m /\ i2 <= m /\ j2 <= m /\
                    ~(i1 = i2 /\ j1 = j2) /\
                    (&i1 + a * &j1) rem &l = (&i2 + a * &j2) rem &l`
    STRIP_ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN
      PURE_REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
      SUBGOAL_THEN `!z:int. &0 <= z rem &l /\ z rem &l < &l` ASSUME_TAC THENL
       [GEN_TAC THEN MP_TAC(SPECL [`z:int`; `&l:int`] INT_DIVISION) THEN
        REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_EQ] THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `CARD(IMAGE (\p:num#num. num_of_int((&(FST p) + a * &(SND
          p)) rem &l))
                      ({i:num | i <= m} CROSS {j:num | j <= m})) = CARD ({i:num
                          | i <= m} CROSS {j:num | j <= m})` MP_TAC THENL
       [MATCH_MP_TAC CARD_IMAGE_INJ THEN
        SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LE] THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
        MAP_EVERY X_GEN_TAC [`i1:num`; `j1:num`; `i2:num`; `j2:num`] THEN
        STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o AP_TERM `int_of_num`) THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
         [`i1:num`; `j1:num`; `i2:num`; `j2:num`]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `CARD(IMAGE (\p:num#num. num_of_int((&(FST p) + a * &(SND
          p)) rem &l))
                      ({i:num | i <= m} CROSS {j:num | j <= m})) <= CARD {n:num
                          | n < l}` MP_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                    IN_CROSS; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT];
        ALL_TAC] THEN
      SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LE; CARD_NUMSEG_LE; CARD_NUMSEG_LT]
          THEN
      UNDISCH_TAC `l < (m + 1) EXP 2` THEN REWRITE_TAC[EXP_2] THEN ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `&i1 - &i2:int`; `&j1 - &j2:int`] THEN
    ASM_REWRITE_TAC[INT_SUB_0; INT_OF_NUM_EQ] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`i1 <= (m:num)`; `i2 <= (m:num)`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
      MAP_EVERY UNDISCH_TAC [`j1 <= (m:num)`; `j2 <= (m:num)`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE]) in
  let mc90_exists_norm_eq_prime = prove
   (`!l (t:int) (a:int).
          prime l /\ abs t <= &1 /\ &l divides a pow 2 - t * a + &1
          ==> ?x y:int. x pow 2 + t * x * y + y pow 2 = &l /\
                        &l divides x + a * y`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l:num`; `a:int`] mc90_thue_prime) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `x:int`; `y:int`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `y:int`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&l divides ((x:int) pow 2 + (t:int) * x * (y:int) + y pow 2)`
    MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`&l divides (a:int) pow 2 - (t:int) * a + &1`;
        `&l divides (x:int) + (a:int) * (y:int)`] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
    SUBGOAL_THEN
     `(x:int) pow 2 <= &(m * m) /\ (y:int) pow 2 <= &(m * m) /\
      abs((x:int) * (y:int)) <= &(m * m) /\ &(m * m) < (&l:int)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      ONCE_REWRITE_TAC[GSYM INT_POW2_ABS] THEN
      REWRITE_TAC[INT_POW_2; INT_ABS_MUL] THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC INT_LE_MUL2 THEN ASM_REWRITE_TAC[INT_ABS_POS] THEN
          NO_TAC) THEN
      UNDISCH_TAC `m EXP 2 < l` THEN
      REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LT; EXP_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (x:int) pow 2 + (t:int) * x * (y:int) + y pow 2`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 < (x:int) pow 2 + (y:int) pow 2` MP_TAC THENL
       [REWRITE_TAC[INT_POW_2] THEN
        MP_TAC(SPEC `x:int` INT_LE_SQUARE) THEN
        MP_TAC(SPEC `y:int` INT_LE_SQUARE) THEN
        MP_TAC(SPEC `x:int` INT_LT_SQUARE) THEN
        MP_TAC(SPEC `y:int` INT_LT_SQUARE) THEN
        UNDISCH_TAC `~((x:int) = &0 /\ (y:int) = &0)` THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPEC `(x:int) + (y:int)` INT_LE_SQUARE) THEN
      MP_TAC(SPEC `(x:int) - (y:int)` INT_LE_SQUARE) THEN
      MP_TAC(INT_RING `((x:int) + y) * (x + y) = x pow 2 + &2 * x * y + y pow 2
          /\
                       ((x:int) - y) * (x - y) = x pow 2 - &2 * x * y + y pow
                           2`) THEN
      SUBGOAL_THEN `(t:int) = -- &1 \/ t = &0 \/ t = &1` MP_TAC THENL
       [UNDISCH_TAC `abs(t:int) <= &1` THEN INT_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(k:int) = &1 \/ k = &2` MP_TAC THENL
     [SUBGOAL_THEN `&0 < (k:int) /\ k < &3` MP_TAC THENL
       [SUBGOAL_THEN `&0 < &l:int` ASSUME_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
          REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `&l * &0 < &l * (k:int) /\ &l * k < &l * &3` MP_TAC THENL
         [ALL_TAC; ASM_SIMP_TAC[INT_LT_LMUL_EQ]] THEN
        REWRITE_TAC[INT_MUL_RZERO] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && free_in `k:int` (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(t:int) = -- &1 \/ t = &0 \/ t = &1` MP_TAC THENL
         [UNDISCH_TAC `abs(t:int) <= &1` THEN INT_ARITH_TAC; ALL_TAC] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
        INT_ARITH_TAC];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[INT_MUL_RID] THEN
    ASM_CASES_TAC `t:int = &0` THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && free_in `x:int` (concl th))) THEN
      ASM_REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID] THEN ASM_INT_ARITH_TAC;
      MATCH_MP_TAC(TAUT `F ==> p`) THEN
      MATCH_MP_TAC mc90_norm_form_ne_twice_prime THEN
      MAP_EVERY EXISTS_TAC [`l:num`; `t:int`; `a:int`; `x:int`; `y:int`] THEN
      ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]) in
  let mc90_sl2_conj_upper_intertwine = prove
   (`!N l (a:int) b c d.
          prime l /\ a * d - b * c = &1 /\ &l divides b /\ &N divides c /\
          abs(a + d) <= &1
          ==> ?u. u IN congruence_subgroup_0 N /\
                  group_mul (special_linear_group integer_ring)
                    (ring_mat2 a b c d) u =
                  group_mul (special_linear_group integer_ring) u
                    (cohcarrier_conj_upper l (ring_mat2 a b c d))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(&l:int = &0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INT_OF_NUM_EQ; PRIME_IMP_NZ]; ALL_TAC] THEN
    UNDISCH_TAC `&l divides (b:int)` THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:int`) THEN
    MP_TAC(SPECL [`l:num`; `a + d:int`; `a:int`]
      mc90_exists_norm_eq_prime) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[int_divides] THEN EXISTS_TAC `--(b1 * c):int` THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_TAC `s:int` o REWRITE_RULE[int_divides])))) THEN
    EXISTS_TAC `ring_mat2 (x + y * d) (--(y * b1)) (--(y * c)) s:int^2^2` THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; COHCARRIER_CONJ_UPPER_MAT2;
                SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
    SUBGOAL_THEN `b div &l = b1:int` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INT_DIV_MUL]; ALL_TAC] THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPECL [`&l:int`;
                      `((x:int) + (y:int) * (d:int)) * (s:int) -
                       --(y * (b1:int)) * --(y * (c:int))`;
                      `&1:int`] INT_EQ_MUL_LCANCEL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
        CONV_TAC INT_RING;
        ASM_SIMP_TAC[INT_DIVIDES_RNEG; INT_DIVIDES_LMUL]];
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING]) in
  let mc90_h1_conj_upper_finite_order = prove
   (`!r N l (V:B group) (e:R->B->B) f k n.
          prime l /\ module r (V,e) /\
          f IN group_carrier(FST(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (V,e))) /\
          k IN cohcarrier_gamma_h N
                 (group_carrier(unit_group(integer_mod_ring N))) /\
          k IN cohcarrier_gamma0_upper l /\
          ~(n = 0) /\
          group_pow (special_linear_group integer_ring) k n =
          group_id (special_linear_group integer_ring)
          ==> f(cohcarrier_conj_upper l k) = f k`,
    MAP_EVERY X_GEN_TAC [`r:R ring`; `N:num`; `l:num`; `V:B group`;
                         `e:R->B->B`; `f:int^2^2->B`] THEN
    REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `n:num`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `a * d - b * c = &1 /\ &N divides c /\ &l divides b`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`ring_mat2 a b c d IN cohcarrier_gamma_h N
           (group_carrier(unit_group(integer_mod_ring N)))`;
        `ring_mat2 a b c d IN cohcarrier_gamma0_upper l`] THEN
      REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`ring_mat2 a b c d:int^2^2`; `n:num`]
      mc90_sl2_finite_order_offdiag) THEN
    ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                    RING_MAT2_COMPONENT] THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[COHCARRIER_CONJ_UPPER_MAT2; INT_DIV_ZERO; INT_MUL_LZERO];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `l:num`; `a:int`; `b:int`; `c:int`; `d:int`]
      mc90_sl2_conj_upper_intertwine) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:int^2^2` STRIP_ASSUME_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM COHCARRIER_GAMMA_H_TOP]) THEN
    MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`]
      COHCARRIER_GAMMA_H_CLOSED) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cohcarrier_conj_upper l (ring_mat2 a b c d) =
      group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) u)
       (group_mul (special_linear_group integer_ring) (ring_mat2 a b c d) u)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(u:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
        cohcarrier_conj_upper l (ring_mat2 a b c d) IN
        group_carrier(special_linear_group integer_ring)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H
            THEN
        ASM_SIMP_TAC[PRIME_IMP_NZ];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`;
                   `group_carrier(unit_group(integer_mod_ring N))`;
                   `V:B group`; `e:R->B->B`; `f:int^2^2->B`]
      COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    DISCH_THEN(MP_TAC o SPECL [`u:int^2^2`; `ring_mat2 a b c d:int^2^2`] o
      last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]) in
  let mc90_transfer_fixed_finite_order = prove
   (`!N l (g:int^2^2) m X.
          g IN cohcarrier_gamma_h N
                 (group_carrier(unit_group(integer_mod_ring N))) /\
          ~(m = 0) /\
          group_pow (special_linear_group integer_ring) g m =
          group_id (special_linear_group integer_ring) /\
          X IN {left_coset
                  (subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h N
                      (group_carrier(unit_group(integer_mod_ring N))))) x
                  (cohcarrier_gamma_h N
                     (group_carrier(unit_group(integer_mod_ring N))) INTER
                   cohcarrier_gamma0_upper l) |x|
                x IN cohcarrier_gamma_h N
                       (group_carrier(unit_group(integer_mod_ring N)))} /\
          left_coset (subgroup_generated (special_linear_group integer_ring)
                       (cohcarrier_gamma_h N
                         (group_carrier(unit_group(integer_mod_ring N)))))
            g X =
          X
          ==> group_transfer_element
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h N
                    (group_carrier(unit_group(integer_mod_ring N))))) g X IN
              cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N))) /\
              group_transfer_element
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h N
                    (group_carrier(unit_group(integer_mod_ring N))))) g X IN
              cohcarrier_gamma0_upper l /\
              group_pow (special_linear_group integer_ring)
               (group_transfer_element
                 (subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h N
                     (group_carrier(unit_group(integer_mod_ring N))))) g X) m =
              group_id (special_linear_group integer_ring)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
                   `l:num`; `g:int^2^2`; `X:int^2^2->bool`]
      COHCARRIER_HECKE_COSET_REP) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; IN_INTER] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`]
      COHCARRIER_GAMMA_H_CLOSED) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(@y. y IN (X:int^2^2->bool)) IN
      group_carrier(special_linear_group integer_ring) /\
      (g:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                   `special_linear_group integer_ring:(int^2^2)group`;
                   `group_conjugation (special_linear_group integer_ring)
                     (group_inv (special_linear_group integer_ring)
                       (@y. y IN (X:int^2^2->bool)))`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION; GROUP_INV] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:int^2^2`; `m:num`]) THEN
    ASM_SIMP_TAC[group_conjugation; GROUP_INV_INV; GROUP_INV; GROUP_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_LINV]) in
  let mc90_h1_conj_upper_quotient_mul = prove
   (`!r N (H:int->bool) l (V:B group) (e:R->B->B) f x y.
          H subgroup_of unit_group(integer_mod_ring N) /\ ~(l = 0) /\
          module r (V,e) /\ f IN group_carrier(FST(cohcarrier_h1 N H (V,e))) /\
          x IN cohcarrier_gamma_h N H /\ x IN cohcarrier_gamma0_upper l /\
          y IN cohcarrier_gamma_h N H /\ y IN cohcarrier_gamma0_upper l
          ==> group_mul V
               (f(cohcarrier_conj_upper l
                   (group_mul (special_linear_group integer_ring) x y)))
               (group_inv V (f(group_mul (special_linear_group integer_ring)
                                 x y))) =
              group_mul V
               (group_mul V (f(cohcarrier_conj_upper l x)) (group_inv V (f x)))
               (group_mul V (f(cohcarrier_conj_upper l y))
                  (group_inv V (f y)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `V:B group`;
                   `e:R->B->B`; `f:int^2^2->B`]
      COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cohcarrier_conj_upper l x IN cohcarrier_gamma_h N H /\
      cohcarrier_conj_upper l y IN cohcarrier_gamma_h N H`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_MUL] THEN
    MP_TAC(ISPEC `V:B group` ABELIAN_GROUP_MUL_AC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `f(cohcarrier_conj_upper l x) IN group_carrier V /\
      f(cohcarrier_conj_upper l y) IN group_carrier V /\
      f x IN group_carrier V /\ f y IN group_carrier V /\
      group_inv V ((f:int^2^2->B) x) IN group_carrier V /\
      group_inv V ((f:int^2^2->B) y) IN group_carrier (V:B group)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL; GROUP_INV]) in
  prove
   (`!r N l (V:B group) (e:R->B->B) f (g:int^2^2) n.
          ~(N = 0) /\ prime l /\ ~(l divides N) /\ module r (V,e) /\
          f IN group_carrier(FST(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (V,e))) /\
          g IN cohcarrier_gamma_h N
                 (group_carrier(unit_group(integer_mod_ring N))) /\
          ~(n = 0) /\
          group_pow (special_linear_group integer_ring) g n =
          group_id (special_linear_group integer_ring)
          ==> cohcarrier_hecke_t N
                (group_carrier(unit_group(integer_mod_ring N))) l (V,e) f g =
              group_pow V (f g) (l + 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`;
        `group_carrier(unit_group(integer_mod_ring N))`;
                   `V:B group`; `e:R->B->B`; `f:int^2^2->B`]
      COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`]
      COHCARRIER_GAMMA_H_CLOSED) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism
       (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring
              N)))),
        V) (f:int^2^2->B)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   COHCARRIER_GAMMA_H_SUBGROUP; CARRIER_SUBGROUP_OF;
                   CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
        `l:num`]
      COHCARRIER_HECKE_T_COSETS) THEN
    MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
        `l:num`]
      COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME) THEN
    ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY; CARRIER_SUBGROUP_OF] THEN
    ABBREV_TAC
     `cs = {left_coset (subgroup_generated
                          (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N
                              (group_carrier(unit_group(integer_mod_ring N)))))
                                  x
              (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring
                  N))) INTER
               cohcarrier_gamma0_upper l) |x|
            x IN cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N)))}` THEN
    DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!X. X IN cs
          ==> (group_transfer_element (subgroup_generated (special_linear_group
              integer_ring) (cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N))))) g X) IN
                      cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring N))) /\
              (group_transfer_element (subgroup_generated (special_linear_group
                  integer_ring) (cohcarrier_gamma_h N
                      (group_carrier(unit_group(integer_mod_ring N))))) g X) IN
                          cohcarrier_gamma0_upper l`
    ASSUME_TAC THENL
     [X_GEN_TAC `X:int^2^2->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring
               N))))`;
        `cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N)))
            INTER
         cohcarrier_gamma0_upper l`;
        `g:int^2^2`; `X:int^2^2->bool`] GROUP_TRANSFER_ELEMENT) THEN
      ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   COHCARRIER_GAMMA_H_SUBGROUP; CARRIER_SUBGROUP_OF] THEN
      SIMP_TAC[IN_INTER];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul V
       (group_sum V cs
         (\X. group_mul V (f(cohcarrier_conj_upper l (group_transfer_element
             (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h N
                     (group_carrier(unit_group(integer_mod_ring N))))) g X)))
                (group_inv V (f (group_transfer_element (subgroup_generated
                    (special_linear_group integer_ring) (cohcarrier_gamma_h N
                        (group_carrier(unit_group(integer_mod_ring N))))) g
                            X)))))
       (group_sum V cs (\X. (f:int^2^2->B) (group_transfer_element
           (subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring
                   N))))) g X)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_ABELIAN_MUL_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `X:int^2^2->bool` THEN DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN
       `f(cohcarrier_conj_upper l (group_transfer_element (subgroup_generated
           (special_linear_group integer_ring) (cohcarrier_gamma_h N
               (group_carrier(unit_group(integer_mod_ring N))))) g X)) IN
                   group_carrier V /\
        (f:int^2^2->B) (group_transfer_element (subgroup_generated
            (special_linear_group integer_ring) (cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N))))) g X) IN
                    group_carrier V /\
        group_inv V ((f:int^2^2->B) (group_transfer_element (subgroup_generated
            (special_linear_group integer_ring) (cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N))))) g X)) IN
                    group_carrier V`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum V cs
       (\X. group_mul V (f(cohcarrier_conj_upper l (group_transfer_element
           (subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring
                   N))))) g X)))
              (group_inv V ((f:int^2^2->B) (group_transfer_element
                  (subgroup_generated (special_linear_group integer_ring)
                      (cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring N))))) g
                              X)))) = group_id V`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring
               N))))`;
        `cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N)))
            INTER
         cohcarrier_gamma0_upper l`;
        `V:B group`;
        `\t. group_mul V (f(cohcarrier_conj_upper l t))
               (group_inv V ((f:int^2^2->B) t))`;
        `g:int^2^2`] GROUP_TRANSFER_SUM_EQ_ID_OF_POWERS) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   COHCARRIER_GAMMA_H_SUBGROUP; CARRIER_SUBGROUP_OF] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; GROUP_POW_SUBGROUP_GENERATED]
          THEN
      ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF; CARRIER_SUBGROUP_OF]
          THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; COHCARRIER_CONJ_UPPER_IN_GAMMA_H];
        REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        MP_TAC(ISPECL [`r:R ring`; `N:num`;
            `group_carrier(unit_group(integer_mod_ring N))`;
                       `l:num`; `V:B group`; `e:R->B->B`; `f:int^2^2->B`;
                       `x:int^2^2`; `y:int^2^2`]
          mc90_h1_conj_upper_quotient_mul) THEN
        ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`X:int^2^2->bool`; `j:num`] THEN STRIP_TAC THEN
      BETA_TAC THEN
      MP_TAC(ISPECL [`N:num`; `l:num`;
                     `group_pow (special_linear_group integer_ring) (g:int^2^2)
                         j`;
                     `n:num`; `X:int^2^2->bool`]
        mc90_transfer_fixed_finite_order) THEN
      SUBGOAL_THEN
       `(g:int^2^2) IN group_carrier(special_linear_group integer_ring)`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_POW_POW] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]
          THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`r:R ring`; `N:num`; `l:num`; `V:B group`; `e:R->B->B`;
                     `f:int^2^2->B`;
                     `group_transfer_element
                       (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N
                             (group_carrier(unit_group(integer_mod_ring N)))))
                       (group_pow (special_linear_group integer_ring) g j)
                       (X:int^2^2->bool)`; `n:num`]
        mc90_h1_conj_upper_finite_order) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_RINV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring
             N))))`;
      `cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N)))
          INTER
       cohcarrier_gamma0_upper l`;
      `V:B group`; `f:int^2^2->B`; `g:int^2^2`]
     GROUP_TRANSFER_SUM_OF_HOMOMORPHISM_POW_INDEX) THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP; CARRIER_SUBGROUP_OF] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* T_l on a homomorphism f of Gamma_0(N) that is trivial on Gamma_0(N) n     *)
(* Gamma(M), for a prime l dividing neither N nor M. Such an f depends on a  *)
(* matrix only through its entries mod M (MCQ_CONG). With l lt = 1 mod N M   *)
(* let af(a,b,c,d) = f(a',b',c',d') for any (a',b',c',d') in Gamma_0(N)      *)
(* congruent to (a,lt b,l c,d) mod N M (MCQ_AFEX): af is a homomorphism of   *)
(* Gamma_0(N) (MCQ_AFHOM) and f o conj_upper l = af on the upper group       *)
(* (MCQ_AFUP), so T_l f (g) is the transfer of af at g: af(g) to the power l *)
(* + 1 (HG_TSUM). And af and f have the same (l + 1)-th powers: on the       *)
(* matrices with lower left entry divisible by N M (MCQ_UQ, MCQ_PUP), on the *)
(* lower unipotent ones (MCQ_PLOW) and on products (MCQ_PMUL), and every     *)
(* element of Gamma_0(N) is a product of three such matrices (MCQ_PSI).      *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_EQ_SMUL_OF_FORALL_MEM_GAMMA_APPLY_EQ_ZERO_OF_NOT_DVD =
  let HG_TSUM = prove
   (`!N l (V:B group) (e:R->B->B) (f:int^2^2->B) (af:int^2^2->B) g.
          prime l /\ ~(l divides N) /\ abelian_group V /\
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
                            (cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N)))),V) af /\
                    (!k. k IN cohcarrier_gamma_h N
              (group_carrier(unit_group(integer_mod_ring N))) /\ k IN
              cohcarrier_gamma0_upper l
               ==> f(cohcarrier_conj_upper l k) = af k) /\
                    g IN cohcarrier_gamma_h N
              (group_carrier(unit_group(integer_mod_ring N)))
                    ==> cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) l (V,e) f g =
              group_pow V (af g) (l + 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
        MP_TAC(ISPECL [`N:num`; `(group_carrier(unit_group(integer_mod_ring
        N)))`; `l:num`] COHCARRIER_HECKE_T_COSETS) THEN
        MP_TAC(ISPECL [`N:num`; `(group_carrier(unit_group(integer_mod_ring
        N)))`; `l:num`]
      COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME) THEN
    ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY; CARRIER_SUBGROUP_OF] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h N
             (group_carrier(unit_group(integer_mod_ring N))))`;
            `cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring
          N))) INTER cohcarrier_gamma0_upper l`;
      `V:B group`; `af:int^2^2->B`; `g:int^2^2`]
     GROUP_TRANSFER_SUM_OF_HOMOMORPHISM_POW_INDEX) THEN
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
        COHCARRIER_GAMMA_H_SUBGROUP;
                 CARRIER_SUBGROUP_OF;
                 COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `X:int^2^2->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h N
             (group_carrier(unit_group(integer_mod_ring N))))`;
            `cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring
          N))) INTER cohcarrier_gamma0_upper l`;
      `g:int^2^2`; `X:int^2^2->bool`] GROUP_TRANSFER_ELEMENT) THEN
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
        COHCARRIER_GAMMA_H_SUBGROUP;
                 CARRIER_SUBGROUP_OF;
                 COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF] THEN
    REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let MCQ_CONG = prove
   (`!N M (V:B group) (f:int^2^2->B) a b c d a' b' c' d'.
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 N),V) f /\
          (!g. g IN congruence_subgroup_0 N /\
               g IN principal_congruence_subgroup M ==> f g = group_id V) /\
          ring_mat2 a b c d IN congruence_subgroup_0 N /\
          ring_mat2 a' b' c' d' IN congruence_subgroup_0 N /\
          (a' == a) (mod &M) /\ (b' == b) (mod &M) /\
          (c' == c) (mod &M) /\ (d' == d) (mod &M)
          ==> f(ring_mat2 a' b' c' d') = f(ring_mat2 a b c d)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY (fun t -> MP_TAC(GEN_REWRITE_RULE I
        [IN_CONGRUENCE_SUBGROUP_0_MAT2] (ASSUME t)))
     [`ring_mat2 a b c d IN congruence_subgroup_0 N`;
      `ring_mat2 a' b' c' d' IN congruence_subgroup_0 N`] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mat2 a' b' c' d' =
                  group_mul (special_linear_group integer_ring)
                    (ring_mat2 a b c d)
                    (ring_mat2 (d * a' - b * c') (d * b' - b * d')
                       (a * c' - c * a') (a * d' - c * b'))` SUBST1_TAC THENL
     [    REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
      UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_mat2 (d * a' - b * c') (d * b' - b * d')
                                              (a * c' - c * a') (a * d' - c *
                           b')) IN congruence_subgroup_0 N /\
                  (ring_mat2 (d * a' - b * c') (d * b' - b * d')
                                              (a * c' - c * a') (a * d' - c *
                           b')) IN principal_congruence_subgroup M`
    STRIP_ASSUME_TAC THENL
     [    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2] THEN
      MATCH_MP_TAC(TAUT `p /\ q /\ r ==> (p /\ q) /\ (p /\ r)`) THEN
      REPEAT CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`a * d - b * c:int = &1`; `a' * d' - b' * c':int = &1`] THEN
        CONV_TAC INT_RING;
        MAP_EVERY UNDISCH_TAC
         [`&N divides (c:int)`; `&N divides (c':int)`] THEN
        INTEGER_TAC;
        ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`a * d - b * c:int = &1`; `(a':int == a) (mod &M)`;
        `(b':int == b) (mod &M)`; `(c':int == c) (mod &M)`;
        `(d':int == d) (mod &M)`] THEN
      INTEGER_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(ring_mat2 (d * a' - b * c') (d * b' - b * d')
                                              (a * c' - c * a') (a * d' - c *
                           b')):int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RID]) in
  let MCQ_CONJ1 = prove
   (`!G (H:A->bool) (V:B group) (f:A->B) x k.
          H subgroup_of G /\ abelian_group V /\
          group_homomorphism(subgroup_generated G H,V) f /\ x IN H /\ k IN H
          ==> f(group_mul G (group_mul G x k) (group_inv G x)) = f k`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G x k IN (H:A->bool) /\ group_inv G x IN H`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(f:A->B) x IN group_carrier V /\ f k IN group_carrier V`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul V ((f:A->B) x) (f k) = group_mul V (f k) (f x)`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[abelian_group];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID]]) in
  let MCQ_TW2 = prove
   (`!N M (V:B group) (f:int^2^2->B) x y a b c d a' b' c' d'.
          abelian_group V /\
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 N),V) f /\
          (!g. g IN congruence_subgroup_0 N /\
               g IN principal_congruence_subgroup M ==> f g = group_id V) /\
          (x * y == &1) (mod (&N * &M)) /\
          ring_mat2 a b c d IN congruence_subgroup_0 N /\
          ring_mat2 a' b' c' d' IN congruence_subgroup_0 N /\
          (a' == a) (mod &M) /\ (b' == x * x * b) (mod &M) /\
          (c' == y * y * c) (mod &M) /\ (d' == d) (mod &M)
          ==> f(ring_mat2 a' b' c' d') = f(ring_mat2 a b c d)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`&N * &M:int`; `x:int`; `&0:int`; `&0:int`; `y:int`]
      INT_DET2_LIFT) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(x * y:int == &1) (mod (&N * &M))` THEN INTEGER_TAC;
      REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_mat2 p q r s IN congruence_subgroup_0 N`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        UNDISCH_TAC `(r:int == &0) (mod (&N * &M))` THEN INTEGER_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                   `congruence_subgroup_0 N`; `V:B group`; `f:int^2^2->B`;
                   `ring_mat2 p q r s:int^2^2`;
                   `ring_mat2 a b c d:int^2^2`] MCQ_CONJ1) THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring)
         (ring_mat2 p q r s) (ring_mat2 a b c d))
       (group_inv (special_linear_group integer_ring) (ring_mat2 p q r s))
      IN congruence_subgroup_0 N`
    MP_TAC THENL
     [MP_TAC(SPEC `N:num` CONGRUENCE_SUBGROUP_0) THEN
      REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN DISCH_TAC] THEN
    MATCH_MP_TAC MCQ_CONG THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `M:num`; `V:B group`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(a':int == a) (mod &M)`; `(q:int == &0) (mod (&N * &M))`;
        `(r:int == &0) (mod (&N * &M))`; `p * s - q * r:int = &1`];
      MAP_EVERY UNDISCH_TAC
       [`(b':int == x * x * b) (mod &M)`; `(p:int == x) (mod (&N * &M))`;
        `(q:int == &0) (mod (&N * &M))`];
      MAP_EVERY UNDISCH_TAC
       [`(c':int == y * y * c) (mod &M)`; `(s:int == y) (mod (&N * &M))`;
        `(r:int == &0) (mod (&N * &M))`];
      MAP_EVERY UNDISCH_TAC
       [`(d':int == d) (mod &M)`; `(q:int == &0) (mod (&N * &M))`;
        `(r:int == &0) (mod (&N * &M))`; `p * s - q * r:int = &1`]] THEN
    INTEGER_TAC) in
  let MCQ_TWLIFT = prove
   (`!N M l lt a b c d.
          (&l * lt == &1) (mod (&N * &M)) /\
          ring_mat2 a b c d IN congruence_subgroup_0 N
          ==> ?a' b' c' d'.
                ring_mat2 a' b' c' d' IN congruence_subgroup_0 N /\
                (a' == a) (mod (&N * &M)) /\ (b' == lt * b) (mod (&N * &M)) /\
                (c' == &l * c) (mod (&N * &M)) /\ (d' == d) (mod (&N * &M))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`&N * &M:int`; `a:int`; `lt * b:int`; `&l * c:int`; `d:int`]
      INT_DET2_LIFT) THEN
    ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(&l * lt == &1) (mod (&N * &M:int))`; `a * d - b * c:int = &1`] THEN
      INTEGER_TAC;
      REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
    MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(c':int == &l * c) (mod (&N * &M))`; `&N divides (c:int)`] THEN
    INTEGER_TAC) in
  let MCQ_AFEX = prove
   (`!N M l lt (V:B group) (f:int^2^2->B).
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 N),V) f /\
          (!g. g IN congruence_subgroup_0 N /\
               g IN principal_congruence_subgroup M ==> f g = group_id V)
          ==> ?af:int^2^2->B.
               !a b c d a' b' c' d'.
                 ring_mat2 a b c d IN congruence_subgroup_0 N /\
                 ring_mat2 a' b' c' d' IN congruence_subgroup_0 N /\
                 (a' == a) (mod (&N * &M)) /\ (b' == lt * b) (mod (&N * &M)) /\
                 (c' == &l * c) (mod (&N * &M)) /\ (d' == d) (mod (&N * &M))
                 ==> af(ring_mat2 a b c d) = f(ring_mat2 a' b' c' d')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC
     `\k:int^2^2. (f:int^2^2->B)
        (@k'. k' IN congruence_subgroup_0 N /\
              (k'$1$1 == k$1$1) (mod (&N * &M)) /\
              (k'$1$2 == lt * k$1$2) (mod (&N * &M)) /\
              (k'$2$1 == &l * k$2$1) (mod (&N * &M)) /\
              (k'$2$2 == k$2$2) (mod (&N * &M)))` THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    SUBGOAL_THEN
     `!k:int^2^2. k IN congruence_subgroup_0 N /\
                  (k$1$1 == a) (mod (&N * &M)) /\
                  (k$1$2 == lt * b) (mod (&N * &M)) /\
                  (k$2$1 == &l * c) (mod (&N * &M)) /\
                  (k$2$2 == d) (mod (&N * &M))
                  ==> (f:int^2^2->B) k = f(ring_mat2 a' b' c' d')`
    MATCH_MP_TAC THENL
     [REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
      MAP_EVERY X_GEN_TAC [`a2:int`; `b2:int`; `c2:int`; `d2:int`] THEN
      STRIP_TAC THEN MATCH_MP_TAC MCQ_CONG THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `M:num`; `V:B group`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(a2:int == a) (mod (&N * &M))`;
                               `(a':int == a) (mod (&N * &M))`];
        MAP_EVERY UNDISCH_TAC [`(b2:int == lt * b) (mod (&N * &M))`;
                               `(b':int == lt * b) (mod (&N * &M))`];
        MAP_EVERY UNDISCH_TAC [`(c2:int == &l * c) (mod (&N * &M))`;
                               `(c':int == &l * c) (mod (&N * &M))`];
        MAP_EVERY UNDISCH_TAC [`(d2:int == d) (mod (&N * &M))`;
                               `(d':int == d) (mod (&N * &M))`]] THEN
      INTEGER_TAC;
      CONV_TAC SELECT_CONV THEN EXISTS_TAC `ring_mat2 a' b' c' d':int^2^2` THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT]]) in
  let MCQ_AFHOM = prove
   (`!N M l lt (V:B group) (f:int^2^2->B) (af:int^2^2->B).
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 N),V) f /\
          (&l * lt == &1) (mod (&N * &M)) /\
          (!a b c d a' b' c' d'.
                 ring_mat2 a b c d IN congruence_subgroup_0 N /\
                 ring_mat2 a' b' c' d' IN congruence_subgroup_0 N /\
                 (a' == a) (mod (&N * &M)) /\ (b' == lt * b) (mod (&N * &M)) /\
                 (c' == &l * c) (mod (&N * &M)) /\ (d' == d) (mod (&N * &M))
                 ==> af(ring_mat2 a b c d) = f(ring_mat2 a' b' c' d'))
          ==> group_homomorphism
               (subgroup_generated (special_linear_group integer_ring)
                 (congruence_subgroup_0 N),V) af`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
        REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE;
        FORALL_RING_MAT2] THEN
    CONJ_TAC THENL
          [MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
         DISCH_TAC THEN
      MP_TAC(SPECL [`N:num`; `M:num`; `l:num`; `lt:int`; `a:int`; `b:int`;
                    `c:int`; `d:int`] MCQ_TWLIFT) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `c1:int`; `d1:int`] THEN
      STRIP_TAC THEN
            SUBGOAL_THEN `(af:int^2^2->B)(ring_mat2 a b c d) =
          (f:int^2^2->B)(ring_mat2 a1 b1 c1 d1)`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                         `e:int`; `g:int`; `h:int`; `i:int`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `M:num`; `l:num`; `lt:int`; `a:int`; `b:int`;
                  `c:int`; `d:int`] MCQ_TWLIFT) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `c1:int`; `d1:int`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `M:num`; `l:num`; `lt:int`; `e:int`; `g:int`;
                  `h:int`; `i:int`] MCQ_TWLIFT) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e1:int`; `g1:int`; `h1:int`; `i1:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
          `(af:int^2^2->B)(ring_mat2 a b c d) = (f:int^2^2->B)(ring_mat2 a1 b1
         c1 d1) /\
      (af:int^2^2->B)(ring_mat2 e g h i) = f(ring_mat2 (e1:int) g1 h1 i1)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (V:B group)
        ((f:int^2^2->B)(ring_mat2 (a1:int) b1 c1 d1))
        (f(ring_mat2 (e1:int) g1 h1 i1)) =
      f(group_mul (special_linear_group integer_ring)
         (ring_mat2 a1 b1 c1 d1) (ring_mat2 e1 g1 h1 i1))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
        (ring_mat2 (a:int) b c d) (ring_mat2 e g h i)
      IN congruence_subgroup_0 N /\
      group_mul (special_linear_group integer_ring)
        (ring_mat2 (a1:int) b1 c1 d1) (ring_mat2 e1 g1 h1 i1)
      IN congruence_subgroup_0 N`
    MP_TAC THENL
     [MP_TAC(SPEC `N:num` CONGRUENCE_SUBGROUP_0) THEN
      REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[];
      REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN STRIP_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(a1:int == a) (mod (&N * &M))`; `(e1:int == e) (mod (&N * &M))`;
        `(b1:int == lt * b) (mod (&N * &M))`;
        `(h1:int == &l * h) (mod (&N * &M))`;
        `(&l * lt:int == &1) (mod (&N * &M))`];
      MAP_EVERY UNDISCH_TAC
       [`(a1:int == a) (mod (&N * &M))`; `(g1:int == lt * g) (mod (&N * &M))`;
        `(b1:int == lt * b) (mod (&N * &M))`; `(i1:int == i) (mod (&N * &M))`];
      MAP_EVERY UNDISCH_TAC
       [`(c1:int == &l * c) (mod (&N * &M))`; `(e1:int == e) (mod (&N * &M))`;
        `(d1:int == d) (mod (&N * &M))`; `(h1:int == &l * h) (mod (&N * &M))`];
      MAP_EVERY UNDISCH_TAC
       [`(c1:int == &l * c) (mod (&N * &M))`;
        `(g1:int == lt * g) (mod (&N * &M))`;
        `(d1:int == d) (mod (&N * &M))`; `(i1:int == i) (mod (&N * &M))`;
        `(&l * lt:int == &1) (mod (&N * &M))`]] THEN
    INTEGER_TAC) in
  let MCQ_AFUP = prove
   (`!N M l lt (f:int^2^2->B) (af:int^2^2->B) k.
          ~(l = 0) /\ (&l * lt == &1) (mod (&N * &M)) /\
          (!a b c d a' b' c' d'.
                 ring_mat2 a b c d IN congruence_subgroup_0 N /\
                 ring_mat2 a' b' c' d' IN congruence_subgroup_0 N /\
                 (a' == a) (mod (&N * &M)) /\ (b' == lt * b) (mod (&N * &M)) /\
                 (c' == &l * c) (mod (&N * &M)) /\ (d' == d) (mod (&N * &M))
                 ==> af(ring_mat2 a b c d) = f(ring_mat2 a' b' c' d')) /\
          k IN congruence_subgroup_0 N /\ k IN cohcarrier_gamma0_upper l
          ==> f(cohcarrier_conj_upper l k) = af k`,
    REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
                   `l:num`; `ring_mat2 a b c d:int^2^2`]
      COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
    ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP] THEN
    UNDISCH_TAC `ring_mat2 a b c d IN cohcarrier_gamma0_upper l` THEN
    REWRITE_TAC[cohcarrier_gamma0_upper; cohcarrier_conj_upper; IN_ELIM_THM;
                RING_MAT2_COMPONENT] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides] o CONJUNCT2) THEN
    ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[INT_CONG_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
              `!q lt l n:int. (l * lt == &1) (mod n) ==> (q == lt * l * q)
           (mod n)`) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[INTEGER_RULE `!c l n:int. (c * l == l * c) (mod n)`]]) in
  let MCQ_EPOW = prove
   (`!G (H:A->bool) (V:B group) (f:A->B) (E:int->A).
          H subgroup_of G /\ group_homomorphism(subgroup_generated G H,V) f /\
          E(&0) = group_id G /\ (!y. E y IN H) /\
          (!y w. E(y + w) = group_mul G (E y) (E w))
          ==> !k y. group_pow V (f(E y)) k = f(E(&k * y))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    INDUCT_TAC THEN GEN_TAC THEN
    ASM_REWRITE_TAC[group_pow; INT_MUL_LZERO] THEN
    SUBGOAL_THEN `&(SUC k) * y:int = y + &k * y` SUBST1_TAC THENL
     [REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN CONV_TAC INT_RING;
      ASM_SIMP_TAC[]]) in
  let MCQ_UQ = prove
   (`!N M l lt (V:B group) (f:int^2^2->B) z.
          abelian_group V /\
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 N),V) f /\
          (!g. g IN congruence_subgroup_0 N /\
               g IN principal_congruence_subgroup M ==> f g = group_id V) /\
          (&l * lt == &1) (mod (&N * &M))
                    ==> group_pow V (f(ring_mat2 (&1) ((lt - &1) * z) (&0)
              (&1))) (l + 1) =
              group_id V`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y:int. ring_mat2 (&1) y (&0) (&1) IN congruence_subgroup_0 N`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INT_DIVIDES_0] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!y w. (f:int^2^2->B)(ring_mat2 (&1) (y + w) (&0) (&1)) =
            group_mul V (f(ring_mat2 (&1) y (&0) (&1)))
                        (f(ring_mat2 (&1) w (&0) (&1)))`
    (LABEL_TAC "uadd") THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN
       `ring_mat2 (&1) (y + w) (&0) (&1) =
        group_mul (special_linear_group integer_ring)
         (ring_mat2 (&1) y (&0) (&1)) (ring_mat2 (&1) (w:int) (&0) (&1))`
      SUBST1_TAC THENL
       [REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
        INT_ARITH_TAC;
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `M:num`; `V:B group`; `f:int^2^2->B`; `&l:int`;
                  `lt:int`; `&1:int`; `lt * z:int`; `&0:int`; `&1:int`;
                  `&1:int`; `&l * z:int`; `&0:int`; `&1:int`] MCQ_TW2) THEN
    ASM_REWRITE_TAC[INT_CONG_REFL; INT_MUL_RZERO] THEN ANTS_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!l lt z N M:int. (l * lt == &1) (mod (N * M))
                         ==> (l * z == l * l * lt * z) (mod M)`) THEN
      EXISTS_TAC `&N:int` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                   `congruence_subgroup_0 N`; `V:B group`; `f:int^2^2->B`;
                   `\y:int. ring_mat2 (&1) y (&0) (&1):int^2^2`] MCQ_EPOW) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0] THEN ANTS_TAC THENL
     [REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
      INT_ARITH_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    SUBGOAL_THEN
     `(f:int^2^2->B)(ring_mat2 (&1) (&(l + 1) * (lt - &1) * z) (&0) (&1)) =
      f(ring_mat2 (&1) ((lt - &l) * z) (&0) (&1))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MCQ_CONG THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `M:num`; `V:B group`] THEN
      ASM_REWRITE_TAC[INT_CONG_REFL] THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!l lt z N M:int. (l * lt == &1) (mod (N * M))
                                                  ==> ((l + &1) * (lt - &1) *
                             z == (lt - l) * z) (mod M)`) THEN
      EXISTS_TAC `&N:int` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:int^2^2->B)(ring_mat2 (&1) (lt * z) (&0) (&1)) =
      group_mul V (f(ring_mat2 (&1) ((lt - &l) * z) (&0) (&1)))
                  (f(ring_mat2 (&1) (&l * z) (&0) (&1)))`
    MP_TAC THENL
     [USE_THEN "uadd" (fun th -> REWRITE_TAC[GSYM th]) THEN AP_TERM_TAC THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_RING;
      ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_LID_EQ]) in
  let MCQ_PUP = prove
   (`!N M l lt (V:B group) (f:int^2^2->B) (af:int^2^2->B) p q r s.
          abelian_group V /\
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 N),V) f /\
          (!g. g IN congruence_subgroup_0 N /\
               g IN principal_congruence_subgroup M ==> f g = group_id V) /\
          (&l * lt == &1) (mod (&N * &M)) /\
          (!a b c d a' b' c' d'.
                 ring_mat2 a b c d IN congruence_subgroup_0 N /\
                 ring_mat2 a' b' c' d' IN congruence_subgroup_0 N /\
                 (a' == a) (mod (&N * &M)) /\ (b' == lt * b) (mod (&N * &M)) /\
                 (c' == &l * c) (mod (&N * &M)) /\ (d' == d) (mod (&N * &M))
                 ==> af(ring_mat2 a b c d) = f(ring_mat2 a' b' c' d')) /\
          ring_mat2 p q r s IN congruence_subgroup_0 N /\
          (r == &0) (mod (&N * &M))
          ==> group_pow V (af(ring_mat2 p q r s)) (l + 1) =
              group_pow V (f(ring_mat2 p q r s)) (l + 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
        [IN_CONGRUENCE_SUBGROUP_0_MAT2]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 (&1) ((lt - &1) * s * q) (&0) (&1) IN congruence_subgroup_0 N`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INT_DIVIDES_0] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(af:int^2^2->B)(ring_mat2 p q r s) =
      f(group_mul (special_linear_group integer_ring) (ring_mat2 p q r s)
          (ring_mat2 (&1) ((lt - &1) * s * q) (&0) (&1)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN REPEAT CONJ_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`p * s - q * r:int = &1`; `&N divides (r:int)`;
                `(r:int == &0) (mod (&N * &M))`; `(&l * lt:int == &1) (mod (&N
            * &M))`] THEN
      INTEGER_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW] THEN
    MP_TAC(SPECL [`N:num`; `M:num`; `l:num`; `lt:int`; `V:B group`;
                  `f:int^2^2->B`; `s * q:int`] MCQ_UQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_POW]) in
  let MCQ_PLOW = prove
   (`!N M l lt (V:B group) (f:int^2^2->B) (af:int^2^2->B) t.
          abelian_group V /\
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 N),V) f /\
          (!g. g IN congruence_subgroup_0 N /\
               g IN principal_congruence_subgroup M ==> f g = group_id V) /\
          (&l * lt == &1) (mod (&N * &M)) /\
          (!a b c d a' b' c' d'.
                 ring_mat2 a b c d IN congruence_subgroup_0 N /\
                 ring_mat2 a' b' c' d' IN congruence_subgroup_0 N /\
                 (a' == a) (mod (&N * &M)) /\ (b' == lt * b) (mod (&N * &M)) /\
                 (c' == &l * c) (mod (&N * &M)) /\ (d' == d) (mod (&N * &M))
                 ==> af(ring_mat2 a b c d) = f(ring_mat2 a' b' c' d'))
          ==> group_pow V (af(ring_mat2 (&1) (&0) (&N * t) (&1))) (l + 1) =
              group_pow V (f(ring_mat2 (&1) (&0) (&N * t) (&1))) (l + 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!t:int. ring_mat2 (&1) (&0) (&N * t) (&1) IN congruence_subgroup_0 N`
    ASSUME_TAC THENL
          [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN GEN_TAC THEN
         CONJ_TAC THENL
       [INT_ARITH_TAC; REWRITE_TAC[int_divides] THEN MESON_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!y w. (f:int^2^2->B)(ring_mat2 (&1) (&0) (&N * (y + w)) (&1)) =
            group_mul V (f(ring_mat2 (&1) (&0) (&N * y) (&1)))
                        (f(ring_mat2 (&1) (&0) (&N * w) (&1)))`
    (LABEL_TAC "eadd") THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN
       `ring_mat2 (&1) (&0) (&N * (y + w)) (&1) =
        group_mul (special_linear_group integer_ring)
         (ring_mat2 (&1) (&0) (&N * y) (&1))
         (ring_mat2 (&1) (&0) (&N * w) (&1):int^2^2)`
      SUBST1_TAC THENL
       [REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
        CONV_TAC INT_RING;
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(af:int^2^2->B)(ring_mat2 (&1) (&0) (&N * t) (&1)) =
      f(ring_mat2 (&1) (&0) (&N * (&l * t)) (&1))`
    SUBST1_TAC THENL
          [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[INT_CONG_REFL;
         INT_MUL_RZERO] THEN
            REWRITE_TAC[INTEGER_RULE `!N l t n:int. (N * l * t == l * N * t)
          (mod n)`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                   `congruence_subgroup_0 N`; `V:B group`; `f:int^2^2->B`;
                   `\t:int. ring_mat2 (&1) (&0) (&N * t) (&1):int^2^2`]
      MCQ_EPOW) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0] THEN ANTS_TAC THENL
     [REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
      REPEAT STRIP_TAC THEN CONV_TAC INT_RING;
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(SPECL [`N:num`; `M:num`; `V:B group`; `f:int^2^2->B`; `lt:int`;
                  `&l:int`; `&1:int`; `&0:int`; `&N * t:int`; `&1:int`;
                  `&1:int`; `&0:int`; `&N * (&l * &l * t):int`; `&1:int`]
      MCQ_TW2) THEN
    ASM_REWRITE_TAC[INT_CONG_REFL; INT_MUL_RZERO] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(INTEGER_RULE
         `!l lt n:int. (l * lt == &1) (mod n) ==> (lt * l == &1) (mod n)`) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[INTEGER_RULE
         `!N l t n:int. (N * l * l * t == l * l * N * t) (mod n)`]];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (&1) (&0) (&N * &(l + 1) * &l * t) (&1):int^2^2 =
      ring_mat2 (&1) (&0) (&N * (&l * &l * t + &l * t)) (&1) /\
      ring_mat2 (&1) (&0) (&N * &(l + 1) * t) (&1):int^2^2 =
      ring_mat2 (&1) (&0) (&N * (t + &l * t)) (&1)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[RING_MAT2_EQ; GSYM INT_OF_NUM_ADD] THEN CONV_TAC INT_RING;
      USE_THEN "eadd" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]]) in
  let MCQ_PMUL = prove
   (`!N (V:B group) (f:int^2^2->B) (af:int^2^2->B) n x y.
          abelian_group V /\
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 N),V) f /\
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 N),V) af /\
          x IN congruence_subgroup_0 N /\ y IN congruence_subgroup_0 N /\
          group_pow V (af x) n = group_pow V (f x) n /\
          group_pow V (af y) n = group_pow V (f y) n
                    ==> group_pow V (af(group_mul (special_linear_group
              integer_ring) x y))
                n =
              group_pow V
               (f(group_mul (special_linear_group integer_ring) x y))
                n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `af(group_mul (special_linear_group integer_ring) x y) =
      group_mul V (af x) (af y) /\
      f(group_mul (special_linear_group integer_ring) x y) =
      group_mul V (f x) (f y) /\
      (af:int^2^2->B) x IN group_carrier V /\ af y IN group_carrier V /\
      (f:int^2^2->B) x IN group_carrier V /\ f y IN group_carrier V`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`group_homomorphism
          (subgroup_generated (special_linear_group integer_ring)
             (congruence_subgroup_0 N),V) (f:int^2^2->B)`;
        `group_homomorphism
          (subgroup_generated (special_linear_group integer_ring)
             (congruence_subgroup_0 N),V) (af:int^2^2->B)`] THEN
      REWRITE_TAC[group_homomorphism] THEN
      SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
      REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW]]) in
  let MCQ_PSI = prove
   (`!N M l lt (V:B group) (f:int^2^2->B) (af:int^2^2->B) g.
          abelian_group V /\
          group_homomorphism
           (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 N),V) f /\
          (!g. g IN congruence_subgroup_0 N /\
               g IN principal_congruence_subgroup M ==> f g = group_id V) /\
          (&l * lt == &1) (mod (&N * &M)) /\ ~(N = 0) /\ ~(M = 0) /\
          (!a b c d a' b' c' d'.
                 ring_mat2 a b c d IN congruence_subgroup_0 N /\
                 ring_mat2 a' b' c' d' IN congruence_subgroup_0 N /\
                 (a' == a) (mod (&N * &M)) /\ (b' == lt * b) (mod (&N * &M)) /\
                 (c' == &l * c) (mod (&N * &M)) /\ (d' == d) (mod (&N * &M))
                 ==> af(ring_mat2 a b c d) = f(ring_mat2 a' b' c' d')) /\
          g IN congruence_subgroup_0 N
          ==> group_pow V (af g) (l + 1) = group_pow V (f g) (l + 1)`,
    REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
        MP_TAC(SPECL [`N:num`; `M:num`; `l:num`; `lt:int`; `V:B group`;
        `f:int^2^2->B`;
                  `af:int^2^2->B`] MCQ_AFHOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
        [IN_CONGRUENCE_SUBGROUP_0_MAT2]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c0:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])) THEN
    MP_TAC(SPECL [`&N * &M:int`; `a:int`; `&N * c0:int`]
      INT_COPRIME_ADD_MUL_EXISTS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ];
        MATCH_MP_TAC(INTEGER_RULE
         `!a b c d n:int. a * d - b * c = &1 ==> coprime(n,gcd(a,c))`) THEN
        MAP_EVERY EXISTS_TAC [`b:int`; `d:int`] THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_TAC `t:int`)] THEN
    SUBGOAL_THEN `?ai. ((a + t * &N * c0) * ai == &1) (mod (&N * &M:int))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!x n:int. coprime(n,x) ==> ?y. (x * y == &1) (mod n)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 a b (&N * c0) d =
            group_mul (special_linear_group integer_ring) (ring_mat2 (&1)
          (--t) (&0) (&1))
              (group_mul (special_linear_group integer_ring) (ring_mat2 (&1)
           (&0) (&N * c0 * ai) (&1))
        (ring_mat2 (a + t * &N * c0) (b + t * d)
         (&N * c0 - &N * c0 * ai * (a + t * &N * c0))
         (d - &N * c0 * ai * (b + t * d))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (&1) (--t) (&0) (&1) IN congruence_subgroup_0 N /\
      ring_mat2 (&1) (&0) (&N * c0 * ai) (&1) IN congruence_subgroup_0 N /\
      ring_mat2 (a + t * &N * c0) (b + t * d)
         (&N * c0 - &N * c0 * ai * (a + t * &N * c0))
         (d - &N * c0 * ai * (b + t * d)) IN congruence_subgroup_0 N`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INT_DIVIDES_0;
                  INTEGER_RULE `!n x:int. n divides n * x`;
                  INTEGER_RULE `!n x y:int. n divides n * x - n * y`] THEN
      UNDISCH_TAC `a * d - b * (&N * c0):int = &1` THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
          `group_mul (special_linear_group integer_ring) (ring_mat2 (&1) (&0)
         (&N * c0 * ai) (&1))
       (ring_mat2 (a + t * &N * c0) (b + t * d)
         (&N * c0 - &N * c0 * ai * (a + t * &N * c0))
         (d - &N * c0 * ai * (b + t * d))) IN congruence_subgroup_0 N`
    ASSUME_TAC THENL
     [MP_TAC(SPEC `N:num` CONGRUENCE_SUBGROUP_0) THEN
      REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
        MP_TAC(SPECL [`N:num`; `M:num`; `l:num`; `lt:int`; `V:B group`;
        `f:int^2^2->B`;
                                    `af:int^2^2->B`; `&1:int`; `--t:int`;
                      `&0:int`; `&1:int`] MCQ_PUP) THEN
    ASM_REWRITE_TAC[INT_CONG_REFL] THEN
        ANTS_TAC THENL [REWRITE_TAC[FORALL_RING_MAT2] THEN FIRST_ASSUM
        ACCEPT_TAC; DISCH_TAC] THEN
        MP_TAC(SPECL [`N:num`; `M:num`; `l:num`; `lt:int`; `V:B group`;
        `f:int^2^2->B`;
                  `af:int^2^2->B`; `c0 * ai:int`] MCQ_PLOW) THEN
    ASM_REWRITE_TAC[] THEN
        ANTS_TAC THENL [REWRITE_TAC[FORALL_RING_MAT2] THEN FIRST_ASSUM
        ACCEPT_TAC; DISCH_TAC] THEN
        MP_TAC(SPECL [`N:num`; `M:num`; `l:num`; `lt:int`; `V:B group`;
        `f:int^2^2->B`;
                  `af:int^2^2->B`;
      `a + t * &N * c0:int`; `b + t * d:int`;
      `&N * c0 - &N * c0 * ai * (a + t * &N * c0):int`;
      `d - &N * c0 * ai * (b + t * d):int`] MCQ_PUP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
          [CONJ_TAC THENL [REWRITE_TAC[FORALL_RING_MAT2] THEN FIRST_ASSUM
         ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!N c0 ai A n:int.
                    (A * ai == &1) (mod n) ==> (N * c0 - N * c0 * ai * A ==
              &0) (mod n)`) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `V:B group`; `f:int^2^2->B`; `af:int^2^2->B`;
                   `l + 1`; `ring_mat2 (&1) (&0) (&N * c0 * ai) (&1):int^2^2`;
                   `ring_mat2 (a + t * &N * c0) (b + t * d)
         (&N * c0 - &N * c0 * ai * (a + t * &N * c0))
         (d - &N * c0 * ai * (b + t * d)):int^2^2`] MCQ_PMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC MCQ_PMUL THEN EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]) in
  let MCQ_H1POW = prove
   (`!N (H:int->bool) (V:B group) (e:R->B->B) (f:int^2^2->B) n.
          group_pow (FST(cohcarrier_h1 N H (V,e))) f n =
          RESTRICTION (cohcarrier_gamma_h N H) (\g. group_pow V (f g) n)`,
    REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; COHCARRIER_H1_OPS] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  prove
   (`!r N M l (V:B group) (e:R->B->B) (f:int^2^2->B).
                ~(M = 0) /\ prime l /\ ~(l divides N) /\ ~(l divides M) /\
                module r (V,e) /\
                f IN group_carrier(FST(cohcarrier_h1 N
                              (group_carrier(unit_group(integer_mod_ring N)))
                   (V,e))) /\
                (!g. g IN cohcarrier_gamma_h N
                    (group_carrier(unit_group(integer_mod_ring N))) /\
                          g IN principal_congruence_subgroup M
                          ==> f g = group_id V)
                ==> cohcarrier_hecke_t N
                            (group_carrier(unit_group(integer_mod_ring N))) l
                  (V,e) f =
                        group_pow (FST(cohcarrier_h1 N
                            (group_carrier(unit_group(integer_mod_ring N)))
                  (V,e))) f (l + 1)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[COHCARRIER_GAMMA_H_TOP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(N = 0) /\ ~(l = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_0; PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `abelian_group(V:B group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
        SUBGOAL_THEN `?lt:int. (&l * lt == &1) (mod (&N * &M))`
        STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC INT_CONG_SOLVE THEN
      REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_coprime; COPRIME_RMUL] THEN
      ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `group_carrier(unit_group(integer_mod_ring N)) subgroup_of
                  unit_group(integer_mod_ring N)` ASSUME_TAC THENL
     [REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`;
      `group_carrier(unit_group(integer_mod_ring N))`;
      `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `group_homomorphism (subgroup_generated
        (special_linear_group integer_ring:(int^2^2)group)
        (congruence_subgroup_0 N),V) (f:int^2^2->B)` ASSUME_TAC THENL
     [UNDISCH_TAC `(f:int^2^2->B) IN group_carrier(FST(cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (V:B
            group,e:R->B->B)))` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `M:num`; `l:num`; `lt:int`; `V:B group`;
      `f:int^2^2->B`] MCQ_AFEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `af:int^2^2->B`) THEN
    SUBGOAL_THEN
     `group_homomorphism (subgroup_generated
        (special_linear_group integer_ring:(int^2^2)group)
        (congruence_subgroup_0 N),V) (af:int^2^2->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC MCQ_AFHOM THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `l:num`; `lt:int`; `f:int^2^2->B`] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MCQ_H1POW; COHCARRIER_GAMMA_H_TOP] THEN
    SUBGOAL_THEN
     `cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) l
                (V:B group,e:R->B->B) (f:int^2^2->B) IN EXTENSIONAL
            (congruence_subgroup_0 N)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `N:num`;
        `group_carrier(unit_group(integer_mod_ring N))`; `l:num`;
        `V:B group`; `e:R->B->B`] COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `f:int^2^2->B` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `g:int^2^2` THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    TRANS_TAC EQ_TRANS `group_pow V ((af:int^2^2->B) g) (l + 1)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`N:num`; `l:num`; `V:B group`; `e:R->B->B`;
        `f:int^2^2->B`; `af:int^2^2->B`; `g:int^2^2`] HG_TSUM) THEN
      ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MCQ_AFUP THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `M:num`; `lt:int`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MCQ_PSI THEN
            MAP_EVERY EXISTS_TAC [`N:num`; `M:num`; `lt:int`] THEN
          ASM_REWRITE_TAC[]]);;

the_interface := cohcarrier_index_saved_interface;;
type_invention_error := cohcarrier_index_saved_tie;;
