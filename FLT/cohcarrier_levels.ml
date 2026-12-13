(* ========================================================================= *)
(* Hecke operators and level maps on the carriers H1 = Hom(Gamma_H(M),A):    *)
(* the identities that sum over several cosets or double cosets.             *)
(*                                                                           *)
(* The transfer from a subgroup k of finite index, restricted to a subgroup  *)
(* l', is a sum over the double cosets l' a k (Mackey's formula,             *)
(* Library/transfer.ml). Three cases occur here.                             *)
(*                                                                           *)
(* Two double cosets, l = l' k + l' w k with w^-1 l' w inside k              *)
(* (GROUP_TRANSFER_SUBGROUP_TWO_COSETS): the restriction is the transfer     *)
(* from l' INTER k times f(w^-1 g w).                                        *)
(*                                                                           *)
(*   COHCARRIER_EXISTS_HECKE_T_I_DEG_INTERCHANGE_DIAMOND_RAW: for a prime q  *)
(*   not dividing N, i_deg 1 (T_q f) = T_q (i_deg 1 f) + i_deg q (<s> f) at  *)
(*   the level N q; so COHCARRIER_HECKE_T_I_DEG_1_OF_DIAMOND_INVARIANT and   *)
(*   COHCARRIER_HECKE_T_I_DEG_INTERCHANGE.                                   *)
(*                                                                           *)
(*   T_q T_q = 1 on the classes of the level N q that both trace maps to the *)
(*   level N kill:                                                           *)
(* COHCARRIER_HECKE_T_HECKE_T_EQ_SELF_OF_J_DEG_ONE_EQ_ZERO_OF_J_DEG_EQ_ZERO. *)
(*                                                                           *)
(* A normal subgroup, whose cosets are the double cosets                     *)
(* (GROUP_TRANSFER_REPRESENTATIVES with representatives in Gamma_0(M)).      *)
(*                                                                           *)
(*   COHCARRIER_I_DEG_J_DEG_ONE_SUM_DIAMOND: i_deg 1 (j_deg 1 g) is the sum  *)
(*   of the diamond translates of g; so                                      *)
(*   COHCARRIER_I_DEG_ONE_IMAGE_PARABOLIC_HOMS, the image of the parabolic   *)
(*   classes of the full level.                                              *)
(*                                                                           *)
(* One correspondence and an index: the table between the levels N and       *)
(* N q^2, COHCARRIER_J_DEG_I_DEG_NINE_IDENTITIES_PRIME, from the indices     *)
(* COHCARRIER_INDEX_RANGE_IOTA_DEG_PRIME_SQ (the tower law                   *)
(* CARD_LEFT_COSETS_TOWER), the composition COHCARRIER_J_DEG_COMP of the     *)
(* trace maps and the corners COHCARRIER_J_DEG_I_DEG_CORNER_PRIME_SQ         *)
(* through the level N q.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 26 theorems of this file are kept.  *)

let cohcarrier_levels_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohdescent.ml";;
type_invention_error := false;;
needs "FLT/cohh1fg.ml";;
type_invention_error := false;;
needs "FLT/cohparabolic.ml";;
type_invention_error := false;;
needs "FLT/cohparaeis.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_calculus.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_matrices.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_commute.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_index.ml";;
type_invention_error := cohcarrier_levels_saved_tie;;

let cohcarrier_levels_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas on the indices of subgroups.                               *)
(* ========================================================================= *)

(* The tower law for the numbers of left cosets: [G:k] = [G:h] [h:k]. *)

let CARD_LEFT_COSETS_TOWER = prove
 (`!G h k:A->bool.
        h subgroup_of G /\ k subgroup_of G /\ k SUBSET h /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        FINITE {left_coset G x k |x| x IN h}
        ==> CARD {left_coset G x k |x| x IN group_carrier G} =
            CARD {left_coset G x h |x| x IN group_carrier G} *
            CARD {left_coset G x k |x| x IN h}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`] CARD_EQ_LEFT_RIGHT_COSETS) THEN
  MP_TAC(ISPECL [`G:A group`; `k:A->bool`] CARD_EQ_LEFT_RIGHT_COSETS) THEN
  MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`; `k:A->bool`]
    CARD_EQ_LEFT_RIGHT_COSETS) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
               GSYM group_cosets] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               LEFT_COSET_SUBGROUP_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_cosets (subgroup_generated G h) (k:A->bool)) /\
    FINITE(group_cosets G (h:A->bool))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[CARD_FINITE_CONG]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`]
    CARD_GROUP_COSETS_TOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `CARD {left_coset G x k |x| x IN group_carrier G} =
    CARD(group_cosets G (k:A->bool)) /\
    CARD {left_coset G x h |x| x IN group_carrier G} =
    CARD(group_cosets G (h:A->bool)) /\
    CARD {left_coset G x k |x| x IN h} =
    CARD(group_cosets (subgroup_generated G h) (k:A->bool))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CARD_EQ_CARD_IMP THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN MATCH_ACCEPT_TAC MULT_SYM]);;

(* So the relative index [h:k] from the two indices in G. *)

let CARD_LEFT_COSETS_REL_INDEX = prove
 (`!G h k:A->bool m n.
        h subgroup_of G /\ k subgroup_of G /\ k SUBSET h /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        FINITE {left_coset G x k |x| x IN group_carrier G} /\
        CARD {left_coset G x k |x| x IN group_carrier G} = n * m /\
        CARD {left_coset G x h |x| x IN group_carrier G} = m /\ ~(m = 0)
        ==> CARD {left_coset G x k |x| x IN h} = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`]
    CARD_LEFT_COSETS_TOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{left_coset G x (k:A->bool) |x| x IN group_carrier G}` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
      check (fun th -> concl th = `(h:A->bool) subgroup_of G`)) THEN
    SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(MESON[EQ_MULT_LCANCEL; MULT_SYM]
    `!m n c:num. ~(m = 0) ==> n * m = m * c ==> c = n`) THEN
  ASM_REWRITE_TAC[]);;

let CARD_LEFT_COSETS_REL_INDEX_GEN = prove
 (`!G h k:A->bool m n.
        h subgroup_of G /\ k subgroup_of G /\ k SUBSET h /\
        FINITE {left_coset G x k |x| x IN group_carrier G} /\
        CARD {left_coset G x k |x| x IN group_carrier G} = n * m /\
        CARD {left_coset G x h |x| x IN group_carrier G} = m /\ ~(m = 0)
        ==> CARD {left_coset G x k |x| x IN h} = n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_LEFT_COSETS_REL_INDEX THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_SUPERSET THEN
  EXISTS_TAC `k:A->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
  MP_TAC(ISPECL [`G:A group`; `k:A->bool`] CARD_EQ_LEFT_RIGHT_COSETS) THEN
  ASM_REWRITE_TAC[group_cosets] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP CARD_FINITE_CONG) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A general lemma: the transfer from k restricted to a subgroup l' of l     *)
(* when l is the union of the two double cosets l' k and l' w k and          *)
(* w^-1 l' w lies in k: the transfer from l' INTER k times f(w^-1 g w).      *)
(* The first factor belongs to the double coset of 1; the second is the      *)
(* transfer from all of l' of z |-> f(w^-1 z w), a homomorphism on l'.       *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_SUBGROUP_TWO_COSETS = prove
 (`!(G:K group) l l' k w (A:B group) f g.
        l subgroup_of G /\ l' subgroup_of G /\ l' SUBSET l /\
        k subgroup_of G /\ k SUBSET l /\
        FINITE {left_coset G x k |x| x IN l} /\ w IN l /\
        (!y. y IN l
             ==> ?x. x IN l' /\
                     (x IN left_coset G y k \/
                      group_mul G x w IN left_coset G y k)) /\
        (!x. x IN l' ==> ~(x IN left_coset G w k)) /\
        (!x. x IN l'
             ==> group_mul G (group_inv G w) (group_mul G x w) IN k) /\
        abelian_group A /\ group_homomorphism (subgroup_generated G k,A) f /\
        g IN l'
        ==> group_transfer (subgroup_generated G l) k A f g =
            group_mul A
             (group_transfer (subgroup_generated G l') (l' INTER k) A f g)
             (f(group_mul G (group_inv G w) (group_mul G g w)))`,
  INTRO_TAC "!G l l' k w A f g; lG mG ml kG kl fin wl cov nomeet whole ab \
             hom gm" THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G l) = (l:K->bool) /\
    group_carrier(subgroup_generated G l') = (l':K->bool) /\
    (!x:K. x IN l ==> x IN group_carrier G) /\
    (!x:K. x IN l' ==> x IN group_carrier G) /\
    (group_id G:K) IN l /\
    (k:K->bool) subgroup_of subgroup_generated G l /\
    subgroup_generated (subgroup_generated G l) k =
    subgroup_generated G (k:K->bool) /\
    (l' INTER k:K->bool) subgroup_of subgroup_generated G l'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_SUBGROUP_ID;
                 SUBGROUP_GENERATED_IDEMPOT; SUBGROUP_OF_INTER; INTER_SUBSET;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET)) THEN
    USE_THEN "ml" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated G l',subgroup_generated G l) (\x:K. x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
             GROUP_HOMOMORPHISM_ID] THEN
    ASM_REWRITE_TAC[IMAGE_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (l':K->bool)`; `subgroup_generated G (l:K->bool)`;
    `\x:K. x`; `k:K->bool`; `A:B group`; `f:K->B`; `group_id G:K`; `w:K`;
    `g:K`] GROUP_TRANSFER_MACKEY_2) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                  LEFT_COSET_SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      USE_THEN "cov" (MP_TAC o SPEC `y:K`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:K` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RID]];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [SUBGOAL_THEN
     `{z:K | z IN l' /\
             group_mul G (group_inv G (group_id G))
               (group_mul G z (group_id G)) IN k} = l' INTER k`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN X_GEN_TAC `z:K` THEN
      ASM_CASES_TAC `(z:K) IN l'` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC GROUP_TRANSFER_EQ THEN ASM_REWRITE_TAC[IN_INTER] THEN
    X_GEN_TAC `z:K` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z:K | z IN l' /\
           group_mul G (group_inv G w) (group_mul G z w) IN k} =
    group_carrier(subgroup_generated G l')`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:K` THEN
    ASM_CASES_TAC `(z:K) IN l'` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_TRANSFER_WHOLE o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `(\z:K. (f:K->B)(group_mul G (group_inv G w) (group_mul G z w))) =
    f o (\z. group_mul G (group_inv G w) (group_mul G z w))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `subgroup_generated G (k:K->bool)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated G (l':K->bool)`; `G:K group`; `\x:K. x`; `w:K`]
     GROUP_HOMOMORPHISM_CONJUGATE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 GROUP_HOMOMORPHISM_ID];
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]]);;

(* ========================================================================= *)
(* Two double cosets at a prime q not dividing N: Gamma_H(N) is the union of *)
(* Gamma_H'(N q) K and Gamma_H'(N q) w K, K = Gamma_H(N) INTER Gamma^0(q),   *)
(* and conj_upper q (w^-1 g w) = s (conj_lower q g) s^-1 for an s in         *)
(* Gamma_0(N) with lower right entry q. So at the level N q                  *)
(*                                                                           *)
(*   i_deg 1 (T_q f) = T_q (i_deg 1 f) + i_deg q (<s> f).                    *)
(* ========================================================================= *)

let COHCARRIER_EXISTS_HECKE_T_I_DEG_INTERCHANGE_DIAMOND_RAW = prove
 (`!r N q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B).
        prime q /\ ~(q divides N) /\
        cohcarrier_level_le N (N * q) H H' 1 /\
        cohcarrier_level_le N (N * q) H H' q /\
        H subgroup_of unit_group(integer_mod_ring N) /\
        H' subgroup_of unit_group(integer_mod_ring (N * q)) /\
        module r (V,e)
        ==> ?sm. sm IN congruence_subgroup_0 N /\ sm$2$2 = &q /\
                 !f. f IN group_carrier(FST(cohcarrier_h1 N H (V,e)))
                     ==> cohcarrier_i_deg (N * q) H' 1
                           (cohcarrier_hecke_t N H q (V,e) f) =
                         group_mul (FST(cohcarrier_h1 (N * q) H' (V,e)))
                          (cohcarrier_hecke_t (N * q) H' q (V,e)
                            (cohcarrier_i_deg (N * q) H' 1 f))
                          (cohcarrier_i_deg (N * q) H' q
                            (cohcarrier_diamond_raw N H sm f))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(&q,&N:int)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `?A B. &N * A + &q * B = &1:int` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(&q,&N:int)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(N = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [UNDISCH_TAC `prime 0` THEN REWRITE_TAC[PRIME_0];
      UNDISCH_TAC `~(q divides 0)` THEN REWRITE_TAC[DIVIDES_0]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `H:int->bool`; `A:int`; `B:int`]
    COHCARRIER_HECKE_T_I_DEG_MATRICES) THEN
  ASM_REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN
  ABBREV_TAC `w = ring_mat2 (&1) (--(&1)) (&N * A) (&q * B:int)` THEN
  ABBREV_TAC `sm = ring_mat2 B (&1) (--(&N * A)) (&q:int)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "crw") (LABEL_TAC "conj")))) THEN
  EXISTS_TAC `sm:int^2^2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "sm" THEN REWRITE_TAC[RING_MAT2_COMPONENT]; ALL_TAC] THEN
  X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h N H subgroup_of special_linear_group integer_ring /\
    cohcarrier_gamma_h (N * q) H' subgroup_of
    special_linear_group integer_ring /\
    cohcarrier_gamma_h (N * q) H' SUBSET cohcarrier_gamma_h N H`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `N * (q:num)`; `H:int->bool`; `H':int->bool`;
                   `1`; `x:int^2^2`] COHCARRIER_LEVEL_LE_CONJ_LOWER_IN) THEN
    ASM_REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h N H)) = cohcarrier_gamma_h N H /\
    group_carrier (subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h (N * q) H')) = cohcarrier_gamma_h (N * q) H'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN cohcarrier_gamma_h (N * q) H'
        ==> y IN cohcarrier_gamma_h N H /\
            y IN group_carrier(special_linear_group integer_ring) /\
            (&q:int) divides y$2$1`
  (LABEL_TAC "k") THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `(y:int^2^2) IN cohcarrier_gamma_h (N * q) H'` THEN
      REWRITE_TAC[cohcarrier_gamma_h; congruence_subgroup_0; IN_ELIM_THM] THEN
      SIMP_TAC[];
      MATCH_MP_TAC COHCARRIER_LEVEL_LE_DVD_ENTRY THEN
      MAP_EVERY EXISTS_TAC
       [`N:num`; `N * (q:num)`; `H:int->bool`; `H':int->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `q:num`]
    COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF) THEN
  MP_TAC(ISPECL [`N * (q:num)`; `H':int->bool`; `q:num`]
    COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF) THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `q:num`]
    COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE) THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `q:num`]
    COHCARRIER_CONJ_UPPER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q) subgroup_of
    special_linear_group integer_ring /\
    (w:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
      EXISTS_TAC `cohcarrier_gamma_h N (H:int->bool)` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check
       (fun th -> concl th =
          `cohcarrier_gamma_h N H subgroup_of
           special_linear_group integer_ring`)) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN cohcarrier_gamma_h (N * q) H'
        ==> ~(y IN left_coset (special_linear_group integer_ring) w
                     (cohcarrier_gamma_h N H INTER
                      cohcarrier_gamma0_upper q))`
  (LABEL_TAC "nomeet") THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "k" (MP_TAC o SPEC `y:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`;
      `cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q`;
      `w:int^2^2`; `y:int^2^2`] LEFT_COSET_OF_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "crw" (MP_TAC o SPEC `y:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "conj" (MP_TAC o SPEC `y:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q),V)
     ((f:int^2^2->B) o cohcarrier_conj_upper q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h N (H:int->bool))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COHCARRIER_HECKE_T_CORES] THEN
  ASM_SIMP_TAC[COHCARRIER_CORES_TRANSFER_PULLBACK; FST] THEN
  REWRITE_TAC[group_transfer_pullback; cohcarrier_i_deg;
              COHCARRIER_H1_OPS] THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION; COHCARRIER_CONJ_LOWER_1; I_O_ID] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "k" (MP_TAC o SPEC `g:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `cohcarrier_conj_lower q g IN cohcarrier_gamma_h N H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
    MAP_EVERY EXISTS_TAC [`N * (q:num)`; `H':int->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM; cohcarrier_diamond_raw] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `cohcarrier_gamma_h N H`; `cohcarrier_gamma_h (N * q) H'`;
    `cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q`;
    `w:int^2^2`; `V:B group`; `(f:int^2^2->B) o cohcarrier_conj_upper q`;
    `g:int^2^2`] GROUP_TRANSFER_SUBGROUP_TWO_COSETS) THEN
  ASM_REWRITE_TAC[INTER_SUBSET; o_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
      USE_THEN "crw" (MP_TAC o SPEC `y:int^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `(&q:int) divides (y:int^2^2)$2$2` THEN
      ASM_REWRITE_TAC[] THENL
       [DISCH_THEN SUBST1_TAC THEN
        EXISTS_TAC `group_id (special_linear_group integer_ring):int^2^2` THEN
        ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID; IN_LEFT_COSET_SELF];
        DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST1_TAC o CONJUNCT2) THEN
        EXISTS_TAC `ring_mat2 (&1) (j:int) (&0) (&1)` THEN
        SUBGOAL_THEN
         `ring_mat2 (&1) (j:int) (&0) (&1) IN
          group_carrier(special_linear_group integer_ring)`
        ASSUME_TAC THENL
         [REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
          INT_ARITH_TAC;
          ALL_TAC] THEN
        ASM_SIMP_TAC[IN_LEFT_COSET_SELF] THEN
        MP_TAC(SPECL [`N * (q:num)`; `H':int->bool`]
          COHCARRIER_GAMMA_H_ONE_REM_IN) THEN
        ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2; INT_DIVIDES_0] THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      USE_THEN "k" (MP_TAC o SPEC `x:int^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "conj" (MP_TAC o SPEC `x:int^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_SIMP_TAC[IN_INTER; IN_SUBGROUP_MUL; IN_SUBGROUP_INV]];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [SUBGOAL_THEN
     `cohcarrier_gamma_h (N * q) H' INTER
      (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q) =
      cohcarrier_gamma_h (N * q) H' INTER cohcarrier_gamma0_upper q`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `cohcarrier_gamma_h (N * q) H' SUBSET cohcarrier_gamma_h N H` THEN
      SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC GROUP_TRANSFER_EQ THEN ASM_REWRITE_TAC[IN_INTER] THEN
    X_GEN_TAC `z:int^2^2` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[o_THM; RESTRICTION; COHCARRIER_CONJ_UPPER_IN_GAMMA_H];
    USE_THEN "conj" (MP_TAC o SPEC `g:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* On diamond-invariant classes i_deg 1 (T_q f) = T_q (i_deg 1 f) + i_deg q  *)
(* f,                                                                        *)
(* and at the full level T_q (i_deg 1 f) = i_deg 1 (T_q f) - i_deg q f.      *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_I_DEG_1_OF_DIAMOND_INVARIANT = prove
 (`!r N q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) f.
        prime q /\ ~(q divides N) /\
        cohcarrier_level_le N (N * q) H H' 1 /\
        cohcarrier_level_le N (N * q) H H' q /\
        H subgroup_of unit_group(integer_mod_ring N) /\
        H' subgroup_of unit_group(integer_mod_ring (N * q)) /\
        module r (V,e) /\ f IN group_carrier(FST(cohcarrier_h1 N H (V,e))) /\
        (!s. s IN congruence_subgroup_0 N
             ==> cohcarrier_diamond_raw N H s f = f)
        ==> cohcarrier_i_deg (N * q) H' 1
              (cohcarrier_hecke_t N H q (V,e) f) =
            group_mul (FST(cohcarrier_h1 (N * q) H' (V,e)))
             (cohcarrier_hecke_t (N * q) H' q (V,e)
               (cohcarrier_i_deg (N * q) H' 1 f))
             (cohcarrier_i_deg (N * q) H' q f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:R ring`; `N:num`; `q:num`; `H:int->bool`;
                `H':int->bool`; `V:B group`; `e:R->B->B`]
    COHCARRIER_EXISTS_HECKE_T_I_DEG_INTERCHANGE_DIAMOND_RAW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sm:int^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:int^2^2->B` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `cohcarrier_i_deg (N * (q:num)) (H':int->bool) q:
                           (int^2^2->B)->(int^2^2->B)`))
      (concl th))) THEN
  ASM_SIMP_TAC[]);;

let COHCARRIER_HECKE_T_I_DEG_INTERCHANGE = prove
 (`!(r:R ring) (N:num) (q:num) (V:B group) (e:R->B->B) (f:int^2^2->B).
        ~(N = 0) /\ prime q /\ ~(q divides N) /\
        cohcarrier_level_le N (N * q)
          (group_carrier(unit_group(integer_mod_ring N)))
          (group_carrier(unit_group(integer_mod_ring (N * q)))) 1 /\
        cohcarrier_level_le N (N * q)
          (group_carrier(unit_group(integer_mod_ring N)))
          (group_carrier(unit_group(integer_mod_ring (N * q)))) q /\
        module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
        ==> cohcarrier_hecke_t (N * q)
              (group_carrier(unit_group(integer_mod_ring (N * q)))) q (V,e)
              (cohcarrier_i_deg (N * q)
                (group_carrier(unit_group(integer_mod_ring (N * q)))) 1 f) =
            group_div (FST(cohcarrier_h1 (N * q)
                (group_carrier(unit_group(integer_mod_ring (N * q)))) (V,e)))
             (cohcarrier_i_deg (N * q)
               (group_carrier(unit_group(integer_mod_ring (N * q)))) 1
               (cohcarrier_hecke_t N
                 (group_carrier(unit_group(integer_mod_ring N))) q (V,e) f))
             (cohcarrier_i_deg (N * q)
               (group_carrier(unit_group(integer_mod_ring (N * q)))) q f)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `H = group_carrier(unit_group(integer_mod_ring (N:num)))` THEN
  ABBREV_TAC
   `H' = group_carrier(unit_group(integer_mod_ring ((N:num) * (q:num))))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(H:int->bool) subgroup_of unit_group(integer_mod_ring (N:num)) /\
    (H':int->bool) subgroup_of
      unit_group(integer_mod_ring ((N:num) * (q:num))) /\
    cohcarrier_gamma_h (N:num) (H:int->bool) = congruence_subgroup_0 N`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["H"; "H'"] THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((q:num) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:R ring`; `N:num`; `q:num`; `H:int->bool`; `H':int->bool`;
                `V:B group`; `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_HECKE_T_I_DEG_1_OF_DIAMOND_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`r:R ring`; `N:num`; `H:int->bool`; `V:B group`;
                  `e:R->B->B`; `s:int^2^2`; `f:int^2^2->B`]
      COHCARRIER_DIAMOND_RAW_TRIVIAL) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!d:num. ~(d = 0) /\ cohcarrier_level_le N (N * q) H H' d
            ==> cohcarrier_i_deg ((N:num) * (q:num)) (H':int->bool) d f IN
                group_carrier(FST(cohcarrier_h1 (N * q) H'
                                    (V:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`r:R ring`; `N:num`; `(N:num) * (q:num)`; `H:int->bool`;
                  `H':int->bool`; `d:num`; `V:B group`; `e:R->B->B`]
      COHCARRIER_I_DEG_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t ((N:num) * (q:num)) (H':int->bool) q
      (V:B group,e:R->B->B) (cohcarrier_i_deg (N * q) H' 1 f) IN
    group_carrier(FST(cohcarrier_h1 (N * q) H' (V,e))) /\
    cohcarrier_i_deg ((N:num) * (q:num)) (H':int->bool) q f IN
    group_carrier(FST(cohcarrier_h1 (N * q) H' (V:B group,e:R->B->B)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN EXISTS_TAC `r:R ring` THEN
      ASM_SIMP_TAC[ARITH_EQ];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_div] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
               GROUP_MUL_RID]);;

(* ========================================================================= *)
(* The trace from Gamma_H(M) to a larger Gamma_H'(M) followed by the         *)
(* restriction. Gamma_H(M) is normal in Gamma_0(M), and matrices of          *)
(* Gamma_0(M) whose lower right entries run through H' modulo H represent    *)
(* its cosets in Gamma_H'(M): i_deg 1 (j_deg 1 g) is the sum over H' / H of  *)
(* the diamond translates of g.                                              *)
(* ========================================================================= *)

let COHCARRIER_I_DEG_J_DEG_ONE_SUM_DIAMOND = prove
 (`!(r:R ring) M (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B)
    (g:int^2^2->B).
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     H' subgroup_of unit_group(integer_mod_ring M) /\
     cohcarrier_level_le M M H' H 1 /\ module r (V,e) /\
     g IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
     ==> cohcarrier_i_deg M H 1 (cohcarrier_j_deg M H' M H 1 (V,e) g) =
         group_sum (FST(cohcarrier_h1 M H (V,e)))
          {left_coset (unit_group(integer_mod_ring M)) u H |u| u IN H'}
          (\X. cohcarrier_diamond M H (@u. u IN X) g)`,
  let inst lab tm =
    USE_THEN lab (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME tm)))
  and y0 =
   `left_coset (unit_group(integer_mod_ring M))
      (group_inv (unit_group(integer_mod_ring M))
         (ring_of_int (integer_mod_ring M) ((x:int^2^2)$2$2)))
      (H:int->bool)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `H':int->bool`]
    COHCARRIER_LEVEL_LE_SELF_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `g:int^2^2->B`]
    COHCARRIER_H1_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h M H subgroup_of special_linear_group integer_ring /\
    cohcarrier_gamma_h M H' subgroup_of special_linear_group integer_ring /\
    cohcarrier_gamma_h M H SUBSET cohcarrier_gamma_h M H' /\
    cohcarrier_gamma_h M H' SUBSET congruence_subgroup_0 M /\
    congruence_subgroup_0 M subgroup_of special_linear_group integer_ring`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBSET_GAMMA0; CONGRUENCE_SUBGROUP_0] THEN
    REWRITE_TAC[cohcarrier_gamma_h] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN cohcarrier_gamma_h M H'
         ==> x IN group_carrier(special_linear_group integer_ring) /\
             x IN congruence_subgroup_0 M /\
             group_inv (special_linear_group integer_ring) x IN
             cohcarrier_gamma_h M H') /\
    (!x. x IN congruence_subgroup_0 M
         ==> x IN group_carrier(special_linear_group integer_ring))`
  (CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "g0")) THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M H')) = cohcarrier_gamma_h M H' /\
    subgroup_generated
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H')) (cohcarrier_gamma_h M H) =
    subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M H) /\
    cohcarrier_gamma_h M H subgroup_of
    subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M H')`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_GENERATED_IDEMPOT;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = {left_coset (unit_group(integer_mod_ring M)) u H |u| u IN H'}` THEN
  SUBGOAL_THEN `FINITE(t:(int->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(integer_mod_ring M)` THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
      concl th = `H' subgroup_of unit_group(integer_mod_ring M)`)) THEN
    REWRITE_TAC[UNIT_GROUP; ring_unit] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y. Y IN t
        ==> (@u:int. u IN Y) IN H' /\
            (@u:int. u IN Y) IN
            group_carrier(unit_group(integer_mod_ring M)) /\
            left_coset (unit_group(integer_mod_ring M)) (@u. u IN Y) H = Y`
  (LABEL_TAC "rep") THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:int) IN group_carrier(unit_group(integer_mod_ring M))`
    ASSUME_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(integer_mod_ring M)`; `H:int->bool`; `u:int`]
      LEFT_COSET_REPRESENTATIVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(@y. y IN left_coset (unit_group(integer_mod_ring M)) u H) IN
      left_coset (unit_group(integer_mod_ring M)) u H` THEN
    SPEC_TAC(`@y. y IN left_coset (unit_group(integer_mod_ring M)) u H`,
             `y:int`) THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `h:int` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?sel. !Y. Y IN t
              ==> sel Y IN congruence_subgroup_0 M /\
                  ring_of_int (integer_mod_ring M) ((sel Y:int^2^2)$2$2) =
                  (@u:int. u IN Y) /\
                  cohcarrier_diamond M H (@u. u IN Y) (g:int^2^2->B) =
                  cohcarrier_diamond_raw M H (sel Y) g`
  (X_CHOOSE_THEN `sel:(int->bool)->int^2^2` (LABEL_TAC "sel")) THENL
   [EXISTS_TAC
     `\Y:int->bool. @s. s IN congruence_subgroup_0 M /\
                        ring_of_int (integer_mod_ring M) (s$2$2) =
                        (@u:int. u IN Y)` THEN
    X_GEN_TAC `Y:int->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[cohcarrier_diamond] THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC COHCARRIER_GAMMA0_UNITS_SURJECTIVE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y. Y IN t
        ==> sel Y IN group_carrier(special_linear_group integer_ring) /\
            group_inv (special_linear_group integer_ring) (sel Y) IN
            group_carrier(special_linear_group integer_ring) /\
            group_inv (special_linear_group integer_ring) (sel Y) IN
            congruence_subgroup_0 M /\
            group_inv (special_linear_group integer_ring) (sel Y) IN
            cohcarrier_gamma_h M H' /\
            group_inv (special_linear_group integer_ring)
              (group_inv (special_linear_group integer_ring) (sel Y)) =
            sel Y /\
            ring_of_int (integer_mod_ring M)
              ((group_inv (special_linear_group integer_ring)
                  (sel Y:int^2^2))$2$2) =
            group_inv (unit_group(integer_mod_ring M)) (@u:int. u IN Y)`
  (LABEL_TAC "mat") THENL
   [X_GEN_TAC `Y:int->bool` THEN DISCH_TAC THEN
    inst "sel" `(Y:int->bool) IN t` THEN inst "rep" `(Y:int->bool) IN t` THEN
    SUBGOAL_THEN `(sel:(int->bool)->int^2^2) Y IN cohcarrier_gamma_h M H'`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM]; ALL_TAC] THEN
    inst "sub" `(sel:(int->bool)->int^2^2) Y IN cohcarrier_gamma_h M H'` THEN
    inst "sub"
     `group_inv (special_linear_group integer_ring)
        ((sel:(int->bool)->int^2^2) Y) IN cohcarrier_gamma_h M H'` THEN
    MP_TAC(SPECL [`M:num`; `(sel:(int->bool)->int^2^2) Y`;
                  `(sel:(int->bool)->int^2^2) Y`]
      CONGRUENCE_SUBGROUP_0_LOWER_RIGHT_HOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y x. Y IN t /\ x IN congruence_subgroup_0 M
          ==> (group_mul (special_linear_group integer_ring)
                 (group_inv (special_linear_group integer_ring)
                    (group_inv (special_linear_group integer_ring)
                       ((sel:(int->bool)->int^2^2) Y))) x IN
               cohcarrier_gamma_h M H <=>
               Y = left_coset (unit_group(integer_mod_ring M))
                     (group_inv (unit_group(integer_mod_ring M))
                        (ring_of_int (integer_mod_ring M) (x$2$2))) H)`
  (LABEL_TAC "key") THENL
   [MAP_EVERY X_GEN_TAC [`Y:int->bool`; `x:int^2^2`] THEN STRIP_TAC THEN
    inst "sel" `(Y:int->bool) IN t` THEN inst "rep" `(Y:int->bool) IN t` THEN
    inst "mat" `(Y:int->bool) IN t` THEN
    inst "g0" `(x:int^2^2) IN congruence_subgroup_0 M` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`;
      `cohcarrier_gamma_h M H`;
      `group_inv (special_linear_group integer_ring)
         ((sel:(int->bool)->int^2^2) Y)`; `x:int^2^2`] LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`M:num`; `H:int->bool`;
      `group_inv (special_linear_group integer_ring)
         ((sel:(int->bool)->int^2^2) Y)`; `x:int^2^2`]
      COHCARRIER_GAMMA_H_LEFT_COSET_EQ_UNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN t
        ==> cohcarrier_diamond M H (@u. u IN X) (g:int^2^2->B) IN
            group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `Y:int->bool` THEN DISCH_TAC THEN
    inst "rep" `(Y:int->bool) IN t` THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`; `@u:int. u IN Y`] COHCARRIER_DIAMOND_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_i_deg; COHCARRIER_CONJ_LOWER_1; I_O_ID] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `z:int^2^2` THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`FST(cohcarrier_h1 M H (V:B group,e:R->B->B))`;
      `t:(int->bool)->bool`;
      `\X. cohcarrier_diamond M H (@u. u IN X) (g:int^2^2->B)`] GROUP_SUM) THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `(V:B group,e:R->B->B)`]
      CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IN_ELIM_THM; EXTENSIONAL] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(z:int^2^2) IN cohcarrier_gamma_h M H'` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:int^2^2) IN cohcarrier_gamma_h M H` THEN
    UNDISCH_TAC
     `cohcarrier_gamma_h M H SUBSET cohcarrier_gamma_h M H'` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_j_deg M H' M H 1 (V:B group,e:R->B->B) g z =
    group_transfer
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H'))
     (cohcarrier_gamma_h M H) V g z`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[cohcarrier_j_deg; RESTRICTION; group_transfer; FST;
                    COHCARRIER_CONJ_LOWER_1; IMAGE_I;
                    COHCARRIER_CONJ_UPPER_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(FST(cohcarrier_h1 M H (V:B group,e:R->B->B))) /\
    group_homomorphism (FST(cohcarrier_h1 M H (V:B group,e:R->B->B)),V)
      (\f:int^2^2->B. f z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`;
        `FST(cohcarrier_h1 M H (V:B group,e:R->B->B))`;
        `SND(cohcarrier_h1 M H (V:B group,e:R->B->B))`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
        `e:R->B->B`; `z:int^2^2`] COHCARRIER_H1_EVALUATION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(cohcarrier_h1 M H (V:B group,e:R->B->B))`; `V:B group`;
    `\f:int^2^2->B. f z`; `t:(int->bool)->bool`;
    `\X. cohcarrier_diamond M H (@u. u IN X) (g:int^2^2->B)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FINITE_RESTRICT];
    DISCH_THEN(SUBST1_TAC o BETA_RULE o REWRITE_RULE[o_DEF])] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M H')`;
    `cohcarrier_gamma_h M H`; `V:B group`; `g:int^2^2->B`; `z:int^2^2`;
    `t:(int->bool)->bool`;
    `\Y:int->bool. group_inv (special_linear_group integer_ring)
                     (sel Y:int^2^2)`;
    `\Y:int->bool. Y`] GROUP_TRANSFER_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `Y:int->bool` THEN DISCH_TAC THEN
      inst "sel" `(Y:int->bool) IN t` THEN
      inst "mat" `(Y:int->bool) IN t` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_GAMMA_H_NORMAL THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`Y:int->bool`; `Y':int->bool`] THEN STRIP_TAC THEN
      inst "rep" `(Y':int->bool) IN t` THEN
      inst "mat" `(Y':int->bool) IN t` THEN
      USE_THEN "key" (MP_TAC o SPECL
       [`Y:int->bool`;
        `group_inv (special_linear_group integer_ring)
           ((sel:(int->bool)->int^2^2) Y')`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV_INV];
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      inst "sub" `(x:int^2^2) IN cohcarrier_gamma_h M H'` THEN
      EXISTS_TAC y0 THEN
      SUBGOAL_THEN
       `left_coset (unit_group(integer_mod_ring M))
          (group_inv (unit_group(integer_mod_ring M))
             (ring_of_int (integer_mod_ring M) ((x:int^2^2)$2$2)))
          (H:int->bool) IN t`
      ASSUME_TAC THENL
       [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC
         `group_inv (unit_group(integer_mod_ring M))
            (ring_of_int (integer_mod_ring M) ((x:int^2^2)$2$2))` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(x:int^2^2) IN cohcarrier_gamma_h M H'` THEN
        REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "key" (MP_TAC o SPECL [y0; `x:int^2^2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `Y:int->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  inst "sel" `(Y:int->bool) IN t` THEN inst "mat" `(Y:int->bool) IN t` THEN
  ASM_REWRITE_TAC[cohcarrier_diamond_raw; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* When the index of H in the units mod M is a unit of r, f in H1 at level   *)
(* H is in the image under i_deg of the parabolic homomorphisms at H = all   *)
(* units iff f is parabolic and invariant under every diamond_raw s with s   *)
(* in Gamma_0(M) (the converse by COHCARRIER_I_DEG_J_DEG_ONE_SUM_DIAMOND).   *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_I_DEG_ONE_IMAGE_PARABOLIC_HOMS =
  let mc_mhom_smul = prove
 (`!(r:R ring) (A:B group#(R->B->B)) (A':C group#(R->C->C)) f a x.
     module_homomorphism r (A,A') f /\ a IN ring_carrier r /\
     x IN group_carrier(FST A)
     ==> f(SND A a x) = SND A' a (f x)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism] THEN MESON_TAC[]) in
  let mc_ideg_parab = prove
 (`!(r:R ring) M (H:int->bool) (V:B group) (e:R->B->B) (p:int^2^2->B).
     H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
     cohcarrier_level_le M M (group_carrier(unit_group(integer_mod_ring M)))
      H 1 /\
     p IN period_parabolic_homs
      (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))))
      (V,e)
     ==> cohcarrier_i_deg M H 1 p IN
         period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_carrier(unit_group(integer_mod_ring M)) subgroup_of
                unit_group(integer_mod_ring M)` ASSUME_TAC THENL
   [REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`;
    `group_carrier(unit_group(integer_mod_ring M))`;
    `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
    `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `M:num`;
    `group_carrier(unit_group(integer_mod_ring M))`; `H:int->bool`; `1`;
    `V:B group`; `e:R->B->B`] COHCARRIER_I_DEG_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `p:int^2^2->B` o CONJUNCT1) THEN
  UNDISCH_TAC `(p:int^2^2->B) IN period_parabolic_homs
      (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))))
      (V:B group,e:R->B->B)` THEN
  ASM_REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; FST] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[period_parabolic_hom; cohcarrier_i_deg; COHCARRIER_CONJ_LOWER_1;
    I_O_ID; RESTRICTION] THEN
  X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `period_parabolic_hom
    (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))))
    (V:B group) (p:int^2^2->B)` THEN
  REWRITE_TAC[period_parabolic_hom] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H` THEN
  REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
      concl th = `H subgroup_of unit_group(integer_mod_ring M)`)) THEN
  SET_TAC[]) in
  let mc_ideg_inv = prove
 (`!(r:R ring) M (H:int->bool) (V:B group) (e:R->B->B) (p:int^2^2->B) s.
     module r (V,e) /\
     cohcarrier_level_le M M (group_carrier(unit_group(integer_mod_ring M)))
      H 1 /\
     p IN group_carrier(FST(cohcarrier_h1 M
      (group_carrier(unit_group(integer_mod_ring M))) (V,e))) /\
     s IN congruence_subgroup_0 M
     ==> cohcarrier_diamond_raw M H s (cohcarrier_i_deg M H 1 p) =
         cohcarrier_i_deg M H 1 p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `M:num`;
    `group_carrier(unit_group(integer_mod_ring M))`; `H:int->bool`; `1`;
    `s:int^2^2`; `s:int^2^2`; `p:int^2^2->B`]
    COHCARRIER_I_DEG_DIAMOND_RAW_COMM) THEN
  ASM_REWRITE_TAC[ARITH_EQ; INT_DIVIDES_1; COHCARRIER_CONJ_LOWER_1; I_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`;
    `group_carrier(unit_group(integer_mod_ring M))`; `V:B group`;
    `e:R->B->B`; `s:int^2^2`; `p:int^2^2->B`]
    COHCARRIER_DIAMOND_RAW_TRIVIAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; cohcarrier_gamma_h; IN_ELIM_THM] THEN
  MP_TAC(SPEC `M:num` COHCARRIER_GAMMA0_UNITS) THEN
  SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
           CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
           CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[]) in
  let mc_ideg_jdeg_index = prove
 (`!(r:R ring) M (H:int->bool) (V:B group) (e:R->B->B) (f:int^2^2->B).
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     cohcarrier_level_le M M (group_carrier(unit_group(integer_mod_ring M)))
      H 1 /\
     module r (V,e) /\ f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
     (!s. s IN congruence_subgroup_0 M
          ==> cohcarrier_diamond_raw M H s f = f)
     ==> cohcarrier_i_deg M H 1
          (cohcarrier_j_deg M (group_carrier(unit_group(integer_mod_ring M)))
            M H 1 (V,e) f) =
         SND(cohcarrier_h1 M H (V,e))
          (ring_of_num r
            (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV CARD H))
          f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
    `group_carrier(unit_group(integer_mod_ring M))`; `V:B group`;
    `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_I_DEG_J_DEG_ONE_SUM_DIAMOND) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(unit_group(integer_mod_ring M)))`
   ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(integer_mod_ring M)` THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN
    REWRITE_TAC[UNIT_GROUP; ring_unit] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))
     {left_coset (unit_group(integer_mod_ring M)) u H |u|
      u IN group_carrier(unit_group(integer_mod_ring M))}
     (\X. cohcarrier_diamond M H (@u. u IN X) (f:int^2^2->B)) =
    group_sum (FST(cohcarrier_h1 M H (V,e)))
     {left_coset (unit_group(integer_mod_ring M)) u H |u|
      u IN group_carrier(unit_group(integer_mod_ring M))}
     (\X. f)` SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `u:int` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN
     `(@v. v IN left_coset (unit_group(integer_mod_ring M)) u H) IN
      left_coset (unit_group(integer_mod_ring M)) u H` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `u:int` THEN
      ASM_SIMP_TAC[IN_LEFT_COSET_SELF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(@v. v IN left_coset (unit_group(integer_mod_ring M)) u H) IN
      group_carrier(unit_group(integer_mod_ring M))` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(@v. v IN left_coset (unit_group(integer_mod_ring M)) u H) IN
        left_coset (unit_group(integer_mod_ring M)) u H` THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`;
      `@v. v IN left_coset (unit_group(integer_mod_ring M)) u H`]
      COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`;
      `@v. v IN left_coset (unit_group(integer_mod_ring M)) u H`;
      `s:int^2^2`; `f:int^2^2->B`] COHCARRIER_DIAMOND_EQ_RAW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(cohcarrier_h1 M H (V:B group,e:R->B->B))`;
    `{left_coset (unit_group(integer_mod_ring M)) u H |u|
      u IN group_carrier(unit_group(integer_mod_ring M))}`;
    `f:int^2^2->B`] GROUP_SUM_CONST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`;
        `FST(cohcarrier_h1 M H (V:B group,e:R->B->B))`;
        `SND(cohcarrier_h1 M H (V:B group,e:R->B->B))`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`unit_group(integer_mod_ring M)`; `H:int->bool`]
    LAGRANGE_THEOREM_LEFT_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(cohcarrier_h1 M H (V:B group,e:R->B->B))`;
    `SND(cohcarrier_h1 M H (V:B group,e:R->B->B))`] MODULE_OF_NUM_SMUL) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th])) in
prove
 (`!(r:R ring) M (H:int->bool) (V:B group) (e:R->B->B) (f:int^2^2->B).
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     cohcarrier_level_le M M (group_carrier(unit_group(integer_mod_ring M)))
      H 1 /\
     ring_unit r (ring_of_num r
      (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV CARD H)) /\
     module r (V,e) /\ f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
     ==> (f IN IMAGE (cohcarrier_i_deg M H 1)
               (period_parabolic_homs
                 (cohcarrier_gamma_h M
                   (group_carrier(unit_group(integer_mod_ring M))))
                 (V,e)) <=>
          f IN period_parabolic_homs (cohcarrier_gamma_h M H) (V,e) /\
          !s. s IN congruence_subgroup_0 M
              ==> cohcarrier_diamond_raw M H s f = f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_carrier(unit_group(integer_mod_ring M)) subgroup_of
                unit_group(integer_mod_ring M)` ASSUME_TAC THENL
   [REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!K q. K subgroup_of unit_group(integer_mod_ring M) /\
          (q:int^2^2->B) IN
          period_parabolic_homs (cohcarrier_gamma_h M K) (V:B group,e:R->B->B)
          ==> q IN group_carrier(FST(cohcarrier_h1 M K (V,e)))`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `K:int->bool`;
      `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `(q:int^2^2->B) IN
      period_parabolic_homs (cohcarrier_gamma_h M K) (V:B
        group,e:R->B->B)` THEN
    REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; FST] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->B` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC mc_ideg_parab THEN EXISTS_TAC `r:R ring` THEN
       ASM_REWRITE_TAC[];
      X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
        `e:R->B->B`; `p:int^2^2->B`; `s:int^2^2`] mc_ideg_inv) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
         (V:B group,e:R->B->B))
     (ring_inv r (ring_of_num r
       (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV CARD H)))
     (cohcarrier_j_deg M (group_carrier(unit_group(integer_mod_ring M)))
       M H 1 (V,e) (f:int^2^2->B))` THEN
  SUBGOAL_THEN
   `cohcarrier_j_deg M (group_carrier(unit_group(integer_mod_ring M)))
     M H 1 (V:B group,e:R->B->B) (f:int^2^2->B) IN
    period_parabolic_homs
     (cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))))
     (V,e)` ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_J_DEG_MEM_PARABOLIC_HOMS THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv r (ring_of_num r
     (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV
      CARD(H:int->bool))) IN ring_carrier (r:R ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`;
      `cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
        (V:B group,e:R->B->B)`;
      `cohcarrier_h1 M H (V:B group,e:R->B->B)`;
      `cohcarrier_i_deg M H 1:(int^2^2->B)->(int^2^2->B)`;
      `ring_inv (r:R ring) (ring_of_num r
        (CARD(group_carrier(unit_group(integer_mod_ring M))) DIV
         CARD(H:int->bool)))`;
      `cohcarrier_j_deg M (group_carrier(unit_group(integer_mod_ring M)))
        M H 1 (V:B group,e:R->B->B) (f:int^2^2->B)`] mc_mhom_smul) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC COHCARRIER_I_DEG_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`; `f:int^2^2->B`] mc_ideg_jdeg_index) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `module (r:R ring) (cohcarrier_h1 M H (V:B group,e:R->B->B))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL_GEN th);
      MATCH_MP MODULE_1_SMUL_GEN th; RING_OF_NUM; RING_INV; RING_MUL_LINV]) o
      check (fun th -> concl th = `module (r:R ring)
        (cohcarrier_h1 M H (V:B group,e:R->B->B))`));
    MP_TAC(ISPECL [`r:R ring`; `M:num`;
      `group_carrier(unit_group(integer_mod_ring M))`; `V:B group`;
      `e:R->B->B`] SUBMODULE_PERIOD_PARABOLIC_HOMS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_SMUL_GEN)
      THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The indices at the level N q^2. Gamma_0(l) has finite index in SL2(Z);    *)
(* for q dividing M the group Gamma_H(M) INTER Gamma_0(q M) has index q in   *)
(* Gamma_H(M), and Gamma_H(N) INTER Gamma^0(q^2) has index q in              *)
(* Gamma_H(N) INTER Gamma^0(q).                                              *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_GAMMA0_LOWER_FINITE_INDEX = prove
 (`!l. ~(l = 0)
       ==> FINITE {left_coset (special_linear_group integer_ring) x
                     (congruence_subgroup_0 l) |x|
                   x IN group_carrier(special_linear_group integer_ring)}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_SUPERSET THEN
  EXISTS_TAC `principal_congruence_subgroup l` THEN
  ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0; PRINCIPAL_CONGRUENCE_SUBGROUP;
               NORMAL_SUBGROUP_IMP_SUBGROUP; SUBSET_REFL;
               INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT] THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  SIMP_TAC[]);;

let COHCARRIER_INDEX_GAMMA_H_LOWER_DVD = prove
 (`!M (H:int->bool) q.
        ~(M = 0) /\ ~(q = 0) /\ q divides M /\
        H subgroup_of unit_group(integer_mod_ring M)
        ==> CARD {left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h M H)) x
                    (cohcarrier_gamma_h M H INTER
                     congruence_subgroup_0 (q * M)) |x|
                  x IN cohcarrier_gamma_h M H} = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_ONE_REM_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&q:int) divides &M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_divides]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d a' b' c' d'.
      ring_mat2 a b c d IN cohcarrier_gamma_h M H /\
      ring_mat2 a' b' c' d' IN cohcarrier_gamma_h M H
      ==> (left_coset (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h M H)) (ring_mat2 a b c d)
            (cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M)) =
           left_coset (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h M H)) (ring_mat2 a' b' c' d')
            (cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M)) <=>
           (&(q * M):int) divides (--c * a' + a * c'))`
  (LABEL_TAC "crit") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) COHCARRIER_GAMMA_H_LEFT_COSET_EQ o
      lhand o snd) THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_INTER] THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) (ring_mat2 a b c d))
       (ring_mat2 a' b' c' d') IN cohcarrier_gamma_h M (H:int->bool)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
      ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) (ring_mat2 a b c d))
       (ring_mat2 a' b' c' d') IN cohcarrier_gamma_h M (H:int->bool)` THEN
    UNDISCH_TAC `ring_mat2 a b c d IN cohcarrier_gamma_h M (H:int->bool)` THEN
    REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COHCARRIER_INV_MUL_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
                 IN_CONGRUENCE_SUBGROUP_0_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. ring_mat2 (&1) (&0) (&M * t) (&1) IN cohcarrier_gamma_h M
     (H:int->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN
    GEN_TAC THEN CONJ_TAC THENL [INT_ARITH_TAC; CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (special_linear_group integer_ring)
                     (cohcarrier_gamma_h M H)) =
    cohcarrier_gamma_h M (H:int->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `~(q = 0) /\ c = (q - 1) + 1 ==> c = q`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `cohcarrier_gamma_h M (H:int->bool) INTER congruence_subgroup_0 (q * M)`;
    `\j. ring_mat2 (&1) (&0) (&M * &j) (&1:int)`;
    `q - 1`] CARD_LEFT_COSETS_OF_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF];
    MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `j < q /\ k < (q:num)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `left_coset:(int^2^2)group->int^2^2->
            (int^2^2->bool)->int^2^2->bool`)) (concl th))) THEN
    USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&k:int == &j) (mod &q)` MP_TAC THENL
     [SUBGOAL_THEN `(&q:int) divides &k - &j` MP_TAC THENL
       [MP_TAC(ISPECL [`&q:int`; `&k - &j:int`; `&M:int`]
          INT_DIVIDES_LMUL2_EQ) THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
        CONV_TAC INTEGER_RULE;
        CONV_TAC INTEGER_RULE];
      DISCH_TAC] THEN
    SUBGOAL_THEN `&k:int = &j` MP_TAC THENL
     [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&q:int` THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`j < q:num`; `k < q:num`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC;
      REWRITE_TAC[INT_OF_NUM_EQ] THEN ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN DISCH_TAC THEN
  UNDISCH_TAC `ring_mat2 a b c d IN cohcarrier_gamma_h M (H:int->bool)` THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c0:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&M:int) divides c`)) THEN
  SUBGOAL_THEN `coprime(&q:int,a)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a:int) * d - b * (&M * c0) = &1`; `(&q:int) divides &M`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?j0. (&q:int) divides a * j0 + --c0` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(&q:int,a)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `num_of_int(j0 rem &q)` THEN
  SUBGOAL_THEN `&(num_of_int(j0 rem &q)) = j0 rem &q` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_SIMP_TAC[INT_REM_POS; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `num_of_int(j0 rem &q) < q` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`j0:int`; `&q:int`] INT_LT_REM) THEN
    ASM_SIMP_TAC[INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mat2 a b (&M * c0) d IN cohcarrier_gamma_h M
    (H:int->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_REWRITE_TAC[INT_REM_DIV; GSYM INT_OF_NUM_MUL] THEN
  UNDISCH_TAC `(&q:int) divides a * j0 + --c0` THEN
  CONV_TAC INTEGER_RULE);;

let COHCARRIER_INDEX_GAMMA_H_UPPER_SQ = prove
 (`!N (H:int->bool) q.
        ~(q = 0) /\ H subgroup_of unit_group(integer_mod_ring N)
        ==> CARD {left_coset (special_linear_group integer_ring) x
                    (cohcarrier_gamma_h N H INTER
                     cohcarrier_gamma0_upper (q EXP 2)) |x|
                  x IN cohcarrier_gamma_h N H INTER
                       cohcarrier_gamma0_upper q} = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `H:int->bool`] COHCARRIER_GAMMA_H_ONE_REM_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. ring_mat2 (&1) t (&0) (&1) IN cohcarrier_gamma_h N (H:int->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2; INT_DIVIDES_0] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_gamma0_upper (q EXP 2) SUBSET cohcarrier_gamma0_upper q`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2]
     THEN
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> a /\ b ==> a /\ c`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d a' b' c' d'.
      ring_mat2 a b c d IN cohcarrier_gamma_h N H /\
      ring_mat2 a' b' c' d' IN cohcarrier_gamma_h N H
      ==> (left_coset (special_linear_group integer_ring) (ring_mat2 a b c d)
            (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper (q EXP 2)) =
           left_coset (special_linear_group integer_ring)
            (ring_mat2 a' b' c' d')
            (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper (q EXP 2))
              <=>
           (&(q EXP 2):int) divides (d * b' + --b * d'))`
  (LABEL_TAC "crit") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM(ISPECL [`special_linear_group
      integer_ring:(int^2^2)group`;
                                 `cohcarrier_gamma_h N (H:int->bool)`]
                        LEFT_COSET_SUBGROUP_GENERATED)] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) COHCARRIER_GAMMA_H_LEFT_COSET_EQ o
      lhand o snd) THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_INTER] THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) (ring_mat2 a b c d))
       (ring_mat2 a' b' c' d') IN cohcarrier_gamma_h N (H:int->bool)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`N:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
      ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) (ring_mat2 a b c d))
       (ring_mat2 a' b' c' d') IN cohcarrier_gamma_h N (H:int->bool)` THEN
    UNDISCH_TAC `ring_mat2 a b c d IN cohcarrier_gamma_h N (H:int->bool)` THEN
    REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COHCARRIER_INV_MUL_MAT2; IN_COHCARRIER_GAMMA_H_MAT2;
                 IN_COHCARRIER_GAMMA0_UPPER_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q) subgroup_of
    special_linear_group integer_ring /\
    (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper (q EXP 2))
    subgroup_of special_linear_group integer_ring`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP;
      COHCARRIER_GAMMA0_UPPER_SUBGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `~(q = 0) /\ c = (q - 1) + 1 ==> c = q`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h N (H:int->bool) INTER cohcarrier_gamma0_upper q)`;
    `cohcarrier_gamma_h N (H:int->bool) INTER
     cohcarrier_gamma0_upper (q EXP 2)`;
    `\j. ring_mat2 (&1) (&q * &j) (&0) (&1:int)`;
    `q - 1`] CARD_LEFT_COSETS_OF_REPRESENTATIVES) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               LEFT_COSET_SUBGROUP_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM SET_TAC[];
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_INTER; IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `j < q /\ k < (q:num)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&q * &k == &q * &j:int) (mod &(q EXP 2))` ASSUME_TAC THENL
     [REWRITE_TAC[int_congruent] THEN
      FIRST_X_ASSUM(MP_TAC o check (can (find_term
        ((=) `(divides):int->int->bool`)) o concl)) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `q * k < q EXP 2 /\ q * j < q EXP 2` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[EXP_2; LT_MULT_LCANCEL]; ALL_TAC] THEN
    SUBGOAL_THEN `&q * &k:int = &q * &j` MP_TAC THENL
     [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&(q EXP 2):int` THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`q * k < q EXP 2`; `q * j < q EXP 2`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
      REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ; EQ_MULT_LCANCEL] THEN
      ASM_MESON_TAC[]];
    REWRITE_TAC[FORALL_RING_MAT2; IN_INTER] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `ring_mat2 a b c d IN cohcarrier_gamma0_upper q` THEN
    REWRITE_TAC[IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b1:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])) THEN
    SUBGOAL_THEN `?j0. (&q:int) divides d * j0 + --b1`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `a * b1:int` THEN
      UNDISCH_TAC `a * d - (&q * b1) * c:int = &1` THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    EXISTS_TAC `num_of_int(j0 rem &q)` THEN
    SUBGOAL_THEN `&(num_of_int(j0 rem &q)) = j0 rem &q` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      ASM_SIMP_TAC[INT_REM_POS; INT_OF_NUM_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `num_of_int(j0 rem &q) < q` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`j0:int`; `&q:int`] INT_LT_REM) THEN
      ASM_SIMP_TAC[INT_OF_NUM_LT; LT_NZ];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "crit" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_REWRITE_TAC[INT_REM_DIV] THEN
    UNDISCH_TAC `(&q:int) divides d * j0 + --b1` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN CONV_TAC INTEGER_RULE]);;

(* For a prime q not dividing N the range of each of the three level maps    *)
(* from the level N q^2 has index q (q + 1) in Gamma_H(N): by the tower law  *)
(* through Gamma_0(q N) or Gamma^0(q).                                       *)

let COHCARRIER_INDEX_RANGE_IOTA_DEG_PRIME_SQ = prove
 (`!N q (H:int->bool).
        prime q /\ ~(q divides N) /\
        H subgroup_of unit_group(integer_mod_ring N)
        ==> CARD {left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h N H)) x
                    (IMAGE (cohcarrier_conj_lower 1)
                       (cohcarrier_gamma_h (N * q EXP 2)
                          (cohcarrier_pre_h N (q EXP 2) H))) |x|
                  x IN cohcarrier_gamma_h N H} = q * (q + 1) /\
            CARD {left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h N H)) x
                    (IMAGE (cohcarrier_conj_lower q)
                       (cohcarrier_gamma_h (N * q EXP 2)
                          (cohcarrier_pre_h N (q EXP 2) H))) |x|
                  x IN cohcarrier_gamma_h N H} = q * (q + 1) /\
            CARD {left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h N H)) x
                    (IMAGE (cohcarrier_conj_lower (q EXP 2))
                       (cohcarrier_gamma_h (N * q EXP 2)
                          (cohcarrier_pre_h N (q EXP 2) H))) |x|
                  x IN cohcarrier_gamma_h N H} = q * (q + 1)`,
  let mc266_d1 = prove
   (`!N q (H:int->bool).
          prime q /\ ~(q divides N) /\
          H subgroup_of unit_group(integer_mod_ring N)
          ==> CARD {left_coset (subgroup_generated
                                  (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h N H)) x
                      (IMAGE (cohcarrier_conj_lower 1)
                         (cohcarrier_gamma_h (N * q EXP 2)
                            (cohcarrier_pre_h N (q EXP 2) H))) |x|
                    x IN cohcarrier_gamma_h N H} = q * (q + 1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(N = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ; DIVIDES_0]; ALL_TAC] THEN
    REWRITE_TAC[COHCARRIER_IOTA_DEG_RANGE_PRE_H_1] THEN
    SUBGOAL_THEN `congruence_subgroup_0 (q EXP 2 * N) SUBSET
                  congruence_subgroup_0 (q * N)` (LABEL_TAC "c0") THENL
     [REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
      REPEAT GEN_TAC THEN
      MATCH_MP_TAC(TAUT `(b ==> c) ==> a /\ b ==> a /\ c`) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!l. ~(l = 0)
          ==> FINITE {left_coset (special_linear_group integer_ring) x
                        (cohcarrier_gamma_h N H INTER congruence_subgroup_0 l)
                      |x| x IN cohcarrier_gamma_h N H}` (LABEL_TAC "fin") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_INTER THEN
      ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; CONGRUENCE_SUBGROUP_0;
                   COHCARRIER_GAMMA0_LOWER_FINITE_INDEX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {left_coset (special_linear_group integer_ring) x
               (cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q * N))
              |x| x IN cohcarrier_gamma_h N H} /\
      FINITE {left_coset (special_linear_group integer_ring) x
               (cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q EXP 2 *
                 N))
              |x| x IN cohcarrier_gamma_h N H}` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "fin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h N H)`;
      `cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q * N)`;
      `cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q EXP 2 * N)`]
     CARD_LEFT_COSETS_TOWER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      COHCARRIER_GAMMA_H_SUBGROUP;
                 COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [USE_THEN "c0" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{left_coset (special_linear_group integer_ring) x
           (cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q EXP 2 * N))
         |x| x IN cohcarrier_gamma_h N H}` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_INTER] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COHCARRIER_INDEX_GAMMA_H_LOWER_PRIME] THEN
    MP_TAC(SPECL [`N * q:num`; `cohcarrier_pre_h N q H`; `q:num`]
      COHCARRIER_INDEX_GAMMA_H_LOWER_DVD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[COHCARRIER_PRE_H_SUBGROUP; MULT_EQ_0] THEN
      SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED;
                GSYM COHCARRIER_GAMMA_H_INTER_GAMMA0_MUL] THEN
    SUBST1_TAC(NUM_RING `q * N * q = q EXP 2 * N`) THEN
    SUBST1_TAC(ARITH_RULE `(N:num) * q = q * N`) THEN
    SUBGOAL_THEN
     `(cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q * N)) INTER
      congruence_subgroup_0 (q EXP 2 * N) =
      cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q EXP 2 * N)`
    SUBST1_TAC THENL [USE_THEN "c0" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ARITH_TAC) in
  let mc266_dq = prove
   (`!N q (H:int->bool).
          prime q /\ ~(q divides N) /\
          H subgroup_of unit_group(integer_mod_ring N)
          ==> CARD {left_coset (subgroup_generated
                                  (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h N H)) x
                      (IMAGE (cohcarrier_conj_lower q)
                         (cohcarrier_gamma_h (N * q EXP 2)
                            (cohcarrier_pre_h N (q EXP 2) H))) |x|
                    x IN cohcarrier_gamma_h N H} = q * (q + 1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(N = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ; DIVIDES_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_RANGE_PRE_H_SQ_Q] THEN
    SUBGOAL_THEN
     `cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H) =
      cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q * N)`
    (LABEL_TAC "hq") THENL
     [REWRITE_TAC[GSYM COHCARRIER_GAMMA_H_INTER_GAMMA0_MUL] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "hq" SUBST1_TAC THEN
    SUBGOAL_THEN
     `(cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q * N))
      subgroup_of special_linear_group integer_ring`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
      ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; CONGRUENCE_SUBGROUP_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h N H)`;
      `cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q * N)`;
      `(cohcarrier_gamma_h N H INTER congruence_subgroup_0 (q * N)) INTER
       cohcarrier_gamma0_upper q`]
     CARD_LEFT_COSETS_TOWER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      COHCARRIER_GAMMA_H_SUBGROUP;
                 COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                     CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                     COHCARRIER_GAMMA_H_SUBGROUP] THEN
        CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
        MATCH_MP_TAC SUBGROUP_OF_INTER THEN
        ASM_REWRITE_TAC[COHCARRIER_GAMMA0_UPPER_SUBGROUP];
        SET_TAC[];
        MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_INTER THEN
        ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; CONGRUENCE_SUBGROUP_0;
                     COHCARRIER_GAMMA0_LOWER_FINITE_INDEX; MULT_EQ_0];
        MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_INTER THEN
        ASM_SIMP_TAC[COHCARRIER_GAMMA0_UPPER_SUBGROUP;
                     COHCARRIER_GAMMA0_UPPER_FINITE_INDEX]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COHCARRIER_INDEX_GAMMA_H_LOWER_PRIME] THEN
    MP_TAC(SPECL [`N * q:num`; `cohcarrier_pre_h N q H`; `q:num`]
      COHCARRIER_INDEX_GAMMA_H_UPPER_DVD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[COHCARRIER_PRE_H_SUBGROUP] THEN
      SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN
    USE_THEN "hq" SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC) in
  let mc266_dq2 = prove
   (`!N q (H:int->bool).
          prime q /\ ~(q divides N) /\
          H subgroup_of unit_group(integer_mod_ring N)
          ==> CARD {left_coset (subgroup_generated
                                  (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h N H)) x
                      (IMAGE (cohcarrier_conj_lower (q EXP 2))
                         (cohcarrier_gamma_h (N * q EXP 2)
                            (cohcarrier_pre_h N (q EXP 2) H))) |x|
                    x IN cohcarrier_gamma_h N H} = q * (q + 1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(N = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ; DIVIDES_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q; EXP_EQ_0] THEN
    SUBGOAL_THEN
     `cohcarrier_gamma0_upper (q EXP 2) SUBSET cohcarrier_gamma0_upper q`
    (LABEL_TAC "c0") THENL
     [REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2]
       THEN
      REPEAT GEN_TAC THEN
      MATCH_MP_TAC(TAUT `(b ==> c) ==> a /\ b ==> a /\ c`) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!l. ~(l = 0)
          ==> FINITE {left_coset (special_linear_group integer_ring) x
                        (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper
                          l)
                      |x| x IN cohcarrier_gamma_h N H}` (LABEL_TAC "fin") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_INTER THEN
      ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP;
        COHCARRIER_GAMMA0_UPPER_SUBGROUP;
                   COHCARRIER_GAMMA0_UPPER_FINITE_INDEX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {left_coset (special_linear_group integer_ring) x
               (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q)
              |x| x IN cohcarrier_gamma_h N H} /\
      FINITE {left_coset (special_linear_group integer_ring) x
               (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper (q EXP 2))
              |x| x IN cohcarrier_gamma_h N H}` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "fin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[EXP_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h N H)`;
      `cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q`;
      `cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper (q EXP 2)`]
     CARD_LEFT_COSETS_TOWER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      COHCARRIER_GAMMA_H_SUBGROUP;
                 COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [USE_THEN "c0" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{left_coset (special_linear_group integer_ring) x
           (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper (q EXP 2))
         |x| x IN cohcarrier_gamma_h N H}` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_INTER] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME] THEN
    REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[COHCARRIER_INDEX_GAMMA_H_UPPER_SQ] THEN ARITH_TAC) in
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[mc266_d1; mc266_dq; mc266_dq2]);;

(* The relative indices of these ranges, at the full level: 1 in             *)
(* Gamma^0(d) and in Gamma_0(d N) for the level N d, and q in Gamma_0(q N)   *)
(* and Gamma^0(q) for the level N q^2.                                       *)

let COHCARRIER_INDEX_RANGE_IOTA_DEG_UPPER_ONE = prove
 (`!(N:num) (d:num).
        ~(d = 0)
        ==> CARD {left_coset (subgroup_generated
                               (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N
                                 (group_carrier(unit_group(integer_mod_ring
                                   N))))) x
                   (IMAGE (cohcarrier_conj_lower d)
                     (cohcarrier_gamma_h (N * d)
                       (group_carrier(unit_group(integer_mod_ring (N * d))))))
                         |x|
                  x IN cohcarrier_gamma_h N
                         (group_carrier(unit_group(integer_mod_ring N))) INTER
                       cohcarrier_gamma0_upper d} = 1`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(SPECL [`N:num`; `d:num`] COHCARRIER_PRE_H_FULL)] THEN
  ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q] THEN
  ABBREV_TAC `G = subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h N
                     (group_carrier(unit_group(integer_mod_ring N))))` THEN
  ABBREV_TAC `K = cohcarrier_gamma_h N
                   (group_carrier(unit_group(integer_mod_ring N))) INTER
                  cohcarrier_gamma0_upper d` THEN
  SUBGOAL_THEN `(K:int^2^2->bool) subgroup_of G` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G"; "K"] THEN
    MATCH_MP_TAC COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `{left_coset G x K |x| x IN K} = {K:int^2^2->bool}`
   (fun th -> REWRITE_TAC[th; CARD_SING]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `y:int^2^2->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_MESON_TAC[LEFT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET];
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `group_id G:int^2^2` THEN
    ASM_MESON_TAC[LEFT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET; GROUP_ID]]);;

let COHCARRIER_INDEX_RANGE_IOTA_DEG_LOWER_ONE = prove
 (`!(N:num) (d:num).
        CARD {left_coset (subgroup_generated
                          (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N
                            (group_carrier(unit_group(integer_mod_ring N)))))
                              x
              (IMAGE (cohcarrier_conj_lower 1)
                (cohcarrier_gamma_h (N * d)
                  (group_carrier(unit_group(integer_mod_ring (N * d)))))) |x|
             x IN cohcarrier_gamma_h N
                    (group_carrier(unit_group(integer_mod_ring N))) INTER
                  congruence_subgroup_0 (d * N)} = 1`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM(SPECL [`N:num`; `d:num`] COHCARRIER_PRE_H_FULL)] THEN
  REWRITE_TAC[COHCARRIER_IOTA_DEG_RANGE_PRE_H_1] THEN
  ABBREV_TAC `G = subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h N
                     (group_carrier(unit_group(integer_mod_ring N))))` THEN
  ABBREV_TAC `K = cohcarrier_gamma_h N
                   (group_carrier(unit_group(integer_mod_ring N))) INTER
                  congruence_subgroup_0 (d * N)` THEN
  SUBGOAL_THEN `(K:int^2^2->bool) subgroup_of G` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G"; "K"] THEN
    MATCH_MP_TAC COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `{left_coset G x K |x| x IN K} = {K:int^2^2->bool}`
   (fun th -> REWRITE_TAC[th; CARD_SING]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `y:int^2^2->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_MESON_TAC[LEFT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET];
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `group_id G:int^2^2` THEN
    ASM_MESON_TAC[LEFT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET; GROUP_ID]]);;

let COHCARRIER_INDEX_RANGE_IOTA_DEG_ONE_LOWER_SQ = prove
 (`!(N:num) (q:num).
        ~(N = 0) /\ prime q
        ==> CARD {left_coset (subgroup_generated
                          (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N
                            (group_carrier(unit_group(integer_mod_ring N)))))
                              x
              (IMAGE (cohcarrier_conj_lower 1)
                (cohcarrier_gamma_h (N * q EXP 2)
                  (group_carrier(unit_group
                     (integer_mod_ring (N * q EXP 2)))))) |x|
             x IN cohcarrier_gamma_h N
                    (group_carrier(unit_group(integer_mod_ring N))) INTER
                  congruence_subgroup_0 (q * N)} = q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(SPECL [`N:num`; `q EXP 2`] COHCARRIER_PRE_H_FULL)] THEN
  REWRITE_TAC[COHCARRIER_IOTA_DEG_RANGE_PRE_H_1] THEN
  SUBGOAL_THEN `congruence_subgroup_0 (q EXP 2 * N) SUBSET
                congruence_subgroup_0 (q * N)` (LABEL_TAC "c0") THENL
   [REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> a /\ b ==> a /\ c`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`N * q:num`;
                `cohcarrier_pre_h N q
                   (group_carrier(unit_group(integer_mod_ring N)))`;
                `q:num`] COHCARRIER_INDEX_GAMMA_H_LOWER_DVD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_PRE_H_SUBGROUP; CARRIER_SUBGROUP_OF; MULT_EQ_0]
     THEN
    SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED;
              GSYM COHCARRIER_GAMMA_H_INTER_GAMMA0_MUL] THEN
  SUBST1_TAC(NUM_RING `(q:num) * N * q = q EXP 2 * N`) THEN
  SUBST1_TAC(ARITH_RULE `(N:num) * q = q * N`) THEN
  SUBGOAL_THEN
   `(cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N)))
     INTER
     congruence_subgroup_0 (q * N)) INTER
    congruence_subgroup_0 (q EXP 2 * N) =
    cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N))) INTER
    congruence_subgroup_0 (q EXP 2 * N)`
  SUBST1_TAC THENL [USE_THEN "c0" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[]);;

let COHCARRIER_INDEX_RANGE_IOTA_DEG_SQ_REL = prove
 (`!(N:num) (q:num) (d:num) (h:int^2^2->bool).
     ~(N = 0) /\ ~(q = 0) /\ ~(d = 0) /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d /\
     h subgroup_of subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N))))
         /\
     IMAGE (cohcarrier_conj_lower d)
       (cohcarrier_gamma_h (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))) SUBSET h
           /\
     CARD {left_coset (subgroup_generated (special_linear_group integer_ring)
             (cohcarrier_gamma_h N
               (group_carrier(unit_group(integer_mod_ring N))))) x
            (IMAGE (cohcarrier_conj_lower d)
              (cohcarrier_gamma_h (N * q EXP 2)
                (group_carrier(unit_group
                  (integer_mod_ring (N * q EXP 2)))))) |x|
           x IN cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N)))} =
       q * (q + 1) /\
     CARD {left_coset (subgroup_generated (special_linear_group integer_ring)
             (cohcarrier_gamma_h N
               (group_carrier(unit_group(integer_mod_ring N))))) x h |x|
           x IN cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N)))} = q + 1
     ==> CARD {left_coset (subgroup_generated (special_linear_group
       integer_ring)
                (cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N))))) x
               (IMAGE (cohcarrier_conj_lower d)
                 (cohcarrier_gamma_h (N * q EXP 2)
                   (group_carrier(unit_group
                     (integer_mod_ring (N * q EXP 2)))))) |x|
              x IN h} = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `N * q EXP 2`;
                `group_carrier(unit_group(integer_mod_ring N))`;
                `group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))`;
                `d:num`] COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0; EXP_EQ_0] THEN
  STRIP_TAC THEN MATCH_MP_TAC CARD_LEFT_COSETS_REL_INDEX_GEN THEN EXISTS_TAC
    `q + 1` THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
    COHCARRIER_GAMMA_H_SUBGROUP;
               CARRIER_SUBGROUP_OF] THEN
  ARITH_TAC);;

let COHCARRIER_INDEX_RANGE_IOTA_DEG_SQ_REL_THREE = prove
 (`!(N:num) (q:num).
     ~(N = 0) /\ prime q /\ ~(q divides N)
     ==> CARD {left_coset (subgroup_generated (special_linear_group
       integer_ring)
                (cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N))))) x
               (IMAGE (cohcarrier_conj_lower q)
                 (cohcarrier_gamma_h (N * q EXP 2)
                   (group_carrier(unit_group
                     (integer_mod_ring (N * q EXP 2)))))) |x|
              x IN cohcarrier_gamma_h N
                     (group_carrier(unit_group(integer_mod_ring N))) INTER
                   cohcarrier_gamma0_upper q} = q /\
         CARD {left_coset (subgroup_generated (special_linear_group
           integer_ring)
                (cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N))))) x
               (IMAGE (cohcarrier_conj_lower (q EXP 2))
                 (cohcarrier_gamma_h (N * q EXP 2)
                   (group_carrier(unit_group
                     (integer_mod_ring (N * q EXP 2)))))) |x|
              x IN cohcarrier_gamma_h N
                     (group_carrier(unit_group(integer_mod_ring N))) INTER
                   cohcarrier_gamma0_upper q} = q /\
         CARD {left_coset (subgroup_generated (special_linear_group
           integer_ring)
                (cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N))))) x
               (IMAGE (cohcarrier_conj_lower q)
                 (cohcarrier_gamma_h (N * q EXP 2)
                   (group_carrier(unit_group
                     (integer_mod_ring (N * q EXP 2)))))) |x|
              x IN cohcarrier_gamma_h N
                     (group_carrier(unit_group(integer_mod_ring N))) INTER
                   congruence_subgroup_0 (q * N)} = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`] COHCARRIER_LEVEL_LE_TOP_SQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`] COHCARRIER_IOTA_RANGE_SQ_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[COHCARRIER_PRE_H_FULL]
   (SPECL [`N:num`; `q:num`; `group_carrier(unit_group(integer_mod_ring N))`]
     COHCARRIER_INDEX_RANGE_IOTA_DEG_PRIME_SQ)) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
                `q:num`] COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME) THEN
  MP_TAC(SPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
                `q:num`] COHCARRIER_INDEX_GAMMA_H_LOWER_PRIME) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COHCARRIER_INDEX_RANGE_IOTA_DEG_SQ_REL THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF; EXP_EQ_0;
               COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF; CARRIER_SUBGROUP_OF]);;

(* ------------------------------------------------------------------------- *)
(* j_deg d (i_deg (d q) f) = index * (lower operator at q) f for q coprime   *)
(* to the level.                                                             *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_LOWER_COPRIME = prove
 (`!r M (H:int->bool) M' (H':int->bool) d d' q (V:B group) (e:R->B->B) f.
        ~(q = 0) /\ coprime(q,M) /\ cohcarrier_level_le M M' H H' d /\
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
(* The trace maps compose: j_deg (d1 d2) = j_deg d1 o j_deg d2 through a     *)
(* middle level. The correspondence of the composite is the image of the     *)
(* top group under conj_lower (d1 d2) with conj_upper (d1 d2).               *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_COMP = prove
 (`!(r:R ring) M1 (H1:int->bool) M2 (H2:int->bool) M3 (H3:int->bool)
    (d1:num) (d2:num) (V:B group) (e:R->B->B) (f:int^2^2->B).
        cohcarrier_level_le M1 M2 H1 H2 d1 /\
        cohcarrier_level_le M2 M3 H2 H3 d2 /\
        cohcarrier_level_le M1 M3 H1 H3 (d1 * d2) /\
        ~(M2 = 0) /\ ~(M3 = 0) /\ ~(d1 = 0) /\ ~(d2 = 0) /\
        H1 subgroup_of unit_group(integer_mod_ring M1) /\
        H2 subgroup_of unit_group(integer_mod_ring M2) /\
        H3 subgroup_of unit_group(integer_mod_ring M3) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M3 H3 (V,e)))
        ==> cohcarrier_j_deg M1 H1 M3 H3 (d1 * d2) (V,e) f =
            cohcarrier_j_deg M1 H1 M2 H2 d1 (V,e)
              (cohcarrier_j_deg M2 H2 M3 H3 d2 (V,e) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M2:num`; `M3:num`; `H2:int->bool`; `H3:int->bool`; `d2:num`]
    COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  MP_TAC(SPECL [`M2:num`; `M3:num`; `H2:int->bool`; `H3:int->bool`; `d2:num`]
    COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:R ring`; `M3:num`; `H3:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN cohcarrier_gamma_h M3 H3
        ==> cohcarrier_conj_lower d2 g IN cohcarrier_gamma_h M2 H2 /\
            &d2 divides g$2$1 /\ &(d1 * d2) divides g$2$1 /\
            &d1 divides (cohcarrier_conj_lower d2 g)$2$1`
  (LABEL_TAC "g3") THENL
   [ASM_MESON_TAC[COHCARRIER_LEVEL_LE_CONJ_LOWER_IN;
                  COHCARRIER_LEVEL_LE_DVD_ENTRY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M1:num`; `H1:int->bool`; `M2:num`; `H2:int->bool`;
    `d1:num`;
    `IMAGE (cohcarrier_conj_lower d2) (cohcarrier_gamma_h M3 H3)`;
    `cohcarrier_conj_upper d2`;
    `IMAGE (cohcarrier_conj_lower (d1 * d2)) (cohcarrier_gamma_h M3 H3)`;
    `cohcarrier_conj_upper (d1 * d2)`; `V:B group`; `e:R->B->B`;
    `f:int^2^2->B`] COHCARRIER_J_DEG_COMPOSE) THEN
  REWRITE_TAC[GSYM COHCARRIER_J_DEG_CORES] THEN
  DISCH_THEN(fun th -> CONV_TAC SYM_CONV THEN MATCH_MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M3 (H3:int->bool))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:int^2^2` THEN EQ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:int^2^2`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "g3" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(g:int^2^2) IN cohcarrier_gamma_h M3 H3`))) THEN
      REWRITE_TAC[COHCARRIER_IOTA_DEG_COMP] THEN
      ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_CONJ_LOWER] THEN CONJ_TAC THENL
       [EXISTS_TAC `cohcarrier_conj_lower d2 (g:int^2^2)` THEN
        ASM_REWRITE_TAC[];
        EXISTS_TAC `g:int^2^2` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC MP_TAC) THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:int^2^2`
       (CONJUNCTS_THEN2 (LABEL_TAC "eq") ASSUME_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `y:int^2^2`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
      SUBGOAL_THEN `&d1 divides (y:int^2^2)$2$1` ASSUME_TAC THENL
       [MATCH_MP_TAC COHCARRIER_LEVEL_LE_DVD_ENTRY THEN
        MAP_EVERY EXISTS_TAC
         [`M1:num`; `M2:num`; `H1:int->bool`; `H2:int->bool`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "eq" MP_TAC THEN
      ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_CONJ_LOWER] THEN
      DISCH_THEN SUBST_ALL_TAC THEN EXISTS_TAC `g:int^2^2` THEN
      ASM_REWRITE_TAC[COHCARRIER_IOTA_DEG_COMP]];
    X_GEN_TAC `x:int^2^2` THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:int^2^2`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "g3" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(g:int^2^2) IN cohcarrier_gamma_h M3 H3`))) THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
     [COHCARRIER_IOTA_DEG_COMP] THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_CONJ_LOWER; MULT_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* The corners of the table between the levels N and N q^2, q a prime not    *)
(* dividing N, at the full level: through the level N q,                     *)
(*   j_deg q^2 (i_deg 1 f) = T_q (T_q f) - (q + 1) f = j_deg 1 (i_deg q^2 f) *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_I_DEG_CORNER_PRIME_SQ = prove
 (`!(r:R ring) N q (V:B group) (e:R->B->B) (f:int^2^2->B).
        ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
        ==> cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
              (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              1 (V,e)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (q EXP 2) f) =
            group_div (FST(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
             (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
               N))) q (V,e)
               (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                 N))) q (V,e) f))
             (SND(cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (V,e))
               (ring_of_num r (q + 1))
               f) /\
            cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
              (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              (q EXP 2) (V,e)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                1 f) =
            group_div (FST(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
             (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
               N))) q (V,e)
               (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                 N))) q (V,e) f))
             (SND(cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (V,e))
               (ring_of_num r (q + 1))
               f)`,
  let mc482_c2 = prove
   (`!(r:R ring) N q (V:B group) (e:R->B->B) (f:int^2^2->B).
       ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (V,e) /\
       f IN group_carrier(FST(cohcarrier_h1 (N)
         (group_carrier(unit_group(integer_mod_ring (N)))) (V,e)))
       ==> cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring (N))))
         ((N * q) * q)
             (group_carrier(unit_group(integer_mod_ring ((N * q) * q)))) (q *
               q)
               (V,e)
             (cohcarrier_i_deg ((N * q) * q)
               (group_carrier(unit_group(integer_mod_ring ((N * q) * q)))) 1 f)
                 =
           group_div (FST(cohcarrier_h1 (N)
             (group_carrier(unit_group(integer_mod_ring (N)))) (V,e)))
            (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
              (N)))) q (V,e)
              (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                (N)))) q (V,e) f))
            (SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
              (N)))) (V,e)) (ring_of_num r (q + 1)) f)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `q:num`; `(group_carrier(unit_group(integer_mod_ring
      (N))))`] COHCARRIER_LEVEL_LE_PRE_H) THEN
    MP_TAC(SPECL [`N * q:num`; `q:num`;
      `(group_carrier(unit_group(integer_mod_ring (N * q))))`]
      COHCARRIER_LEVEL_LE_PRE_H) THEN
    MP_TAC(SPECL [`N:num`; `q * q:num`;
      `(group_carrier(unit_group(integer_mod_ring (N))))`]
        COHCARRIER_LEVEL_LE_PRE_H) THEN
    REWRITE_TAC[COHCARRIER_PRE_H_FULL; MULT_ASSOC] THEN
      ASM_REWRITE_TAC[MULT_EQ_0]
      THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!k. (group_carrier(unit_group(integer_mod_ring (k))))
      subgroup_of unit_group(integer_mod_ring k)`
    ASSUME_TAC THENL [REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring (N)))) q
       (V:B group,e:R->B->B)
        (f:int^2^2->B) IN
      group_carrier(FST(cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring (N)))) (V,e)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cohcarrier_i_deg (N * q) (group_carrier(unit_group(integer_mod_ring (N *
       q)))) 1 (f:int^2^2->B) IN
      group_carrier(FST(cohcarrier_h1 (N * q)
        (group_carrier(unit_group(integer_mod_ring (N * q)))) (V:B
          group,e:R->B->B)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `N:num`; `N * q:num`;
       `(group_carrier(unit_group(integer_mod_ring (N))))`;
                     `(group_carrier(unit_group(integer_mod_ring (N * q))))`;
                       `1`; `V:B group`; `e:R->B->B`]
        COHCARRIER_I_DEG_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N * q:num`; `(N * q) * q:num`;
      `(group_carrier(unit_group(integer_mod_ring (N * q))))`;
                   `(group_carrier(unit_group(integer_mod_ring ((N * q) *
                     q))))`; `1`; `1`; `f:int^2^2->B`]
      COHCARRIER_I_DEG_COMP) THEN
    ASM_REWRITE_TAC[ARITH_EQ; MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`;
      `(group_carrier(unit_group(integer_mod_ring (N))))`; `N * q:num`;
        `(group_carrier(unit_group(integer_mod_ring (N * q))))`;
                   `(N * q) * q:num`;
                     `(group_carrier(unit_group(integer_mod_ring ((N * q) *
                       q))))`; `q:num`; `q:num`;
                   `V:B group`; `e:R->B->B`;
                   `cohcarrier_i_deg ((N * q) * q)
                     (group_carrier(unit_group(integer_mod_ring ((N * q) *
                       q))))
                       1
                     (cohcarrier_i_deg (N * q)
                       (group_carrier(unit_group(integer_mod_ring (N * q)))) 1
                         (f:int^2^2->B))`] COHCARRIER_J_DEG_COMP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0] THEN
      MP_TAC(ISPECL [`r:R ring`; `N * q:num`; `(N * q) * q:num`;
                     `(group_carrier(unit_group(integer_mod_ring (N * q))))`;
                       `(group_carrier(unit_group(integer_mod_ring ((N * q) *
                         q))))`; `1`;
                     `V:B group`; `e:R->B->B`]
        COHCARRIER_I_DEG_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[ARITH_EQ; MULT_EQ_0] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `N * q:num`;
      `(group_carrier(unit_group(integer_mod_ring (N * q))))`; `(N * q) *
        q:num`;
                   `(group_carrier(unit_group(integer_mod_ring ((N * q) *
                     q))))`; `q:num`; `1`; `q:num`; `V:B group`;
                   `e:R->B->B`;
                   `cohcarrier_i_deg (N * q)
                     (group_carrier(unit_group(integer_mod_ring (N * q)))) 1
                       (f:int^2^2->B)`]
      COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_T) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; MULT_CLAUSES; ARITH_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[COHCARRIER_INDEX_RANGE_IOTA_DEG_UPPER_ONE] THEN
    MP_TAC(ISPECL [`r:R ring`; `N * q:num`;
      `(group_carrier(unit_group(integer_mod_ring (N * q))))`; `V:B group`;
                   `e:R->B->B`;
                   `cohcarrier_hecke_t (N * q)
                     (group_carrier(unit_group(integer_mod_ring (N * q)))) q
                       (V:B group,e:R->B->B)
                     (cohcarrier_i_deg (N * q)
                       (group_carrier(unit_group(integer_mod_ring (N * q)))) 1
                         (f:int^2^2->B))`]
      COHCARRIER_H1_SMUL_1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`; `V:B group`; `e:R->B->B`;
                   `f:int^2^2->B`] COHCARRIER_HECKE_T_I_DEG_INTERCHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`;
      `(group_carrier(unit_group(integer_mod_ring (N))))`; `N * q:num`;
        `(group_carrier(unit_group(integer_mod_ring (N * q))))`;
                   `q:num`; `V:B group`; `e:R->B->B`]
      COHCARRIER_J_DEG_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
      THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o
      snd))
      THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN
      MP_TAC(ISPECL [`r:R ring`; `N:num`; `N * q:num`;
        `(group_carrier(unit_group(integer_mod_ring (N))))`;
                     `(group_carrier(unit_group(integer_mod_ring (N * q))))`;
                       `1`; `V:B group`; `e:R->B->B`]
        COHCARRIER_I_DEG_HOMOMORPHISM) THEN
      MP_TAC(ISPECL [`r:R ring`; `N:num`; `N * q:num`;
        `(group_carrier(unit_group(integer_mod_ring (N))))`;
                     `(group_carrier(unit_group(integer_mod_ring (N * q))))`;
                       `q:num`; `V:B group`; `e:R->B->B`]
        COHCARRIER_I_DEG_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN
      REPEAT(DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER))
        THEN
      ASM_SIMP_TAC[COHCARRIER_HECKE_T_IN_H1];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`;
      `(group_carrier(unit_group(integer_mod_ring (N))))`; `V:B group`;
                   `e:R->B->B`; `cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring (N)))) q (V:B
                       group,e:R->B->B) f`]
      COHCARRIER_DEGENERACY_TABLE_PRIME) THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`;
      `(group_carrier(unit_group(integer_mod_ring (N))))`; `V:B group`;
                   `e:R->B->B`; `f:int^2^2->B`]
      COHCARRIER_DEGENERACY_TABLE_PRIME) THEN
    ASM_SIMP_TAC[COHCARRIER_PRE_H_FULL; COHCARRIER_HECKE_T_IN_H1]) in
  let mc482_c1 = prove
   (`!(r:R ring) N q (V:B group) (e:R->B->B) (f:int^2^2->B).
       ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (V,e) /\
       f IN group_carrier(FST(cohcarrier_h1 (N)
         (group_carrier(unit_group(integer_mod_ring (N)))) (V,e)))
       ==> cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring (N))))
         (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1
               (V,e)
             (cohcarrier_i_deg (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q
                 EXP 2) f) =
           group_div (FST(cohcarrier_h1 (N)
             (group_carrier(unit_group(integer_mod_ring (N)))) (V,e)))
            (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
              (N)))) q (V,e)
              (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                (N)))) q (V,e) f))
            (SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
              (N)))) (V,e)) (ring_of_num r (q + 1)) f)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0) /\ coprime(q * q,N)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ; COPRIME_LMUL; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `!k. (group_carrier(unit_group(integer_mod_ring (k))))
      subgroup_of unit_group(integer_mod_ring k)`
    ASSUME_TAC THENL [REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `q * q:num`;
      `(group_carrier(unit_group(integer_mod_ring (N))))`]
        COHCARRIER_LEVEL_LE_PRE_H) THEN
    ASM_REWRITE_TAC[COHCARRIER_PRE_H_FULL] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring (N)))) (q
       * q) (V:B group,e:R->B->B) (f:int^2^2->B) IN
      group_carrier(FST(cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring (N)))) (V:B
          group,e:R->B->B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[MULT_EQ_0];
      ALL_TAC] THEN
    REWRITE_TAC[EXP_2] THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`;
      `(group_carrier(unit_group(integer_mod_ring (N))))`; `N * q * q:num`;
                   `(group_carrier(unit_group(integer_mod_ring (N * q * q))))`;
                     `1`; `q * q:num`; `q * q:num`;
                   `V:B group`; `e:R->B->B`; `f:int^2^2->B`]
      COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_LOWER_COPRIME) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; MULT_EQ_0; ARITH_EQ] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM num_divides] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
      REWRITE_TAC[DIVIDES_REFL];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COHCARRIER_INDEX_RANGE_IOTA_DEG_LOWER_ONE] THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `q * q:num`; `V:B group`; `e:R->B->B`;
                   `f:int^2^2->B`]
                     COHCARRIER_HECKE_LOWER_EQ_HECKE_T_TOP_COPRIME) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[COHCARRIER_H1_SMUL_1] THEN
    SUBGOAL_THEN
     `cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring (N)))) (q
       * q) (V:B group,e:R->B->B) (f:int^2^2->B) =
      cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring (N)))) (N *
        q * q) (group_carrier(unit_group(integer_mod_ring (N * q * q)))) (q *
          q)
          (V:B group,e:R->B->B)
        (cohcarrier_i_deg (N * q * q)
          (group_carrier(unit_group(integer_mod_ring
          (N * q * q)))) 1 f)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `N:num`;
       `(group_carrier(unit_group(integer_mod_ring (N))))`; `N * q * q:num`;
                     `(group_carrier(unit_group(integer_mod_ring (N * q *
                       q))))`; `q * q:num`; `1`; `q * q:num`;
                     `V:B group`; `e:R->B->B`; `f:int^2^2->B`]
        COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_T) THEN
      ASM_SIMP_TAC[COHCARRIER_INDEX_RANGE_IOTA_DEG_UPPER_ONE;
        COHCARRIER_H1_SMUL_1; MULT_EQ_0; ARITH_EQ;
                   MULT_CLAUSES];
      ALL_TAC] THEN
    REWRITE_TAC[MULT_ASSOC] THEN MATCH_MP_TAC mc482_c2 THEN ASM_REWRITE_TAC[])
      in
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC mc482_c1 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[EXP_2; MULT_ASSOC] THEN MATCH_MP_TAC mc482_c2 THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* All nine composites j_deg d o i_deg d', d, d' in {1, q, q^2}: the         *)
(* diagonal is q (q + 1), the four neighbours are q T_q, the corners above.  *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_I_DEG_NINE_IDENTITIES_PRIME = prove
 (`!(r:R ring) N q (V:B group) (e:R->B->B) (f:int^2^2->B).
        ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
        ==> cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
              (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              1 (V,e)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                1 f) =
            SND(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e))
              (ring_of_num r (q * (q + 1)))
              f /\
            cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
              (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              q (V,e)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                q f) =
            SND(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e))
              (ring_of_num r (q * (q + 1)))
              f /\
            cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
              (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              (q EXP 2) (V,e)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (q EXP 2) f) =
            SND(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e))
              (ring_of_num r (q * (q + 1)))
              f /\
            cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
              (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              1 (V,e)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                q f) =
            SND(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e))
              (ring_of_num r (q))
              (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                N))) q (V,e) f) /\
            cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
              (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              q (V,e)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                1 f) =
            SND(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e))
              (ring_of_num r (q))
              (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                N))) q (V,e) f) /\
            cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
              (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              q (V,e)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (q EXP 2) f) =
            SND(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e))
              (ring_of_num r (q))
              (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                N))) q (V,e) f) /\
            cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
              (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              (q EXP 2) (V,e)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                q f) =
            SND(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e))
              (ring_of_num r (q))
              (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                N))) q (V,e) f) /\
            cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
              (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              1 (V,e)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (q EXP 2) f) =
            group_div (FST(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
             (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
               N))) q (V,e)
               (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                 N))) q (V,e) f))
             (SND(cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (V,e))
               (ring_of_num r (q + 1))
               f) /\
            cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
              (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              (q EXP 2) (V,e)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                1 f) =
            group_div (FST(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
             (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
               N))) q (V,e)
               (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                 N))) q (V,e) f))
             (SND(cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (V,e))
               (ring_of_num r (q + 1))
               f)`,
  let mc483_c4 = prove
   (`!(r:R ring) N q (V:B group) (e:R->B->B) (f:int^2^2->B).
       ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (V,e) /\
       f IN group_carrier(FST(cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
       ==> cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
             (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1
               (V,e)
             (cohcarrier_i_deg (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q f)
                 =
           SND(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (V,e))
             (ring_of_num r (q))
             (cohcarrier_hecke_t N
                (group_carrier(unit_group(integer_mod_ring N))) q (V,e) f)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `(&(1 * q):int) divides &(N * q EXP 2)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM num_divides; MULT_CLAUSES; EXP_2] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN MATCH_MP_TAC DIVIDES_RMUL THEN
      REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `q EXP 2`;
                  `group_carrier(unit_group(integer_mod_ring N))`]
      COHCARRIER_LEVEL_LE_PRE_H) THEN
    ASM_REWRITE_TAC[COHCARRIER_PRE_H_FULL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`;
                   `group_carrier(unit_group(integer_mod_ring N))`;
                   `N * q EXP 2`;
                   `group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))`;
                   `1`; `q:num`; `q:num`; `V:B group`; `e:R->B->B`;
                   `f:int^2^2->B`]
      COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_LOWER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_CLAUSES; MULT_EQ_0; EXP_EQ_0;
                      ARITH_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COHCARRIER_INDEX_RANGE_IOTA_DEG_ONE_LOWER_SQ] THEN
      AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`; `V:B group`; `e:R->B->B`;
                   `f:int^2^2->B`] COHCARRIER_HECKE_SYM_TOP) THEN
    ASM_REWRITE_TAC[]) in
  let mc483_c567 = prove
   (`!(r:R ring) N q (V:B group) (e:R->B->B) (f:int^2^2->B).
       ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (V,e) /\
       f IN group_carrier(FST(cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
       ==> cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
             (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q
               EXP
               2))))
             q (V,e)
             (cohcarrier_i_deg (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
               1 f) =
           SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (V,e))
             (ring_of_num r (q))
             (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
               N))) q (V,e) f) /\
           cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
             (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q
               EXP
               2))))
             q (V,e)
             (cohcarrier_i_deg (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
               (q EXP 2) f) =
           SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (V,e))
             (ring_of_num r (q))
             (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
               N))) q (V,e) f) /\
           cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
             (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q
               EXP
               2))))
             (q EXP 2) (V,e)
             (cohcarrier_i_deg (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
               q f) =
           SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (V,e))
             (ring_of_num r (q))
             (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
               N))) q (V,e) f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((q:num) = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `(&((q:num) * q):int) divides &((N:num) * q EXP 2)` ASSUME_TAC
      THENL
     [REWRITE_TAC[GSYM num_divides; EXP_2] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
      REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `q:num`] COHCARRIER_LEVEL_LE_TOP_SQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `q:num`]
      COHCARRIER_INDEX_RANGE_IOTA_DEG_SQ_REL_THREE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `N:num`;
       `group_carrier(unit_group(integer_mod_ring N))`; `(N:num) * q EXP 2`;
                     `group_carrier(unit_group(integer_mod_ring (N * q EXP
                       2)))`; `q:num`; `1:num`; `q:num`;
                     `V:B group`; `e:R->B->B`; `f:int^2^2->B`]
        COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_T) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_CLAUSES; MULT_EQ_0; EXP_EQ_0;
                        ARITH_EQ; EQT_INTRO(SPEC `q:num` EXP_2)];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:R ring`; `N:num`;
        `group_carrier(unit_group(integer_mod_ring N))`; `(N:num) * q EXP 2`;
                     `group_carrier(unit_group(integer_mod_ring (N * q EXP
                       2)))`; `q:num`; `(q:num) EXP 2`; `q:num`;
                     `V:B group`; `e:R->B->B`; `f:int^2^2->B`]
        COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_LOWER) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_CLAUSES; MULT_EQ_0; EXP_EQ_0;
                        ARITH_EQ; EQT_INTRO(SPEC `q:num` EXP_2)];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`; `V:B group`; `e:R->B->B`;
                     `f:int^2^2->B`] COHCARRIER_HECKE_SYM_TOP) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:R ring`; `N:num`;
        `group_carrier(unit_group(integer_mod_ring N))`; `(N:num) * q EXP 2`;
                     `group_carrier(unit_group(integer_mod_ring (N * q EXP
                       2)))`; `q EXP 2`; `q:num`; `q:num`;
                     `V:B group`; `e:R->B->B`; `f:int^2^2->B`]
        COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_T) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_CLAUSES; MULT_EQ_0; EXP_EQ_0;
                        ARITH_EQ; EQT_INTRO(SPEC `q:num` EXP_2)];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[]]) in
  let mc483_c123 =
    let tac d =
      MP_TAC(ISPECL [`r:R ring`; `N:num`;
        `group_carrier(unit_group(integer_mod_ring N))`;
                     `(N:num) * q EXP 2`;
                       `group_carrier(unit_group(integer_mod_ring (N * q EXP
                         2)))`; d;
                     `V:B group`; `e:R->B->B`; `f:int^2^2->B`]
        COHCARRIER_J_DEG_I_DEG_SELF) THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] in
    prove
   (`!(r:R ring) N q (V:B group) (e:R->B->B) (f:int^2^2->B).
       ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (V,e) /\
       f IN group_carrier(FST(cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (V,e)))
       ==> cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
             (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q
               EXP
               2))))
             1 (V,e)
             (cohcarrier_i_deg (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
               1 f) =
           SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (V,e))
             (ring_of_num r (q * (q + 1))) f /\
           cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
             (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q
               EXP
               2))))
             q (V,e)
             (cohcarrier_i_deg (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
               q f) =
           SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (V,e))
             (ring_of_num r (q * (q + 1))) f /\
           cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
             (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q
               EXP
               2))))
             (q EXP 2) (V,e)
             (cohcarrier_i_deg (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
               (q EXP 2) f) =
           SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (V,e))
             (ring_of_num r (q * (q + 1))) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((q:num) = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `q:num`] COHCARRIER_LEVEL_LE_TOP_SQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[COHCARRIER_PRE_H_FULL]
     (SPECL [`N:num`; `q:num`; `group_carrier(unit_group(integer_mod_ring N))`]
       COHCARRIER_INDEX_RANGE_IOTA_DEG_PRIME_SQ)) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL [tac `1:num`; tac `q:num`; tac `(q:num) EXP 2`]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(SPECL [`r:R ring`; `N:num`; `q:num`; `V:B group`;
                                     `e:R->B->B`; `f:int^2^2->B`] th))
   [mc483_c123; mc483_c4; mc483_c567; COHCARRIER_J_DEG_I_DEG_CORNER_PRIME_SQ]
     THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := cohcarrier_levels_saved_interface;;
type_invention_error := cohcarrier_levels_saved_tie;;
