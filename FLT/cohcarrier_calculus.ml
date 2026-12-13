(* ========================================================================= *)
(* The calculus of correspondences on the carrier H1 = Hom(Gamma_H(M),A):    *)
(* cohcarrier_cores M H k c A is the map of the correspondence (k,c) from    *)
(* Gamma_H(M) (group_transfer_pullback of Library/transfer.ml), and the      *)
(* theorems of that file read on it in the shapes in which the files of the  *)
(* carrier state finite index and homomorphisms:                             *)
(*                                                                           *)
(*   the composition law (COHCARRIER_CORES_COMPOSE, with the subgroup and    *)
(*   the map of the composite named: COHCARRIER_CORES_COMPOSE_GEN; a         *)
(*   homomorphism of the whole group before or after a correspondence:       *)
(*   COHCARRIER_CORES_WHOLE_COMPOSE, _ONTO_COMPOSE, _COMPOSE_WHOLE; j_deg    *)
(*   before a correspondence: COHCARRIER_J_DEG_COMPOSE) and                  *)
(*   COHCARRIER_CORES_EQ;                                                    *)
(*                                                                           *)
(*   the dictionary: i_deg and the raw diamonds are maps of correspondences  *)
(*   on the whole group (COHCARRIER_I_DEG_CORES,                             *)
(*   COHCARRIER_DIAMOND_RAW_CORES); T_l, j_deg and the lower operator are    *)
(*   such maps by FLT/cohlower.ml;                                           *)
(*                                                                           *)
(*   index identities (COHCARRIER_CORES_POW_INDEX, _POW_INDEX_GEN) and       *)
(*   Mackey's formula for a composite with several double cosets             *)
(*   (COHCARRIER_CORES_MACKEY);                                              *)
(*                                                                           *)
(*   the general lemmas on cosets and transfers that the files of the        *)
(*   carrier read, as corollaries of the theorems of Library/transfer.ml.    *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 25 theorems of this file are kept.  *)

needs "Library/transfer.ml";;
needs "FLT/cohlower.ml";;

let cohcarrier_calculus_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The carrier form: cohcarrier_cores is the map of a correspondence.        *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_CORES_TRANSFER_PULLBACK = prove
 (`!M (H:int->bool) h c (A:B group#(R->B->B)) (f:int^2^2->B).
        H subgroup_of unit_group(integer_mod_ring M)
        ==> cohcarrier_cores M H h c A f =
            group_transfer_pullback
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H)) h c (FST A) f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_cores; group_transfer_pullback] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; group_transfer; o_THM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP]);;

let COHCARRIER_CORES_COMPOSE = prove
 (`!r M (H:int->bool) M' (H':int->bool) k1 c1 k2 c2 (V:B group) (e:R->B->B)
   (f:int^2^2->B).
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        k1 subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H) /\
        FINITE {left_coset (subgroup_generated
                  (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M H)) x k1 |x|
                x IN cohcarrier_gamma_h M H} /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) k1,
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M' H')) c1 /\
        k2 subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M' H') /\
        FINITE {left_coset (subgroup_generated
                  (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M' H')) x k2 |x|
                x IN cohcarrier_gamma_h M' H'} /\
        (!y. y IN cohcarrier_gamma_h M' H'
             ==> ?x. x IN k1 /\
                     c1 x IN
                     left_coset (special_linear_group integer_ring) y k2) /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) k2,V)
         (f o c2)
        ==> cohcarrier_cores M H k1 c1 (V,e)
              (cohcarrier_cores M' H' k2 c2 (V,e) f) =
            cohcarrier_cores M H {x | x IN k1 /\ c1 x IN k2} (c2 o c1)
              (V,e) f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_CORES_TRANSFER_PULLBACK; FST] THEN
  MATCH_MP_TAC GROUP_TRANSFER_PULLBACK_COMPOSE THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `k1 SUBSET cohcarrier_gamma_h M H /\ k2 SUBSET cohcarrier_gamma_h M' H'`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))`; `k1:int^2^2->bool`]
     SUBGROUP_OF_IMP_SUBSET) THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M' (H':int->bool))`; `k2:int^2^2->bool`]
     SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; LEFT_COSET_SUBGROUP_GENERATED;
               SUBGROUP_GENERATED_IDEMPOT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LEFT_COSET_SUBGROUP_GENERATED]) THEN
  ASM_REWRITE_TAC[]);;

let COHCARRIER_CORES_EQ = prove
 (`!M (H:int->bool) k c c' (A:B group#(R->B->B)) (f:int^2^2->B).
        H subgroup_of unit_group(integer_mod_ring M) /\
        k subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H) /\
        (!x. x IN k ==> c x = c' x)
        ==> cohcarrier_cores M H k c A f = cohcarrier_cores M H k c' A f`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COHCARRIER_CORES_TRANSFER_PULLBACK] THEN
  MATCH_MP_TAC GROUP_TRANSFER_PULLBACK_EQ THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Elements of H1 are homomorphisms; the whole group as a correspondence.    *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_H1_IMP_HOMOMORPHISM = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H),V) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  REWRITE_TAC[IN_ELIM_THM; FST] THEN SIMP_TAC[]);;

let COHCARRIER_GAMMA_H_WHOLE = prove
 (`!M (H:int->bool).
        H subgroup_of unit_group(integer_mod_ring M)
        ==> cohcarrier_gamma_h M H subgroup_of
            subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h M H) /\
            FINITE {left_coset (subgroup_generated
                      (special_linear_group integer_ring)
                      (cohcarrier_gamma_h M H)) x (cohcarrier_gamma_h M H) |x|
                    x IN cohcarrier_gamma_h M H}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M (H:int->bool))` CARRIER_SUBGROUP_OF) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{cohcarrier_gamma_h M (H:int->bool)}` THEN
  REWRITE_TAC[FINITE_SING; SUBSET; FORALL_IN_GSPEC; IN_SING] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`; `x:int^2^2`]
   LEFT_COSET_CARRIER) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP]);;

let COHCARRIER_CORES_WHOLE = prove
 (`!r M (H:int->bool) c (V:B group) (e:R->B->B) (f:int^2^2->B).
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M H),V) (f o c)
        ==> cohcarrier_cores M H (cohcarrier_gamma_h M H) c (V,e) f =
            RESTRICTION (cohcarrier_gamma_h M H) (f o c)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_CORES_TRANSFER_PULLBACK; FST;
               group_transfer_pullback] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `g:int^2^2` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`; `V:B group`;
    `(f:int^2^2->B) o (c:int^2^2->int^2^2)`; `g:int^2^2`]
   GROUP_TRANSFER_WHOLE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The composition law with the subgroup and the map of the composite named: *)
(* the composite of the maps of (k1,c1) and (k2,c2) is the map of (k,c) as   *)
(* soon as k is the preimage of k2 in k1 and c agrees with c2 o c1 on k.     *)
(* Then the forms for a homomorphism on the whole group, before a            *)
(* correspondence and after one.                                             *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_CORES_COMPOSE_GEN = prove
 (`!r M (H:int->bool) M' (H':int->bool) k1 c1 k2 c2 k c (V:B group)
   (e:R->B->B) (f:int^2^2->B).
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        k1 subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H) /\
        FINITE {left_coset (subgroup_generated
                  (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M H)) x k1 |x|
                x IN cohcarrier_gamma_h M H} /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) k1,
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M' H')) c1 /\
        k2 subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M' H') /\
        FINITE {left_coset (subgroup_generated
                  (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M' H')) x k2 |x|
                x IN cohcarrier_gamma_h M' H'} /\
        (!y. y IN cohcarrier_gamma_h M' H'
             ==> ?x. x IN k1 /\
                     c1 x IN
                     left_coset (special_linear_group integer_ring) y k2) /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) k2,V)
         (f o c2) /\
        (!x. x IN k <=> x IN k1 /\ c1 x IN k2) /\
        (!x. x IN k ==> c x = c2 (c1 x))
        ==> cohcarrier_cores M H k1 c1 (V,e)
              (cohcarrier_cores M' H' k2 c2 (V,e) f) =
            cohcarrier_cores M H k c (V,e) f`,
  INTRO_TAC "!r M H M' H' k1 c1 k2 c2 k c V e f;
             H H' mod k1 fin1 c1 k2 fin2 meet hom k c" THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `M':num`; `H':int->bool`;
    `k1:int^2^2->bool`; `c1:int^2^2->int^2^2`; `k2:int^2^2->bool`;
    `c2:int^2^2->int^2^2`; `V:B group`; `e:R->B->B`; `f:int^2^2->B`]
   COHCARRIER_CORES_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{x | x IN k1 /\ (c1:int^2^2->int^2^2) x IN k2} = k`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    USE_THEN "k" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC COHCARRIER_CORES_EQ THEN
  REWRITE_TAC[o_THM] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  SUBGOAL_THEN
   `(k1:int^2^2->bool) subgroup_of special_linear_group integer_ring /\
    k1 SUBSET cohcarrier_gamma_h M H`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))`; `k1:int^2^2->bool`]
     SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET] THEN USE_THEN "k" (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[]] THEN
  MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
  EXISTS_TAC `k1:int^2^2->bool` THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (k1:int^2^2->bool)`;
    `subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M' (H':int->bool))`;
    `c1:int^2^2->int^2^2`; `k2:int^2^2->bool`]
   SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  USE_THEN "k" (fun th -> REWRITE_TAC[th]));;

let COHCARRIER_CORES_WHOLE_COMPOSE = prove
 (`!r M (H:int->bool) M' (H':int->bool) c1 k2 c2 k c (V:B group)
   (e:R->B->B) (f:int^2^2->B).
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M H),
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M' H')) c1 /\
        k2 subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M' H') /\
        FINITE {left_coset (subgroup_generated
                  (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M' H')) x k2 |x|
                x IN cohcarrier_gamma_h M' H'} /\
        (!y. y IN cohcarrier_gamma_h M' H'
             ==> ?x. x IN cohcarrier_gamma_h M H /\
                     c1 x IN
                     left_coset (special_linear_group integer_ring) y k2) /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) k2,V)
         (f o c2) /\
        (!x. x IN k <=> x IN cohcarrier_gamma_h M H /\ c1 x IN k2) /\
        (!x. x IN k ==> c x = c2 (c1 x))
        ==> cohcarrier_cores M H (cohcarrier_gamma_h M H) c1 (V,e)
              (cohcarrier_cores M' H' k2 c2 (V,e) f) =
            cohcarrier_cores M H k c (V,e) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_CORES_COMPOSE_GEN THEN
  EXISTS_TAC `r:R ring` THEN ASM_SIMP_TAC[COHCARRIER_GAMMA_H_WHOLE]);;

let COHCARRIER_CORES_COMPOSE_WHOLE = prove
 (`!r M (H:int->bool) M' (H':int->bool) k1 c1 c2 c (V:B group) (e:R->B->B)
   (f:int^2^2->B).
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        k1 subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H) /\
        FINITE {left_coset (subgroup_generated
                  (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M H)) x k1 |x|
                x IN cohcarrier_gamma_h M H} /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) k1,
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M' H')) c1 /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M' H'),V) (f o c2) /\
        (!x. x IN k1 ==> c x = c2 (c1 x))
        ==> cohcarrier_cores M H k1 c1 (V,e)
              (cohcarrier_cores M' H' (cohcarrier_gamma_h M' H') c2 (V,e) f) =
            cohcarrier_cores M H k1 c (V,e) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(k1:int^2^2->bool) subgroup_of special_linear_group integer_ring /\
    cohcarrier_gamma_h M' H' subgroup_of special_linear_group integer_ring`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV;
                  COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN k1 ==> (c1:int^2^2->int^2^2) x IN cohcarrier_gamma_h M' H'`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated (special_linear_group integer_ring) k1,
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M' H')) (c1:int^2^2->int^2^2)` THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC COHCARRIER_CORES_COMPOSE_GEN THEN EXISTS_TAC `r:R ring` THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_WHOLE] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    EXISTS_TAC `group_id (special_linear_group integer_ring):int^2^2` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `left_coset (special_linear_group integer_ring) y
        (cohcarrier_gamma_h M' H') = cohcarrier_gamma_h M' H'`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[LEFT_COSET_EQ_SUBGROUP; SUBGROUP_OF_IMP_SUBSET; SUBSET];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[subgroup_of]];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The composition law for a homomorphism of the whole group that is onto:   *)
(* nothing is asked of the cosets of k2.                                     *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_CORES_ONTO_COMPOSE = prove
 (`!r M (H:int->bool) M' (H':int->bool) c1 k2 c2 k c (V:B group)
   (e:R->B->B) (f:int^2^2->B).
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M H),
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M' H')) c1 /\
        (!y. y IN cohcarrier_gamma_h M' H'
             ==> ?x. x IN cohcarrier_gamma_h M H /\ c1 x = y) /\
        k2 subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M' H') /\
        FINITE {left_coset (subgroup_generated
                  (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M' H')) x k2 |x|
                x IN cohcarrier_gamma_h M' H'} /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) k2,V)
         (f o c2) /\
        (!x. x IN k <=> x IN cohcarrier_gamma_h M H /\ c1 x IN k2) /\
        (!x. x IN k ==> c x = c2 (c1 x))
        ==> cohcarrier_cores M H (cohcarrier_gamma_h M H) c1 (V,e)
              (cohcarrier_cores M' H' k2 c2 (V,e) f) =
            cohcarrier_cores M H k c (V,e) f`,
  INTRO_TAC "!r M H M' H' c1 k2 c2 k c V e f;
             H H' mod c1 onto k2 fin hom k c" THEN
  MATCH_MP_TAC COHCARRIER_CORES_WHOLE_COMPOSE THEN EXISTS_TAC `r:R ring` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "onto" (MP_TAC o SPEC `y:int^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:int^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_LEFT_COSET_SELF THEN
  ASM_MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV;
                COHCARRIER_GAMMA_H_SUBGROUP; SUBGROUP_OF_IMP_SUBSET;
                SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The level map j_deg before a correspondence (k2,c2) from Gamma_H'(M'):    *)
(* conj_upper d maps the range of conj_lower d onto Gamma_H'(M'), so nothing *)
(* is asked of the cosets of k2.                                             *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_COMPOSE = prove
 (`!r M (H:int->bool) M' (H':int->bool) d k2 c2 k c (V:B group)
   (e:R->B->B) (f:int^2^2->B).
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        k2 subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M' H') /\
        FINITE {left_coset (subgroup_generated
                  (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M' H')) x k2 |x|
                x IN cohcarrier_gamma_h M' H'} /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) k2,V)
         (f o c2) /\
        (!x. x IN k <=>
             x IN IMAGE (cohcarrier_conj_lower d)
                        (cohcarrier_gamma_h M' H') /\
             cohcarrier_conj_upper d x IN k2) /\
        (!x. x IN k ==> c x = c2 (cohcarrier_conj_upper d x))
        ==> cohcarrier_j_deg M H M' H' d (V,e)
              (cohcarrier_cores M' H' k2 c2 (V,e) f) =
            cohcarrier_cores M H k c (V,e) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COHCARRIER_J_DEG_CORES] THEN
  MATCH_MP_TAC COHCARRIER_CORES_COMPOSE_GEN THEN EXISTS_TAC `r:R ring` THEN
  ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX;
               COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  EXISTS_TAC `cohcarrier_conj_lower d y` THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  SUBGOAL_THEN `cohcarrier_conj_upper d (cohcarrier_conj_lower d y) = y`
  SUBST1_TAC THENL
   [ASM_MESON_TAC[COHCARRIER_CONJ_UPPER_CONJ_LOWER;
                  COHCARRIER_LEVEL_LE_DVD_ENTRY];
    MATCH_MP_TAC IN_LEFT_COSET_SELF THEN
    ASM_MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV;
                  COHCARRIER_GAMMA_H_SUBGROUP; SUBGROUP_OF_IMP_SUBSET;
                  SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation by an element s of Gamma_0(M) is an endomorphism of           *)
(* Gamma_H(M), and it is onto.                                               *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_GAMMA_H_CONJUGATION_HOMOMORPHISM = prove
 (`!N (H:int->bool) s.
     H subgroup_of unit_group(integer_mod_ring N) /\
     s IN congruence_subgroup_0 N
     ==> group_homomorphism
          (subgroup_generated (special_linear_group integer_ring)
                              (cohcarrier_gamma_h N H),
           subgroup_generated (special_linear_group integer_ring)
                              (cohcarrier_gamma_h N H))
          (group_conjugation (special_linear_group integer_ring) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 N` THEN
    SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation] THEN
    ASM_MESON_TAC[COHCARRIER_GAMMA_H_NORMAL]]);;

let COHCARRIER_GAMMA_H_CONJUGATION_ONTO = prove
 (`!M (H:int->bool) s y.
        s IN congruence_subgroup_0 M /\ y IN cohcarrier_gamma_h M H
        ==> ?x. x IN cohcarrier_gamma_h M H /\
                group_conjugation (special_linear_group integer_ring) s x = y`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `group_conjugation (special_linear_group integer_ring)
      (group_inv (special_linear_group integer_ring) s) (y:int^2^2)` THEN
  MP_TAC(SPEC `M:num` CONGRUENCE_SUBGROUP_0) THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[COHCARRIER_GAMMA_H_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION_RINV] THEN
  MP_TAC(ISPECL
   [`M:num`; `H:int->bool`;
    `group_inv (special_linear_group integer_ring) (s:int^2^2)`;
    `y:int^2^2`] COHCARRIER_GAMMA_H_NORMAL) THEN
  ASM_SIMP_TAC[group_conjugation]);;

(* ------------------------------------------------------------------------- *)
(* The dictionary: the level map i_deg and the raw diamonds are the maps of  *)
(* correspondences on the whole group.                                       *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_I_DEG_CORES = prove
 (`!r M M' (H:int->bool) (H':int->bool) d (V:B group) (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M' H'),V)
             (f o cohcarrier_conj_lower d) /\
            cohcarrier_i_deg M' H' d f =
            cohcarrier_cores M' H' (cohcarrier_gamma_h M' H')
              (cohcarrier_conj_lower d) (V,e) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M (H:int->bool))` THEN
    ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_HOMOMORPHISM] THEN
    MATCH_MP_TAC COHCARRIER_H1_IMP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `e:R->B->B`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REWRITE_TAC[cohcarrier_i_deg] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC COHCARRIER_CORES_WHOLE THEN EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[]]);;

let COHCARRIER_DIAMOND_RAW_CORES = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) s f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        s IN congruence_subgroup_0 M /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H),V)
             (f o group_conjugation (special_linear_group integer_ring) s) /\
            cohcarrier_diamond_raw M H s f =
            cohcarrier_cores M H (cohcarrier_gamma_h M H)
              (group_conjugation (special_linear_group integer_ring) s)
              (V,e) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M (H:int->bool))` THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_CONJUGATION_HOMOMORPHISM] THEN
    MATCH_MP_TAC COHCARRIER_H1_IMP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `e:R->B->B`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; `M:num`; `H:int->bool`;
      `group_conjugation (special_linear_group integer_ring) (s:int^2^2)`;
      `V:B group`; `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_CORES_WHOLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[cohcarrier_diamond_raw; RESTRICTION_EXTENSION; o_THM;
                group_conjugation]]);;

(* ------------------------------------------------------------------------- *)
(* Index identities: if f o c agrees on k with a homomorphism f' of the      *)
(* whole group Gamma_H(M), the map of (k,c) sends f to the multiple of f' by *)
(* the index of k; more generally, for k inside l and f o c = f' o c' on k   *)
(* with f' o c' a homomorphism of l, to the multiple by the index of k in l  *)
(* of the image of f' under the map of (l,c').                               *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_CORES_POW_INDEX = prove
 (`!r M (H:int->bool) k c (V:B group) (e:R->B->B) (f:int^2^2->B) f'.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        k subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H) /\
        FINITE {left_coset (subgroup_generated
                  (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M H)) x k |x|
                x IN cohcarrier_gamma_h M H} /\
        f' IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
        (!x. x IN k ==> f(c x) = f' x)
        ==> cohcarrier_cores M H k c (V,e) f =
            SND(cohcarrier_h1 M H (V,e))
             (ring_of_num r
               (CARD {left_coset (subgroup_generated
                        (special_linear_group integer_ring)
                        (cohcarrier_gamma_h M H)) x k |x|
                      x IN cohcarrier_gamma_h M H}))
             f'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M H)) = cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H),V) (f':int^2^2->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f':int^2^2->B) IN
      group_carrier(FST(cohcarrier_h1 M H (V,e:R->B->B)))` THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    REWRITE_TAC[IN_ELIM_THM; FST] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_CORES_TRANSFER_PULLBACK; FST;
               COHCARRIER_H1_OPS] THEN
  ASM_REWRITE_TAC[group_transfer_pullback; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_transfer
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H)) k V (f':int^2^2->B) g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_TRANSFER_EQ THEN ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `k:int^2^2->bool`; `V:B group`; `f':int^2^2->B`; `g:int^2^2`]
   GROUP_TRANSFER_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(MATCH_MP MODULE_OF_NUM_SMUL
    (ASSUME `module (r:R ring) (V:B group,e:R->B->B)`)) THEN
  UNDISCH_TAC
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H),V) (f':int^2^2->B)` THEN
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let COHCARRIER_CORES_POW_INDEX_GEN = prove
 (`!r M (H:int->bool) k l c c' (V:B group) (e:R->B->B) (f:int^2^2->B)
    (f':int^2^2->B).
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        k subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H) /\
        l subgroup_of
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H) /\
        k SUBSET l /\
        FINITE {left_coset (subgroup_generated
                  (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M H)) x l |x|
                x IN cohcarrier_gamma_h M H} /\
        FINITE {left_coset (subgroup_generated
                  (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M H)) x k |x| x IN l} /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) l,V)
         (f' o c') /\
        (!x. x IN k ==> f(c x) = f'(c' x))
        ==> cohcarrier_cores M H k c (V,e) f =
            SND(cohcarrier_h1 M H (V,e))
             (ring_of_num r
               (CARD {left_coset (subgroup_generated
                        (special_linear_group integer_ring)
                        (cohcarrier_gamma_h M H)) x k |x| x IN l}))
             (cohcarrier_cores M H l c' (V,e) f')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M H)) = cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(l:int^2^2->bool) SUBSET cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))`; `l:int^2^2->bool`]
     SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_CORES_TRANSFER_PULLBACK; FST;
               COHCARRIER_H1_OPS] THEN
  ASM_REWRITE_TAC[group_transfer_pullback; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  TRANS_TAC EQ_TRANS
   `group_transfer
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H)) k V
     ((f':int^2^2->B) o (c':int^2^2->int^2^2)) g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_TRANSFER_EQ THEN ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `k:int^2^2->bool`; `l:int^2^2->bool`; `V:B group`;
    `(f':int^2^2->B) o (c':int^2^2->int^2^2)`; `g:int^2^2`]
   GROUP_TRANSFER_RESTRICTION_GEN) THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(MATCH_MP MODULE_OF_NUM_SMUL
    (ASSUME `module (r:R ring) (V:B group,e:R->B->B)`)) THEN
  REWRITE_TAC[group_transfer; GROUP_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The general lemmas on cosets and transfers that the files of the carrier  *)
(* read, as corollaries of the theorems of Library/transfer.ml.              *)
(* ------------------------------------------------------------------------- *)

let LEFT_COSETS_REPRESENTATIVE = prove
 (`!(G:K group) h X.
        h subgroup_of G /\ X IN {left_coset G x h |x| x IN group_carrier G}
        ==> (@y. y IN X) IN X /\ (@y. y IN X) IN group_carrier G /\
            left_coset G (@y. y IN X) h = X`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  SIMP_TAC[LEFT_COSET_REPRESENTATIVE]);;

let LEFT_COSET_OF_MEMBER = prove
 (`!(G:K group) h x y.
        h subgroup_of G /\ x IN group_carrier G /\ y IN left_coset G x h
        ==> y IN group_carrier G /\ left_coset G y h = left_coset G x h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `x:K`] LEFT_COSET) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `y:K`; `x:K`] LEFT_COSETS_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SET_RULE `~DISJOINT (s:K->bool) t <=> ?z. z IN s /\ z IN t`] THEN
  EXISTS_TAC `y:K` THEN ASM_SIMP_TAC[IN_LEFT_COSET_SELF]);;

let GROUP_TRANSFER_SUM_OF_HOMOMORPHISM_POW_INDEX = prove
 (`!(G:K group) h (A:B group) f g.
        h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        abelian_group A /\ group_homomorphism(G,A) f /\ g IN group_carrier G
        ==> group_sum A {left_coset G x h |x| x IN group_carrier G}
              (\X. f(group_transfer_element G g X)) =
            group_pow A (f g)
              (CARD {left_coset G x h |x| x IN group_carrier G})`,
  REWRITE_TAC[GSYM group_transfer; GROUP_TRANSFER_RESTRICTION]);;

let COHCARRIER_TRANSFER_TRANSITIVE = prove
 (`!(G:A group) K L (C:B group) (f:A->B) g.
        K subgroup_of G /\ L subgroup_of G /\ K SUBSET L /\
        FINITE {left_coset G x K |x| x IN group_carrier G} /\
        FINITE {left_coset G x L |x| x IN group_carrier G} /\
        FINITE {left_coset (subgroup_generated G L) x K |x|
                x IN group_carrier(subgroup_generated G L)} /\
        abelian_group C /\ group_homomorphism (subgroup_generated G K,C) f /\
        g IN group_carrier G
        ==> group_transfer G K C f g =
            group_transfer G L C
              (group_transfer (subgroup_generated G L) K C f) g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `K:A->bool`; `L:A->bool`; `C:B group`;
                 `f:A->B`; `g:A`] GROUP_TRANSFER_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC
     `FINITE {left_coset G x (K:A->bool) |x|
              x IN group_carrier(subgroup_generated G L)}` THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    SIMP_TAC[]]);;

let GROUP_TRANSFER_SUM_NATURAL = prove
 (`!(G':K group) (G:L group) (jm:K->L) (k:L->bool) (A:B group) f g'.
        group_homomorphism(G',G) jm /\ k subgroup_of G /\
        FINITE {left_coset G x k |x| x IN group_carrier G} /\
        CARD {left_coset G' x {y | y IN group_carrier G' /\ jm y IN k} |x|
              x IN group_carrier G'} =
        CARD {left_coset G x k |x| x IN group_carrier G} /\
        abelian_group A /\ group_homomorphism(subgroup_generated G k,A) f /\
        g' IN group_carrier G'
        ==> group_sum A {left_coset G x k |x| x IN group_carrier G}
              (\X. f(group_transfer_element G (jm g') X)) =
            group_sum A
              {left_coset G' x {y | y IN group_carrier G' /\ jm y IN k} |x|
               x IN group_carrier G'}
              (\X. f(jm(group_transfer_element G' g' X)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G':K group`; `G:L group`; `jm:K->L`; `k:L->bool`]
    GROUP_HOMOMORPHISM_MEETS_COSETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G':K group`; `G:L group`; `jm:K->L`; `k:L->bool`;
                 `A:B group`; `f:L->B`; `g':K`] GROUP_TRANSFER_NATURAL) THEN
  ASM_REWRITE_TAC[group_transfer; o_THM] THEN SIMP_TAC[]);;

let GROUP_TRANSFER_SUM_CONJUGATE = prove
 (`!(G:K group) h k (A:B group) f c g.
        h subgroup_of G /\ k subgroup_of G /\ c IN group_carrier G /\
        (!x. x IN group_carrier G
             ==> (x IN h <=>
                  group_mul G c (group_mul G x (group_inv G c)) IN k)) /\
        FINITE {left_coset G x k |x| x IN group_carrier G} /\
        abelian_group A /\ group_homomorphism(subgroup_generated G k,A) f /\
        g IN group_carrier G
        ==> group_sum A {left_coset G x h |x| x IN group_carrier G}
              (\X. f(group_mul G c
                      (group_mul G (group_transfer_element G g X)
                                   (group_inv G c)))) =
            group_sum A {left_coset G x k |x| x IN group_carrier G}
              (\Y. f(group_transfer_element G g Y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `k:K->bool`; `A:B group`; `f:K->B`;
                 `group_inv G (c:K)`; `g:K`] GROUP_TRANSFER_CONJUGATE) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV; group_transfer] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\
         group_mul G c (group_mul G x (group_inv G c)) IN k} = (h:K->bool)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check
     (fun th -> concl th = `(h:K->bool) subgroup_of G`)) THEN
    REWRITE_TAC[SUBSET; EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[]]);;

let GROUP_TRANSFER_SUM_SECTION = prove
 (`!(G:K group) h (A:B group) f s g.
        h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        abelian_group A /\ group_homomorphism(subgroup_generated G h,A) f /\
        g IN group_carrier G /\
        (!X. X IN {left_coset G x h |x| x IN group_carrier G} ==> s X IN X)
        ==> group_sum A {left_coset G x h |x| x IN group_carrier G}
              (\X. f(group_mul G (group_inv G (s(left_coset G g X)))
                                 (group_mul G g (s X)))) =
            group_sum A {left_coset G x h |x| x IN group_carrier G}
              (\X. f(group_transfer_element G g X))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[GSYM group_transfer] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ABBREV_TAC `t = {left_coset G x (h:K->bool) |x| x IN group_carrier G}` THEN
  SUBGOAL_THEN
   `!X:K->bool.
        X IN t
        ==> (s X:K) IN group_carrier G /\ left_coset G (s X) h = X /\
            left_coset G g X IN t /\
            left_coset G (group_mul G g (s X)) h = left_coset G g X`
  (LABEL_TAC "X") THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:(K->bool)->K)(left_coset G x h) IN left_coset G x h`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `x:K`;
                   `(s:(K->bool)->K)(left_coset G x h)`]
      LEFT_COSET_OF_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM LEFT_COSET_LEFT_COSET] THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `group_mul G g (x:K)` THEN
    ASM_SIMP_TAC[GROUP_MUL; LEFT_COSET_LEFT_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `h:K->bool`; `A:B group`; `f:K->B`; `g:K`;
    `t:(K->bool)->bool`; `s:(K->bool)->K`; `left_coset (G:K group) g`]
   GROUP_TRANSFER_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    USE_THEN "X" (MP_TAC o SPEC `X:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "X" (MP_TAC o SPEC `left_coset G (g:K) X`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:K group`; `h:K->bool`; `(s:(K->bool)->K)(left_coset G g X)`;
      `group_mul G g ((s:(K->bool)->K) X)`] LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`X:K->bool`; `Y:K->bool`] THEN STRIP_TAC THEN
    USE_THEN "X" (MP_TAC o SPEC `X:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "X" (MP_TAC o SPEC `Y:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`G:K group`; `h:K->bool`; `(s:(K->bool)->K) X`;
      `(s:(K->bool)->K) Y`] LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    EXISTS_TAC `left_coset G (x:K) h` THEN
    SUBGOAL_THEN `left_coset G (x:K) h IN t` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "X" (MP_TAC o SPEC `left_coset G (x:K) h`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:K group`; `h:K->bool`; `(s:(K->bool)->K)(left_coset G x h)`;
      `x:K`] LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := cohcarrier_calculus_saved_interface;;
