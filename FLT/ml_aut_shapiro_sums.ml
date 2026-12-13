(* ========================================================================= *)
(* Modularity lifting, the automorphic side: SUMS OVER ORBITS AND THE MAPS j *)
(* OF A SQUARE LEVEL. (xs,a,x0) a torus set of a modulus m prime to N, f a   *)
(* crossed homomorphism of Gamma_0(N) with values in the functions k[xs],    *)
(* and z = (y |-> f (conj_lower m y) x0) its image, a homomorphism of        *)
(* Gamma_0(N m^2) (Shapiro's lemma). The three maps j of mlrsq_down are      *)
(*                                                                           *)
(*   MLSHR_JDEG_SUM         j_m z     = (g |-> the sum of f(g) over xs)      *)
(*   MLSHR_JDEG_UPPER_SUM   j_(m^2) z = j_m, from the level N m, of          *)
(*                          (y |-> the sum of f(y) over the upper orbit)     *)
(*   MLSHR_JDEG_LOWER_SUM   j_1 z     = j_1, from the level N m, of          *)
(*                          (y |-> the sum of f(conj_lower m y) over the     *)
(*                          lower orbit)                                     *)
(*                                                                           *)
(* with mlshr_upper_orbit m a x0, mlshr_lower_orbit m a x0 the orbits of the *)
(* base point under the upper and the lower triangular matrices of GL2(Z/m)  *)
(* (MLSHR_UPPER_ORBIT, MLSHR_LOWER_ORBIT: they are the orbits of Gamma_0(N   *)
(* m) and of its conjugate conj_lower m (Gamma_0(N m))).                     *)
(*                                                                           *)
(* They rest on the sum over an orbit as a transfer (section 8 of the file   *)
(* FLT/ml_aut_shapiro_recipes.ml, whose sections this file continues)        *)
(* and on a general lemma (section 9):                                       *)
(*   MLSHR_ORBIT_SUM_TRANSFER_TOWER   the transfer in two steps through a    *)
(*        subgroup that acts through a homomorphism                          *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load (the first   *)
(* file of the pair as in a fresh load of its own, the others under the      *)
(* numeral priorities of theirs).                                            *)
let ml_aut_shapiro_sums_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro_recipes.ml";;
type_invention_error := false;;
needs "Library/transfer.ml";;
needs "FLT/cohcarrier_calculus.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ordinarypoints.ml";;
type_invention_error := false;;
needs "FLT/cohrungp.ml";;
needs "FLT/cohcarrier_base.ml";;
needs "FLT/cohcarrier_matrices.ml";;
type_invention_error := true;;

let ml_aut_shapiro_sums_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 9. THE TRANSFER IN TWO STEPS. Subgroups hk inside hl of G; a homomorphism *)
(* c of hl into a group G1 that acts on a finite set xs; hk = the elements   *)
(* of hl whose image fixes x0; f with the pointwise rule of a crossed        *)
(* homomorphism of G1. Then the transfer from hk to G of s |-> f(c s)(x0) is *)
(* the transfer from hl to G of t |-> the sum of f(c t) over the orbit of x0 *)
(* under c(hl): the transfer is transitive, and the inner transfer is the    *)
(* sum over the orbit by the lemma of section 8 for hl acting through c.     *)
(* ========================================================================= *)

let MLSHR_ORBIT_SUM_TRANSFER_TOWER = prove
 (`!(k:A ring) (G:K group) (hk:K->bool) (hl:K->bool) (G1:L group) (c:K->L)
    (xs:P->bool) (a:L->P->P) (x0:P) (f:L->P->A).
      hk subgroup_of G /\ hl subgroup_of G /\ hk SUBSET hl /\
      FINITE {left_coset G x hk | x | x IN group_carrier G} /\
      FINITE {left_coset G x hl | x | x IN group_carrier G} /\
      group_homomorphism (subgroup_generated G hl,G1) c /\
      FINITE xs /\ group_action G1 xs a /\ x0 IN xs /\
      (!t. t IN hl ==> (a (c t) x0 = x0 <=> t IN hk)) /\
      (!s y. s IN group_carrier G1 /\ y IN xs ==> f s y IN ring_carrier k) /\
      (!s t y. s IN group_carrier G1 /\ t IN group_carrier G1 /\ y IN xs
               ==> f (group_mul G1 s t) y =
                   ring_add k (f s y) (f t (a (group_inv G1 s) y)))
      ==> !g. g IN group_carrier G
              ==> group_sum (FST(ring_module k))
                    {left_coset G x hk | x | x IN group_carrier G}
                    (\X. f (c (group_transfer_element G g X)) x0) =
                  group_sum (FST(ring_module k))
                    {left_coset G x hl | x | x IN group_carrier G}
                    (\X. ring_sum k {a (c t) x0 | t IN hl}
                           (f (c (group_transfer_element G g X))))`,
  let act_tac =
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_action])
  in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "chom")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "stab")
       (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "coc")))))))))))) THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G (hl:K->bool)) = hl`
  (LABEL_TAC "carl") THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. t IN hl ==> (c:K->L) t IN group_carrier G1) /\
    c (group_id G) = group_id G1 /\
    (!t. t IN hl ==> c (group_inv G t) = group_inv G1 (c t)) /\
    (!t t'. t IN hl /\ t' IN hl
            ==> c (group_mul G t t') = group_mul G1 (c t) (c t'))`
  (CONJUNCTS_THEN2 (LABEL_TAC "cin") (CONJUNCTS_THEN2 (LABEL_TAC "cid")
    (CONJUNCTS_THEN2 (LABEL_TAC "cinv") (LABEL_TAC "cmul")))) THENL
   [REMOVE_THEN "chom" MP_TAC THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                    CONJUNCT2 SUBGROUP_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t:K. t IN hl ==> t IN group_carrier G) /\ group_id G IN hl /\
    (!t. t IN hl ==> group_inv G t IN hl) /\
    (!t t'. t IN hl /\ t' IN hl ==> group_mul G t t' IN hl)`
  (CONJUNCTS_THEN2 (LABEL_TAC "lg") (CONJUNCTS_THEN2 (LABEL_TAC "lid")
    (CONJUNCTS_THEN2 (LABEL_TAC "linv") (LABEL_TAC "lmul")))) THENL
   [UNDISCH_TAC `(hl:K->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* The orbit ys of x0 under c(hl), with the action of hl through c.        *)
  ABBREV_TAC `ys = {(a:L->P->P) ((c:K->L) t) x0 | t IN hl}` THEN
  SUBGOAL_THEN
   `!y. y IN ys <=> ?t. t IN hl /\ y = (a:L->P->P) ((c:K->L) t) x0`
  (LABEL_TAC "ysin") THENL
   [EXPAND_TAC "ys" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:P. y IN ys ==> y IN xs` (LABEL_TAC "ysxs") THENL
   [USE_THEN "ysin" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN act_tac THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ys:P->bool) /\ x0 IN ys` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `xs:P->bool` THEN
      ASM_REWRITE_TAC[SUBSET];
      USE_THEN "ysin" (fun th -> REWRITE_TAC[th]) THEN
      EXISTS_TAC `group_id G:K` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_action]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (subgroup_generated G (hl:K->bool)) (ys:P->bool)
                 (\t y. (a:L->P->P) ((c:K->L) t) y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_action; CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "carl" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`t:K`; `y:P`] THEN
      USE_THEN "ysin" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `t':K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      EXISTS_TAC `group_mul G (t:K) t'` THEN
      MP_TAC(ISPECL [`G1:L group`; `xs:P->bool`; `a:L->P->P`;
                     `(c:K->L) t`; `(c:K->L) t'`; `x0:P`]
        GROUP_ACTION_MUL) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `y:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_action]) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`t:K`; `t':K`; `y:P`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_ACTION_MUL THEN EXISTS_TAC `xs:P->bool` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* The lemma of section 8 for hl, ys and t |-> f (c t).                    *)
  MP_TAC(ISPECL
   [`k:A ring`; `subgroup_generated G (hl:K->bool)`; `ys:P->bool`;
    `\t y. (a:L->P->P) ((c:K->L) t) y`; `x0:P`;
    `\t. (f:L->P->A) ((c:K->L) t)`] MLSHR_ORBIT_SUM_TRANSFER_POINTWISE) THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL
   [USE_THEN "carl" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:P` THEN
      USE_THEN "ysin" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "fin" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`s:K`; `t:K`; `y:P`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN USE_THEN "coc" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{t | t IN group_carrier (subgroup_generated G hl) /\
         (a:L->P->P) ((c:K->L) t) x0 = x0} = hk`
  SUBST1_TAC THENL
   [USE_THEN "carl" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `t:K` THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `(t:K) IN hl` ASSUME_TAC THENL
       [UNDISCH_TAC `(hk:K->bool) SUBSET hl` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "orb")) THEN
  (* The transfer from hk to G through hl.                                   *)
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `abelian_group(FST(ring_module (k:A ring)))` ASSUME_TAC THENL
   [REWRITE_TAC[ring_module; FST; ABELIAN_RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated G (hk:K->bool),FST(ring_module (k:A ring)))
     (\s. (f:L->P->A) ((c:K->L) s) x0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
    SUBGOAL_THEN
     `!s:K. s IN hk ==> s IN hl /\ (a:L->P->P) ((c:K->L) s) x0 = x0`
    (LABEL_TAC "kfix") THENL
     [X_GEN_TAC `s:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(s:K) IN hl` ASSUME_TAC THENL
       [UNDISCH_TAC `(hk:K->bool) SUBSET hl` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:K` THEN DISCH_TAC THEN USE_THEN "fin" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`s:K`; `t:K`] THEN STRIP_TAC THEN
      USE_THEN "kfix" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(s:K) IN hk`)) THEN
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:K) IN hk`))) THEN
      SUBGOAL_THEN `(a:L->P->P) (group_inv G1 ((c:K->L) s)) x0 = x0`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`G1:L group`; `xs:P->bool`; `a:L->P->P`;
                       `(c:K->L) s`; `x0:P`] GROUP_ACTION_LINV) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `hk:K->bool`; `hl:K->bool`; `FST(ring_module (k:A ring))`;
    `\s. (f:L->P->A) ((c:K->L) s) x0`; `g:K`]
   COHCARRIER_TRANSFER_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_transfer] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:K group`; `hl:K->bool`; `g:K`; `X:K->bool`]
    GROUP_TRANSFER_ELEMENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS) THEN
  CONV_TAC SYM_CONV THEN USE_THEN "orb" MATCH_MP_TAC THEN
  USE_THEN "carl" (fun th -> ASM_REWRITE_TAC[th]));;

(* ========================================================================= *)
(* 10. THE TWO BOREL ORBITS OF THE BASE POINT OF A TORUS SET are the orbits  *)
(* of Gamma_0(N m) and of its conjugate conj_lower m (Gamma_0(N m)) (the     *)
(* matrices of Gamma_0(N) with upper right entry divisible by m): if g in    *)
(* Gamma_0(N) carries x0 to s x0 with s triangular, then g = s t modulo m    *)
(* with t diagonal (t fixes x0), so that g is triangular modulo m.           *)
(* ========================================================================= *)

(* The orbits of the base point of a torus set under the upper and the lower *)
(* triangular matrices.                                                      *)
let mlshr_upper_orbit = new_definition
 `mlshr_upper_orbit m (a:int^2^2->P->P) (x0:P) =
        {a s x0 | s |
         s IN group_carrier(general_linear_group (integer_mod_ring m)) /\
         s$2$1 = ring_0 (integer_mod_ring m)}`;;

let mlshr_lower_orbit = new_definition
 `mlshr_lower_orbit m (a:int^2^2->P->P) (x0:P) =
        {a s x0 | s |
         s IN group_carrier(general_linear_group (integer_mod_ring m)) /\
         s$1$2 = ring_0 (integer_mod_ring m)}`;;

(* The upper right entry of the reduction (the companion of MLSHAP_RED_21).  *)
let MLSHR_RED_12 = prove
 (`!q (gg:int^2^2).
        (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg:int^2^2)$1$2 =
        ring_0 (integer_mod_ring q) <=>
        &q divides gg$1$2`,
  SIMP_TAC[ring_matrix_map; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[RING_OF_INT_EQ_0; INTEGER_MOD_RING_CHAR]);;

(* The off-diagonal entries of a product of two matrices.                    *)
let MLSHR_MAT2_MUL_OFFDIAGONAL = prove
 (`!(r:A ring) (s:A^2^2) (t:A^2^2).
        ring_matrix r s /\ ring_matrix r t
        ==> (ring_matrix_mul r s t)$2$1 =
            ring_add r (ring_mul r (s$2$1) (t$1$1))
                       (ring_mul r (s$2$2) (t$2$1)) /\
            (ring_matrix_mul r s t)$1$2 =
            ring_add r (ring_mul r (s$1$1) (t$1$2))
                       (ring_mul r (s$1$2) (t$2$2))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT]);;

(* A triangular matrix times a matrix that fixes the base point of a torus   *)
(* set is triangular.                                                        *)
let MLSHR_TORUS_TRIANGULAR = prove
 (`!m (xs:P->bool) (a:int^2^2->P->P) x0 s g.
        mgs_torus_set m xs a x0 /\
        s IN group_carrier(general_linear_group (integer_mod_ring m)) /\
        g IN group_carrier(general_linear_group (integer_mod_ring m)) /\
        a g x0 = a s x0
        ==> (s$2$1 = ring_0 (integer_mod_ring m)
             ==> g$2$1 = ring_0 (integer_mod_ring m)) /\
            (s$1$2 = ring_0 (integer_mod_ring m)
             ==> g$1$2 = ring_0 (integer_mod_ring m))`,
  let expand_t =
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `t:int^2^2`)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_torus_set] THEN STRIP_TAC THEN
  ABBREV_TAC
   `t = group_mul (general_linear_group (integer_mod_ring m))
          (group_inv (general_linear_group (integer_mod_ring m)) s)
          (g:int^2^2)` THEN
  SUBGOAL_THEN
   `(t:int^2^2) IN group_carrier(general_linear_group (integer_mod_ring m)) /\
    g = group_mul (general_linear_group (integer_mod_ring m)) s t`
  STRIP_ASSUME_TAC THENL
   [expand_t THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:int^2^2->P->P) t x0 = x0` MP_TAC THENL
   [expand_t THEN
    MP_TAC(ISPECL
     [`general_linear_group (integer_mod_ring m):(int^2^2)group`;
      `xs:P->bool`; `a:int^2^2->P->P`;
      `group_inv (general_linear_group (integer_mod_ring m)) (s:int^2^2)`;
      `g:int^2^2`; `x0:P`] GROUP_ACTION_MUL) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_ACTION_LINV THEN EXISTS_TAC `xs:P->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring m) (s:int^2^2) /\
    ring_matrix (integer_mod_ring m) (t:int^2^2)`
  MP_TAC THENL
   [UNDISCH_TAC
     `(t:int^2^2) IN group_carrier(general_linear_group (integer_mod_ring m))`
    THEN UNDISCH_TAC
     `(s:int^2^2) IN group_carrier(general_linear_group (integer_mod_ring m))`
    THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2] th)
    THEN MP_TAC(MATCH_MP MLSHR_MAT2_MUL_OFFDIAGONAL th)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `g:int^2^2`)) THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_0]);;

(* Gamma_0(N) is transitive on a torus set of a modulus prime to N.          *)
let MLSHR_TORUS_GAMMA_TRANSITIVE = prove
 (`!N m (xs:P->bool) (a:int^2^2->P->P) x0.
        ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ mgs_torus_set m xs a x0
        ==> !y. y IN xs
                ==> ?g. g IN
                        group_carrier(special_linear_group integer_ring) /\
                        &N divides g$2$1 /\
                        a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                             g) x0 = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHP_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `m:num`;
    `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `integer_ring`; `1`]
   MLSHP_GSET_HECKE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ; COPRIME_1]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  REWRITE_TAC[IN_INTER; COHCARRIER_GAMMA_H_TOP; congruence_subgroup_0;
              IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* The orbit of Gamma_0(N m) is the orbit of the upper triangular matrices.  *)
let MLSHR_UPPER_ORBIT = prove
 (`!N m (xs:P->bool) (a:int^2^2->P->P) x0.
        ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ mgs_torus_set m xs a x0
        ==> {a (ring_matrix_map (ring_of_int (integer_mod_ring m)) y) x0 | y |
             y IN cohcarrier_gamma_h (N * m)
                    (group_carrier(unit_group(integer_mod_ring (N * m))))} =
            mlshr_upper_orbit m a x0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHR_TORUS_GAMMA_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "trN")] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mgs_torus_set]) THEN
  REWRITE_TAC[mlshr_upper_orbit; COHCARRIER_GAMMA_H_TOP;
              congruence_subgroup_0] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THENL
   [X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
    EXISTS_TAC
     `ring_matrix_map (ring_of_int (integer_mod_ring m)) (y:int^2^2):int^2^2`
    THEN ASM_SIMP_TAC[MLSHAP_RED_IN_GL; MLSHAP_RED_21] THEN
    UNDISCH_TAC `&(N * m) divides (y:int^2^2)$2$1` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  X_GEN_TAC `s:int^2^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:int^2^2->P->P) s x0 IN xs` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_action]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "trN" (MP_TAC o SPEC `(a:int^2^2->P->P) s x0`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:int^2^2` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `s:int^2^2`;
    `ring_matrix_map (ring_of_int (integer_mod_ring m)) (g:int^2^2):int^2^2`]
   MLSHR_TORUS_TRIANGULAR) THEN
  ASM_SIMP_TAC[MLSHAP_RED_IN_GL; MLSHAP_RED_21; MLSHR_RED_12] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `&N divides (g:int^2^2)$2$1` THEN
  SUBGOAL_THEN `coprime(&m:int,&N)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_coprime]; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

(* The orbit of conj_lower m (Gamma_0(N m)) is the orbit of the lower        *)
(* triangular matrices.                                                      *)
let MLSHR_LOWER_ORBIT = prove
 (`!N m (xs:P->bool) (a:int^2^2->P->P) x0.
        ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ mgs_torus_set m xs a x0
        ==> {a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                 (cohcarrier_conj_lower m y)) x0 | y |
             y IN cohcarrier_gamma_h (N * m)
                    (group_carrier(unit_group(integer_mod_ring (N * m))))} =
            mlshr_lower_orbit m a x0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHR_TORUS_GAMMA_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "trN")] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mgs_torus_set]) THEN
  REWRITE_TAC[mlshr_lower_orbit; COHCARRIER_GAMMA_H_TOP;
              congruence_subgroup_0] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THENL
   [X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
    EXISTS_TAC
     `ring_matrix_map (ring_of_int (integer_mod_ring m))
        (cohcarrier_conj_lower m y):int^2^2` THEN
    SUBGOAL_THEN
     `cohcarrier_conj_lower m y IN
      group_carrier(special_linear_group integer_ring)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COHCARRIER_CONJ_LOWER_IN_SL2 THEN
      ASM_REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN
      UNDISCH_TAC `&(N * m) divides (y:int^2^2)$2$1` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_SIMP_TAC[MLSHAP_RED_IN_GL; MLSHR_RED_12] THEN
    REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  X_GEN_TAC `s:int^2^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:int^2^2->P->P) s x0 IN xs` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_action]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "trN" (MP_TAC o SPEC `(a:int^2^2->P->P) s x0`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&m divides (g:int^2^2)$1$2` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `s:int^2^2`;
      `ring_matrix_map (ring_of_int (integer_mod_ring m))
         (g:int^2^2):int^2^2`] MLSHR_TORUS_TRIANGULAR) THEN
    ASM_SIMP_TAC[MLSHAP_RED_IN_GL; MLSHAP_RED_21; MLSHR_RED_12] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `cohcarrier_conj_upper m g` THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_LOWER_CONJ_UPPER] THEN
  MP_TAC(ISPECL
   [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `m:num`;
    `g:int^2^2`] COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
  ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; congruence_subgroup_0;
                  cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cohcarrier_conj_upper; RING_MAT2_COMPONENT] THEN
  UNDISCH_TAC `&N divides (g:int^2^2)$2$1` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

(* ========================================================================= *)
(* 11. THE THREE MAPS j OF A SQUARE LEVEL IN SHAPIRO FORM. (xs,a,x0) a torus *)
(* set of the modulus m, prime to N; z the image of a crossed homomorphism f *)
(* of Gamma_0(N) under the map of Shapiro's lemma, a homomorphism of         *)
(* Gamma_0(N m^2). Then                                                      *)
(*    j_m z      = (g |-> the sum of f(g) over xs),                          *)
(*    j_(m^2) z  = j_m of (y |-> the sum of f(y) over the upper orbit),      *)
(*    j_1 z      = j_1 of (y |-> the sum of f(conj_lower m y) over the lower *)
(*                 orbit),                                                   *)
(* the last two through the level N m: the stabilizer of x0 in Gamma_0(N) is *)
(* conj_lower m (Gamma_0(N m^2)), and sections 8 and 9 apply.                *)
(* ========================================================================= *)

let mlshr_jsum_ins =
  let gam_t n = rand(concl(BETA_CONV(mk_comb(
    `\n. cohcarrier_gamma_h n (group_carrier(unit_group(integer_mod_ring n)))`,
    n)))) in
  let grp_t n = mk_comb(
    `subgroup_generated (special_linear_group integer_ring):
     (int^2^2->bool)->(int^2^2)group`,gam_t n) in
  vsubst
   [grp_t `N:num`,`grp1:(int^2^2)group`;
    grp_t `N * m`,`grpL:(int^2^2)group`;
    gam_t `N:num`,`gam1:int^2^2->bool`;
    gam_t `N * m`,`gamL:int^2^2->bool`;
    gam_t `N * m EXP 2`,`g3:int^2^2->bool`;
    `product_module (xs:P->bool) (\x:P. ring_module (k:A ring))`,
    `vm:(P->A)group#(A->(P->A)->(P->A))`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs)
     :int^2^2->(P->A)->(P->A)`,`ind:int^2^2->(P->A)->(P->A)`;
    `\(gg:int^2^2) (x:P).
        (a:int^2^2->P->P)
          (ring_matrix_map (ring_of_int (integer_mod_ring m)) gg) x`,
    `act:int^2^2->P->P`];;

(* The facts of the three levels N, N m, N m^2 that the proofs share.        *)
let MLSHR_JSUM_FACTS = prove
 (list_mk_forall
     ([`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
       `k:A ring`],
      mlshr_jsum_ins
       (mk_imp(
       `~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
        mgs_torus_set m (xs:P->bool) a x0`,
       `group_carrier grp1 = gam1 /\
        group_action grp1 (xs:P->bool) act /\
        (!gg f. gg IN gam1
                ==> (ind:int^2^2->(P->A)->(P->A)) gg f =
                    RESTRICTION xs
                     (\y. f ((a:int^2^2->P->P)
                              (ring_matrix_map
                                (ring_of_int (integer_mod_ring m))
                                (group_inv grp1 gg)) y))) /\
        FINITE xs /\ (x0:P) IN xs /\
        (!y. y IN xs
             ==> ?t. t IN gam1 /\
                     a (ring_matrix_map (ring_of_int (integer_mod_ring m)) t)
                       x0 = y) /\
        IMAGE (cohcarrier_conj_lower m) g3 =
        {t | t IN gam1 /\
             a (ring_matrix_map (ring_of_int (integer_mod_ring m)) t) x0 =
             x0} /\
        (!w. w IN g3
             ==> &m divides w$2$1 /\ &(m * m) divides w$2$1 /\ w IN gamL) /\
        (!y. y IN gamL
             ==> &m divides y$2$1 /\ y IN gam1 /\
                 y IN group_carrier(special_linear_group integer_ring))`))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLSHR_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "car1" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHR_TORUS_STABILIZER_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "im1" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHR_TORUS_GAMMA_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "trN")] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mgs_torus_set]) THEN
  MP_TAC(ISPECL
   [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `m:num`;
    `xs:P->bool`; `a:int^2^2->P->P`; `k:A ring`] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    USE_THEN "car1" (fun car ->
      ASSUME_TAC(REWRITE_RULE[car] (el 1 (CONJUNCTS th))))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; congruence_subgroup_0; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    USE_THEN "trN" (MP_TAC o SPEC `y:P`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]];
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
    CONV_TAC INTEGER_RULE;
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE]);;

(* j_m of an image is the sum over xs.                                       *)
let MLSHR_JDEG_SUM = prove
 (list_mk_forall
     ([`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
       `k:A ring`; `f:int^2^2->P->A`],
      mlshr_jsum_ins
       (mk_imp(
       `~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
        mgs_torus_set m (xs:P->bool) a x0 /\
        (f:int^2^2->P->A) IN
        crossed_homomorphisms grp1 (vm:(P->A)group#(A->(P->A)->(P->A)))
                              ind`,
       `cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
          (N * m EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
          m (ring_module (k:A ring))
          (RESTRICTION g3
            (\y. (f:int^2^2->P->A) (cohcarrier_conj_lower m y) (x0:P))) =
        RESTRICTION gam1 (\g. ring_sum k (xs:P->bool) (f g))`))),
  let ins = mlshr_jsum_ins in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLSHR_JSUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "car1" (el 0 cs) THEN
    MAP_EVERY ASSUME_TAC [el 1 cs; el 2 cs; el 3 cs; el 4 cs; el 5 cs] THEN
    LABEL_TAC "im1" (el 6 cs) THEN LABEL_TAC "w3" (el 7 cs)) THEN
  MP_TAC(SPECL [`N:num`; `m EXP 2`; `m:num`] MLSHR_LEVEL_LE_TOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `N * m EXP 2`; `group_carrier(unit_group(integer_mod_ring N))`;
    `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`; `m:num`]
   COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[cohcarrier_j_deg; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "car1" (fun car ->
    MP_TAC(REWRITE_RULE[car] (BETA_RULE(ISPECL
     [`k:A ring`; ins `grp1:(int^2^2)group`; `xs:P->bool`;
      ins `act:int^2^2->P->P`; `x0:P`;
      ins `ind:int^2^2->(P->A)->(P->A)`; `f:int^2^2->P->A`; `g:int^2^2`]
     MLSHR_ORBIT_SUM_TRANSFER)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "im1" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "car1" (fun car ->
    MP_TAC(REWRITE_RULE[car] (ISPECL
     [ins `grp1:(int^2^2)group`;
      ins `IMAGE (cohcarrier_conj_lower m) (g3:int^2^2->bool)`;
      `g:int^2^2`; `X:int^2^2->bool`] GROUP_TRANSFER_ELEMENT))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  USE_THEN "w3" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(w:int^2^2) IN g3`)))) THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_CONJ_LOWER; RESTRICTION]);;

(* The stabilizers at the level N m, for the two ways from Gamma_0(N m^2)    *)
(* to Gamma_0(N).                                                            *)
let MLSHR_JSUM_STABILIZER = prove
 (list_mk_forall
     ([`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`],
      mlshr_jsum_ins
       (mk_imp(
       `~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
        mgs_torus_set m (xs:P->bool) a x0`,
       `(!w. w IN g3
             ==> cohcarrier_conj_lower m w IN gamL /\
                 cohcarrier_conj_lower (m EXP 2) w =
                 cohcarrier_conj_lower m (cohcarrier_conj_lower m w) /\
                 cohcarrier_conj_upper m (cohcarrier_conj_lower (m EXP 2) w) =
                 cohcarrier_conj_lower m w) /\
        (!y. y IN gamL
             ==> cohcarrier_conj_lower m y IN gam1 /\
                 cohcarrier_conj_upper m (cohcarrier_conj_lower m y) = y /\
                 ((a:int^2^2->P->P)
                    (ring_matrix_map (ring_of_int (integer_mod_ring m)) y)
                    (x0:P) = x0 <=>
                  cohcarrier_conj_lower m y IN
                  IMAGE (cohcarrier_conj_lower (m EXP 2)) g3) /\
                 (a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                      (cohcarrier_conj_lower m y)) x0 = x0 <=>
                  y IN g3))`))),
  let ins = mlshr_jsum_ins in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `integer_ring`] MLSHR_JSUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "im1" (el 6 cs) THEN LABEL_TAC "w3" (el 7 cs) THEN
    LABEL_TAC "yL" (el 8 cs)) THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `m:num`] MLSHR_LEVEL_LE_TOP) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_THEN(LABEL_TAC "le1") THEN
  MP_TAC(REWRITE_RULE
    [prove(`(N * m) * m = N * m EXP 2`,REWRITE_TAC[EXP_2; MULT_ASSOC])]
    (SPECL [`N * m`; `m:num`; `m:num`] MLSHR_LEVEL_LE_TOP)) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL; MULT_EQ_0] THEN
  DISCH_THEN(LABEL_TAC "le2") THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `w:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "w3" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(w:int^2^2) IN g3`)))) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
      MAP_EVERY EXISTS_TAC
       [`N * m EXP 2`;
        `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[EXP_2] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC COHCARRIER_CONJ_LOWER_CONJ_LOWER_MUL THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[EXP_2] THEN
      MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER_MUL THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "wf")] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "yL" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(y:int^2^2) IN gamL`)))) THEN
  SUBGOAL_THEN (ins `cohcarrier_conj_lower m y IN gam1`) ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
    MAP_EVERY EXISTS_TAC
     [`N * m`; `group_carrier(unit_group(integer_mod_ring (N * m)))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_conj_upper m (cohcarrier_conj_lower m y) = y`
  (LABEL_TAC "cuy") THENL
   [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN (ins `(y:int^2^2) IN IMAGE (cohcarrier_conj_lower m) g3`)
    MP_TAC THENL
     [USE_THEN "im1" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:int^2^2`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `w:int^2^2` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "wf" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME (ins `(w:int^2^2) IN g3`))]);
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:int^2^2` (CONJUNCTS_THEN2
      (LABEL_TAC "eq") ASSUME_TAC)) THEN
    USE_THEN "wf" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(w:int^2^2) IN g3`)))) THEN
    SUBGOAL_THEN `y = cohcarrier_conj_lower m w` SUBST1_TAC THENL
     [USE_THEN "cuy" (SUBST1_TAC o SYM) THEN
      USE_THEN "eq" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     (ins `cohcarrier_conj_lower m w IN IMAGE (cohcarrier_conj_lower m) g3`)
    MP_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "im1" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[IN_ELIM_THM];
    DISCH_TAC THEN
    SUBGOAL_THEN
     (ins `cohcarrier_conj_lower m y IN IMAGE (cohcarrier_conj_lower m) g3`)
    MP_TAC THENL
     [USE_THEN "im1" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:int^2^2` (CONJUNCTS_THEN2
      (LABEL_TAC "eq") ASSUME_TAC)) THEN
    USE_THEN "w3" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(w:int^2^2) IN g3`)))) THEN
    SUBGOAL_THEN `y:int^2^2 = w` (fun th -> ASM_REWRITE_TAC[th]) THEN
    USE_THEN "cuy" (SUBST1_TAC o SYM) THEN USE_THEN "eq" SUBST1_TAC THEN
    MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN
     (ins `cohcarrier_conj_lower m y IN IMAGE (cohcarrier_conj_lower m) g3`)
    MP_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "im1" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[IN_ELIM_THM]]);;

(* The setting of the two applications of section 9: the facts of the        *)
(* levels, the action of Gamma_0(N m), and the pointwise rule of f.          *)
let mlshr_jsum_setup_tac =
  let ins = mlshr_jsum_ins in
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLSHR_JSUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "car1" (el 0 cs) THEN
    MAP_EVERY ASSUME_TAC [el 1 cs; el 2 cs; el 3 cs; el 4 cs; el 5 cs] THEN
    LABEL_TAC "w3" (el 7 cs) THEN LABEL_TAC "yL" (el 8 cs)) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHR_JSUM_STABILIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wf") (LABEL_TAC "yf")) THEN
  FIRST_ASSUM(ASSUME_TAC o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [mgs_torus_set]) THEN
  MP_TAC(ISPECL
   [`N * m`; `group_carrier(unit_group(integer_mod_ring (N * m)))`; `m:num`;
    `xs:P->bool`; `a:int^2^2->P->P`; `k:A ring`] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 0 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`N * m`; `group_carrier(unit_group(integer_mod_ring (N * m)))`]
   MLCOEFF_GAMMA_H_CARRIER) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_THEN(LABEL_TAC "carL") THEN
  USE_THEN "car1" (fun car ->
    MP_TAC(REWRITE_RULE[car] (BETA_RULE(ISPECL
     [`k:A ring`; ins `grp1:(int^2^2)group`; `xs:P->bool`;
      ins `act:int^2^2->P->P`; ins `ind:int^2^2->(P->A)->(P->A)`;
      `f:int^2^2->P->A`] MLSHR_PERM_CROSSED)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "fin" (el 2 cs) THEN
    LABEL_TAC "coc" (REWRITE_RULE[CONJUNCT2 SUBGROUP_GENERATED] (el 3 cs)));;

(* The hypotheses on f of the lemma of section 9 for a group grp (grp1 or    *)
(* grpL) with carrier gam inside Gamma_0(N).                                 *)
let mlshr_jsum_rule_tac car_th sub_tac =
  CONJ_TAC THENL
   [REWRITE_TAC[car_th] THEN REPEAT STRIP_TAC THEN
    USE_THEN "fin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN sub_tac;
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; car_th] THEN
    MAP_EVERY X_GEN_TAC [`s:int^2^2`; `t:int^2^2`; `y:P`] THEN STRIP_TAC THEN
    USE_THEN "coc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN sub_tac];;

(* j_(m^2) of an image, through the level N m and the upper orbit.           *)
let MLSHR_JDEG_UPPER_SUM = prove
 (list_mk_forall
     ([`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
       `k:A ring`; `f:int^2^2->P->A`],
      mlshr_jsum_ins
       (mk_imp(
       `~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
        mgs_torus_set m (xs:P->bool) a x0 /\
        (f:int^2^2->P->A) IN
        crossed_homomorphisms grp1 (vm:(P->A)group#(A->(P->A)->(P->A)))
                              ind`,
       `cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
          (N * m EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
          (m EXP 2) (ring_module (k:A ring))
          (RESTRICTION g3
            (\y. (f:int^2^2->P->A) (cohcarrier_conj_lower m y) (x0:P))) =
        cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
          (N * m) (group_carrier(unit_group(integer_mod_ring (N * m))))
          m (ring_module k)
          (RESTRICTION gamL
            (\y. ring_sum k (mlshr_upper_orbit m (a:int^2^2->P->P) x0)
                   (f y)))`))),
  let ins = mlshr_jsum_ins in
  let hk_t = ins `IMAGE (cohcarrier_conj_lower (m EXP 2)) (g3:int^2^2->bool)`
  and hl_t = ins `IMAGE (cohcarrier_conj_lower m) (gamL:int^2^2->bool)` in
  let sub_tac =
    FIRST_ASSUM(fun th -> USE_THEN "yL" (fun yl ->
      ACCEPT_TAC(el 1 (CONJUNCTS(MATCH_MP yl th))))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN mlshr_jsum_setup_tac THEN
  MP_TAC(SPECL [`N:num`; `m EXP 2`; `m EXP 2`] MLSHR_LEVEL_LE_TOP) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `m:num`] MLSHR_LEVEL_LE_TOP) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `N * m EXP 2`; `group_carrier(unit_group(integer_mod_ring N))`;
    `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`; `m EXP 2`]
   COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0; EXP_EQ_0];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `N * m`; `group_carrier(unit_group(integer_mod_ring N))`;
    `group_carrier(unit_group(integer_mod_ring (N * m)))`; `m:num`]
   COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `N * m`; `group_carrier(unit_group(integer_mod_ring N))`;
    `group_carrier(unit_group(integer_mod_ring (N * m)))`; `m:num`]
   COHCARRIER_CONJ_UPPER_IOTA_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; DISCH_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(mk_comb(`subgroup_generated:(int^2^2)group->
                             (int^2^2->bool)->(int^2^2)group`,
            ins `grp1:(int^2^2)group`),hl_t),
          mk_comb(`subgroup_generated (special_linear_group integer_ring):
                   (int^2^2->bool)->(int^2^2)group`,hl_t)))
  (LABEL_TAC "idem") THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
      aconv (lhand(concl th)) hl_t)) THEN
    USE_THEN "car1" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHR_UPPER_ORBIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "up")] THEN
  REWRITE_TAC[cohcarrier_j_deg; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "car1" (fun car ->
    MP_TAC(REWRITE_RULE[car] (BETA_RULE(ISPECL
     [`k:A ring`; ins `grp1:(int^2^2)group`; hk_t; hl_t;
      ins `grpL:(int^2^2)group`; `cohcarrier_conj_upper m`; `xs:P->bool`;
      ins `act:int^2^2->P->P`; `x0:P`; `f:int^2^2->P->A`]
     MLSHR_ORBIT_SUM_TRANSFER_TOWER)))) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 9 (CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC ORELSE
      (REMOVE_THEN "idem" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
      (REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `w:int^2^2` THEN
       DISCH_TAC THEN
       USE_THEN "wf" (fun th ->
         STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(w:int^2^2) IN g3`))))
       THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
       ASM_REWRITE_TAC[]);
      ALL_TAC]) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `y:int^2^2` THEN
      DISCH_TAC THEN
      USE_THEN "yf" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(y:int^2^2) IN gamL`))))
      THEN ASM_REWRITE_TAC[];
      USE_THEN "carL" (fun th -> mlshr_jsum_rule_tac th sub_tac)];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `g:int^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `(a:A) = b /\ c = d ==> b = d ==> a = c`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "car1" (fun car ->
      MP_TAC(REWRITE_RULE[car] (ISPECL
       [ins `grp1:(int^2^2)group`; hk_t; `g:int^2^2`; `X:int^2^2->bool`]
       GROUP_TRANSFER_ELEMENT))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:int^2^2`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "w3" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(w:int^2^2) IN g3`)))) THEN
    USE_THEN "wf" (fun th ->
      ASSUME_TAC(el 2 (CONJUNCTS(MATCH_MP th
        (ASSUME (ins `(w:int^2^2) IN g3`)))))) THEN
    SUBGOAL_THEN
     `cohcarrier_conj_upper (m EXP 2) (cohcarrier_conj_lower (m EXP 2) w) = w`
    SUBST1_TAC THENL
     [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER THEN
      ASM_REWRITE_TAC[EXP_2; MULT_EQ_0];
      ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(vsubst [hl_t,`hl:int^2^2->bool`]
     `{(a:int^2^2->P->P)
         (ring_matrix_map (ring_of_int (integer_mod_ring m))
           (cohcarrier_conj_upper m t)) (x0:P) | t IN (hl:int^2^2->bool)}`,
     `mlshr_upper_orbit m (a:int^2^2->P->P) (x0:P)`))
  SUBST1_TAC THENL
   [USE_THEN "up" (SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `pt:P` THEN
    REWRITE_TAC[IN_ELIM_THM; EXISTS_IN_IMAGE] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
    DISCH_TAC THEN
    FIRST_ASSUM(fun th -> USE_THEN "yf" (fun yf ->
      REWRITE_TAC[MATCH_MP yf th]));
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "car1" (fun car ->
    MP_TAC(REWRITE_RULE[car] (ISPECL
     [ins `grp1:(int^2^2)group`; hl_t; `g:int^2^2`; `X:int^2^2->bool`]
     GROUP_TRANSFER_ELEMENT))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  USE_THEN "yf" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(y:int^2^2) IN gamL`)))) THEN
  ASM_SIMP_TAC[RESTRICTION]);;

(* j_1 of an image, through the level N m and the lower orbit.               *)
let MLSHR_JDEG_LOWER_SUM = prove
 (list_mk_forall
     ([`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
       `k:A ring`; `f:int^2^2->P->A`],
      mlshr_jsum_ins
       (mk_imp(
       `~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
        mgs_torus_set m (xs:P->bool) a x0 /\
        (f:int^2^2->P->A) IN
        crossed_homomorphisms grp1 (vm:(P->A)group#(A->(P->A)->(P->A)))
                              ind`,
       `cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
          (N * m EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
          1 (ring_module (k:A ring))
          (RESTRICTION g3
            (\y. (f:int^2^2->P->A) (cohcarrier_conj_lower m y) (x0:P))) =
        cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
          (N * m) (group_carrier(unit_group(integer_mod_ring (N * m))))
          1 (ring_module k)
          (RESTRICTION gamL
            (\y. ring_sum k (mlshr_lower_orbit m (a:int^2^2->P->P) x0)
                   (f (cohcarrier_conj_lower m y))))`))),
  let ins = mlshr_jsum_ins in
  let one_rule = REWRITE_RULE[COHCARRIER_CONJ_LOWER_1; IMAGE_I] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN mlshr_jsum_setup_tac THEN
  MP_TAC(SPECL [`N:num`; `m EXP 2`; `1`] MLSHR_LEVEL_LE_TOP) THEN
  ASM_REWRITE_TAC[DIVIDES_1] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `1`] MLSHR_LEVEL_LE_TOP) THEN
  ASM_REWRITE_TAC[DIVIDES_1] THEN DISCH_TAC THEN
  MP_TAC(one_rule(ISPECL
   [`N:num`; `N * m EXP 2`; `group_carrier(unit_group(integer_mod_ring N))`;
    `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`; `1`]
   COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0; EXP_EQ_0; ARITH_EQ];
    STRIP_TAC] THEN
  MP_TAC(one_rule(ISPECL
   [`N:num`; `N * m`; `group_carrier(unit_group(integer_mod_ring N))`;
    `group_carrier(unit_group(integer_mod_ring (N * m)))`; `1`]
   COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0; ARITH_EQ]; STRIP_TAC] THEN
  SUBGOAL_THEN
   (ins `group_homomorphism (subgroup_generated grp1 gamL,grp1)
          (cohcarrier_conj_lower m)`)
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     (ins `subgroup_generated grp1 (gamL:int^2^2->bool) = grpL`)
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN REWRITE_TAC[SUBSET] THEN
      GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "yL" (fun yl ->
        ACCEPT_TAC(el 1 (CONJUNCTS(MATCH_MP yl th)))));
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `m:num`]
     COHCARRIER_CONJ_LOWER_L_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; congruence_subgroup_0; EXTENSION;
                IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `y:int^2^2` THEN
    ASM_CASES_TAC
     `(y:int^2^2) IN group_carrier(special_linear_group integer_ring)` THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHR_LOWER_ORBIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "lo")] THEN
  REWRITE_TAC[cohcarrier_j_deg; RESTRICTION_EXTENSION;
              COHCARRIER_CONJ_LOWER_1; IMAGE_I; COHCARRIER_CONJ_UPPER_1] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "car1" (fun car ->
    MP_TAC(REWRITE_RULE[car] (BETA_RULE(ISPECL
     [`k:A ring`; ins `grp1:(int^2^2)group`; ins `g3:int^2^2->bool`;
      ins `gamL:int^2^2->bool`; ins `grp1:(int^2^2)group`;
      `cohcarrier_conj_lower m`; `xs:P->bool`;
      ins `act:int^2^2->P->P`; `x0:P`; `f:int^2^2->P->A`]
     MLSHR_ORBIT_SUM_TRANSFER_TOWER)))) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 9 (CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC ORELSE
      (REWRITE_TAC[SUBSET] THEN GEN_TAC THEN
       DISCH_THEN(fun th -> USE_THEN "w3" (fun w3 ->
         ACCEPT_TAC(el 2 (CONJUNCTS(MATCH_MP w3 th))))));
      ALL_TAC]) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
      USE_THEN "yf" (fun th ->
        ACCEPT_TAC(el 3 (CONJUNCTS(MATCH_MP th
          (ASSUME (ins `(y:int^2^2) IN gamL`))))));
      USE_THEN "car1" (fun th -> mlshr_jsum_rule_tac th ALL_TAC)];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `g:int^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "lo" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(MESON[] `(a:A) = b /\ c = d ==> b = d ==> a = c`) THEN
  CONJ_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `X:int^2^2->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THENL
   [USE_THEN "car1" (fun car ->
      MP_TAC(REWRITE_RULE[car] (ISPECL
       [ins `grp1:(int^2^2)group`; ins `g3:int^2^2->bool`; `g:int^2^2`;
        `X:int^2^2->bool`] GROUP_TRANSFER_ELEMENT)));
    USE_THEN "car1" (fun car ->
      MP_TAC(REWRITE_RULE[car] (ISPECL
       [ins `grp1:(int^2^2)group`; ins `gamL:int^2^2->bool`; `g:int^2^2`;
        `X:int^2^2->bool`] GROUP_TRANSFER_ELEMENT)))] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS) THEN
  ASM_SIMP_TAC[RESTRICTION]);;

the_interface := ml_aut_shapiro_sums_saved_interface;;
type_invention_error := ml_aut_shapiro_sums_saved_tie;;
