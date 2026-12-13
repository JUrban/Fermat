(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE LEVEL RAISING COMBINATION   *)
(* AT q^2. For a prime q not dividing N the map                              *)
(*                                                                           *)
(*      im = q i_1 - i_q o T_q + i_(q^2) : H^1(N) -> H^1(N q^2)              *)
(*                                                                           *)
(* on the carriers cohcarrier_h1 (full unit groups; i_d =                    *)
(* cohcarrier_i_deg, T_q = cohcarrier_hecke_t at level N), and               *)
(*                                                                           *)
(*      jm = q j_(q^2) - T_q o j_q + j_1 : H^1(N q^2) -> H^1(N)              *)
(*                                                                           *)
(* (j_d = cohcarrier_j_deg). The file proves two statements                  *)
(*   (FLT/heckedatalevelraise.ml has the twin of the second for q            *)
(*   dividing N):                                                            *)
(*                                                                           *)
(*   MLRCOMB_LEVEL_RAISING_COMB_PARABOLIC_ADJOINT_COMP_OF_PRIME              *)
(*        the first statement, for the family that the pairing statement Q1a *)
(*        gives (MLJD_Q1A, as CUSP_FORM_BFAM_LEVEL_BLOCK uses it)            *)
(*   .._OF_PRIME_GEN      the same for EVERY family bp with the block        *)
(*                        property cusp_form_bfam0_block, over any ring      *)
(*   MLRCOMB_LEVEL_RAISING_COMB_MEM_CORNER_SUBMODULE_OF_PRIME                *)
(*                        the second statement                               *)
(*   .._OF_PRIME_GEN      the same over any module, without the commutation  *)
(*                        hypotheses                                         *)
(* All theorems of this file are without hypotheses.                         *)
(*                                                                           *)
(* im and jm map parabolic classes to parabolic classes; jm is the adjoint   *)
(* of im for the pairing family; jm o im = (q - 1)((q + 1)^2 - T_q o T_q)    *)
(* on all of H^1(N); im commutes with T_l for every prime l <> q; every      *)
(* element of the Hecke operator subalgebra of level N preserves the         *)
(* parabolic classes and is self-adjoint. im maps the corner of an           *)
(* idempotent splitting of the operator subalgebra of level N into the       *)
(* corner of a splitting of level N q^2 whose residual system is the one of  *)
(* level N away from q and has U_q = 0.                                      *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(*  - U_q o im = 0 and T_l o im = im o T_l are local lemmas of               *)
(*    COHCARRIER_IDEMPOTENT_SPLITTING_CORNER_LEVEL_MUL_SQ_PRIME              *)
(*    (cohcornerlevel.ml), repeated here under names; the first is           *)
(*    COHCARRIER_HECKE_T_COMB_EQ_ZERO through the middle level N q.          *)
(*  - jm o im: the nine compositions j_d o i_d' (COHCARRIER_J_               *)
(*    DEG_I_DEG_NINE_IDENTITIES_PRIME, cohcornersq.ml) and linear algebra in *)
(*    a module (MLRCOMB_COMB_ADJ_COMB_ALGEBRA: for abstract maps with the    *)
(*    nine identities).                                                      *)
(*  - adjointness: i_d is adjoint to j_(q^2/d) and T_q is self-adjoint       *)
(*    (the block property), and both slots are linear.                       *)
(*  - the subalgebra: induction over the generated subring (MLRCOMB_OP_      *)
(*    SUBALGEBRA_INDUCT).                                                    *)
(*  - the second statement: NOT by the polynomial ring of the generators     *)
(*    (the route of the twin) but by a lifting relation (MLRCOMB_            *)
(*    CORNER_INTERTWINING): every element t' of the algebra of level N q^2   *)
(*    has a partner t of level N with t' o im = im o t and the same residue, *)
(*    and conversely every t has a partner t'; for j <> i0' the idempotent   *)
(*    e'_j has a partner t_j in the maximal ideal of the corner, 1 - t_j     *)
(*    acts invertibly on the corner, and e'_j (1 - e'_j) = 0 gives e'_j o    *)
(*    im = 0 on the corner.                                                  *)
(*                                                                           *)
(* The first section holds general lemmas. No new constant. The file pins    *)
(* the numeral priorities after its needs lines and restores the interface   *)
(* at its end.                                                               *)
(*                                                                           *)
(* Loading: the five needs lines below, in this order (each is used: COH     *)
(* CARRIER_J_DEG_I_DEG_NINE_IDENTITIES_PRIME; COHCARRIER_HECKEDATA_OP_       *)
(* SUBALGEBRA_STRUCTURE and its companions; COHCARRIER_J_DEG_MEM_PARABOLIC_  *)
(* HOMS; COHCARRIER_OP_FAMILY_COMM; cusp_form_bfam0_block, cusp_form_bfam0). *)
(* ========================================================================= *)

let ml_aut_raisecomb_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/matrix_groups.ml";;
needs "Library/sl2z.ml";;
needs "Library/group_cohomology.ml";;
needs "FLT/cohlower.ml";;
needs "FLT/cohparaeis.ml";;
needs "FLT/cohdescent.ml";;
needs "FLT/cohcarrier_levels.ml";;
type_invention_error := false;;
needs "FLT/cohcornerlevel.ml";;
type_invention_error := false;;
needs "FLT/cohpairing.ml";;
needs "FLT/cohcarrier_index.ml";;
type_invention_error := false;;
needs "FLT/heckeopcomm.ml";;
type_invention_error := false;;
needs "FLT/mf_bfam.ml";;
needs "FLT/cohcarrier_commute.ml";;
type_invention_error := true;;

let ml_aut_raisecomb_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The assumption with the given conclusion, handed to a theorem tactic      *)
(* (fails at once if there is none).                                         *)
(* ------------------------------------------------------------------------- *)

let mlrcomb_asm tm (ttac:thm_tactic) : tactic =
  FIRST_ASSUM(ttac o check (aconv tm o concl));;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The level relation for the full unit groups and every divisor d of the    *)
(* cofactor (AUXLEVEL_LEVEL_LE_TOP has d = 1 and d = m).                     *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_LEVEL_LE_TOP_DIVIDES = prove
 (`!N m d. ~(N = 0) /\ d divides m
           ==> cohcarrier_level_le N (N * m)
                 (group_carrier(unit_group(integer_mod_ring N)))
                 (group_carrier(unit_group(integer_mod_ring (N * m)))) d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `1`] AUXLEVEL_LEVEL_LE_TOP) THEN
  ASM_REWRITE_TAC[cohcarrier_level_le] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DIV_MULT]);;

(* ------------------------------------------------------------------------- *)
(* The degeneracy map i_deg d sends parabolic classes to parabolic classes   *)
(* (any d; d = 1 is inside COHCARRIER_I_DEG_ONE_IMAGE_PARABOLIC_             *)
(* HOMS): conj_lower d preserves the trace.                                  *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_I_DEG_MEM_PARABOLIC_HOMS = prove
 (`!(r:R ring) M M' (H:int->bool) (H':int->bool) d (W:B group)
    (e:R->B->B) f.
        cohcarrier_level_le M M' H H' d /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (W,e) /\
        f IN period_parabolic_homs (cohcarrier_gamma_h M H) (W,e)
        ==> cohcarrier_i_deg M' H' d f IN
            period_parabolic_homs (cohcarrier_gamma_h M' H') (W,e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(W:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  MP_TAC(ISPECL [`r:R ring`; `M':num`; `H':int->bool`;
                 `(W:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `M':num`; `H:int->bool`;
                 `H':int->bool`; `d:num`; `W:B group`; `e:R->B->B`]
    COHCARRIER_I_DEG_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `f:int^2^2->B` o CONJUNCT1) THEN
  UNDISCH_TAC
   `(f:int^2^2->B) IN
    period_parabolic_homs (cohcarrier_gamma_h M H) (W:B group,e:R->B->B)` THEN
  ASM_REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; FST] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[period_parabolic_hom; cohcarrier_i_deg; RESTRICTION; o_THM] THEN
  X_GEN_TAC `gm:int^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `period_parabolic_hom (cohcarrier_gamma_h M H) (W:B group)
      (f:int^2^2->B)` THEN
  REWRITE_TAC[period_parabolic_hom] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
    MAP_EVERY EXISTS_TAC [`M':num`; `H':int->bool`] THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `ring_matrix_trace integer_ring (gm:int^2^2) pow 2 = &4` THEN
    SPEC_TAC(`gm:int^2^2`,`gm:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; COHCARRIER_CONJ_LOWER_MAT2;
                RING_MATRIX_TRACE_INTEGER_MAT2]]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism pk of the corner ring u tb of an idempotent u gives the    *)
(* homomorphism b |-> pk(u b) of the whole ring.                             *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_CORNER_CHARACTER = prove
 (`!(tb:X ring) u (k:K ring) (pk:X->K).
        u IN ring_carrier tb /\ ring_mul tb u u = u /\
        ring_homomorphism (ihara_corner_ring tb u,k) pk
        ==> ring_homomorphism (tb,k) (\b. pk (ring_mul tb u b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\b:X. (pk:X->K) (ring_mul tb u b)) = pk o ring_mul tb u`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `ihara_corner_ring (tb:X ring) u` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`tb:X ring`; `tb:X ring`; `I:X->X`; `u:X`]
    IHARA_CORNER_RING_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM; ETA_AX] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In an idempotent splitting, the maximal ideal m i0 is the kernel of the   *)
(* character b |-> pik(e_i0 b) of a homomorphism pik of the corner ring onto *)
(* a field. A copy of the local let MLR_MSKER of                             *)
(* FLT/heckedatalevelraise.ml, up to the names.                              *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL = prove
 (`!(tb:A ring) n es ms i0 (k:K ring) pik.
     ihara_idempotent_splitting tb n es ms /\ i0 < n /\ field k /\
     ring_homomorphism(ihara_corner_ring tb (es i0),k) pik /\
     (!y. y IN ring_carrier k
          ==> ?b. b IN ring_carrier tb /\ pik(ring_mul tb (es i0) b) = y)
     ==> ms i0 =
         {b | b IN ring_carrier tb /\ pik(ring_mul tb (es i0) b) = ring_0
           k}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ihara_idempotent_splitting]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(es:num->A) i0 IN ring_carrier (tb:A ring) /\
                ring_mul tb (es i0) (es i0) = es i0`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(tb:A ring,ihara_corner_ring tb ((es:num->A)
      i0))
                  (ring_mul tb (es i0))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`tb:A ring`; `tb:A ring`; `I:A->A`; `(es:num->A) i0`]
      IHARA_CORNER_RING_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM; ETA_AX] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_epimorphism(tb:A ring,k:K ring)
                  ((pik:A->K) o ring_mul tb ((es:num->A) i0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_epimorphism] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN X_GEN_TAC `y:K` THEN
    EQ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tb:A ring`; `k:K ring`; `(pik:A->K) o ring_mul (tb:A ring)
      ((es:num->A) i0)`;
    `{ring_0 (k:K ring)}`] MAXIMAL_IDEAL_EPIMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[MAXIMAL_IDEAL_0; o_THM; IN_SING] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{b | b IN ring_carrier (tb:A ring) /\
         (pik:A->K)(ring_mul tb ((es:num->A) i0) b) = ring_0 (k:K ring)}`)
           THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)
      THEN
  SUBGOAL_THEN `j:num = i0` (fun th -> ASM_SMT_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i0:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`tb:A ring`; `(es:num->A) i0`] IHARA_CORNER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ihara_corner_ring (tb:A ring) ((es:num->A) i0)`; `k:K
    ring`;
    `pik:A->K`] RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* In an idempotent splitting, an element y of a module that is killed by    *)
(* every e j with j <> i0 lies in the corner of e i0: y = e_i0 y. A copy of  *)
(* the second half of the proof of                                           *)
(* IHARA_IDEMPOTENT_SPLITTING_EQ_SMUL_OF_SMUL_EQ_ZERO                        *)
(* (FLT/iharacorner.ml), up to the names.                                    *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_SPLITTING_EQ_SMUL_OF_OTHERS_ZERO = prove
 (`!(tb:A ring) n e m (G:M group) s y i0.
        ihara_idempotent_splitting tb n e m /\ module tb (G,s) /\
        y IN group_carrier G /\ i0 < n /\
        (!j. j < n /\ ~(j = i0) ==> s (e j) y = group_id G)
        ==> y = s (e i0) y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ihara_idempotent_splitting] o
    check (fun th -> concl th =
      `ihara_idempotent_splitting (tb:A ring) n (e:num->A) (m:num->A->bool)`))
  THEN
  SUBGOAL_THEN
   `(s:A->M->M) (ring_sub tb (ring_1 tb) ((e:num->A) i0)) y =
    group_id (G:M group)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub tb (ring_1 tb) ((e:num->A) i0) =
      ring_sum tb ({j | j < n} DELETE i0) e`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`tb:A ring`; `e:num->A`; `{j:num | j < n}`; `i0:num`]
        RING_SUM_DELETE) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`tb:A ring`; `G:M group`; `s:A->M->M`;
                   `{j:num | j < n} DELETE i0`; `e:num->A`; `y:M`]
      MODULE_RING_SUM_SMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG_LT; IN_DELETE; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ_ID THEN ASM_SIMP_TAC[IN_DELETE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num->A) i0 IN ring_carrier tb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(s:A->M->M) (ring_1 tb) y` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL o check (fun th ->
      concl th = `module (tb:A ring) (G:M group,s)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 tb = ring_add tb ((e:num->A) i0) (ring_sub tb (ring_1 tb) (e i0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE `!(r:A ring) x. x IN ring_carrier r
      ==> ring_1 r = ring_add r x (ring_sub r (ring_1 r) x)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[RING_SUB; RING_1;
    MATCH_MP MODULE_ADD_SMUL th]) o check (fun th ->
      concl th = `module (tb:A ring) (G:M group,s)`)) THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GROUP_MUL_RID;
    MATCH_MP MODULE_SMUL th]) o check (fun th ->
      concl th = `module (tb:A ring) (G:M group,s)`)));;

(* ------------------------------------------------------------------------- *)
(* Induction over the operator subalgebra of a commuting family: a property  *)
(* of the generators op gn and of the scalars that is inherited by 0, 1,     *)
(* negatives, sums and products holds for every element                      *)
(* (SUBRING_GENERATED_INDUCT with the membership carried along).             *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_OP_SUBALGEBRA_INDUCT = prove
 (`!(r:A ring) (W:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B) P.
        module r (W,e) /\
        (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
        (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                    ==> op gn (op gn' x) = op gn' (op gn x)) /\
        (!gn. gn IN gens ==> P (RESTRICTION (group_carrier W) (op gn))) /\
        (!c. c IN ring_carrier r
             ==> P (RESTRICTION (group_carrier W) (e c))) /\
        P (ring_0 (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)) /\
        P (ring_1 (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)) /\
        (!x. x IN ring_carrier
                    (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
             P x
             ==> P (ring_neg
                     (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
                     x)) /\
        (!x y. x IN ring_carrier
                      (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
               y IN ring_carrier
                      (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
               P x /\ P y
               ==> P (ring_add
                       (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
                       x y)) /\
        (!x y. x IN ring_carrier
                      (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
               y IN ring_carrier
                      (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
               P x /\ P y
               ==> P (ring_mul
                       (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
                       x y))
        ==> !x. x IN ring_carrier
                       (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
                ==> P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `W:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`]
    COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
             CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_0 (module_bicommutant_family r (W:B group,e:A->B->B)
              (IMAGE (op:G->B->B) gens)) =
    ring_0 (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
    ring_1 (module_bicommutant_family r (W,e) (IMAGE op gens)) =
    ring_1 (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
    ring_neg (module_bicommutant_family r (W,e) (IMAGE op gens)) =
    ring_neg (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
    ring_add (module_bicommutant_family r (W,e) (IMAGE op gens)) =
    ring_add (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
    ring_mul (module_bicommutant_family r (W,e) (IMAGE op gens)) =
    ring_mul (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_heckedata_op_subalgebra;
                CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(!x:B->B. Q x ==> Q x /\ P x) ==> (!x. Q x ==> P x)`) THEN
  GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV o RAND_CONV)
    [cohcarrier_heckedata_op_subalgebra] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B->B` THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `gn:G` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_0];
    ASM_SIMP_TAC[RING_1];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The operations of the operator subalgebra applied to a vector, and the    *)
(* elements as module endomorphisms (a pointwise form of COHCARRIER_         *)
(* HECKEDATA_OP_SUBALGEBRA_STRUCTURE, usable as conditional rewrites).       *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_OP_SUBALGEBRA_APPLY = prove
 (`!(r:A ring) (W:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B).
        module r (W,e) /\
        (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
        (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                    ==> op gn (op gn' x) = op gn' (op gn x))
        ==> (!x. x IN group_carrier W
                 ==> ring_0 (cohcarrier_heckedata_op_subalgebra r (W,e)
                               gens op) x = group_id W) /\
            (!x. x IN group_carrier W
                 ==> ring_1 (cohcarrier_heckedata_op_subalgebra r (W,e)
                               gens op) x = x) /\
            (!a x. x IN group_carrier W
                   ==> ring_neg (cohcarrier_heckedata_op_subalgebra r (W,e)
                                   gens op) a x = group_inv W (a x)) /\
            (!a b x. x IN group_carrier W
                     ==> ring_add (cohcarrier_heckedata_op_subalgebra r (W,e)
                                     gens op) a b x =
                         group_mul W (a x) (b x)) /\
            (!a b x. x IN group_carrier W
                     ==> ring_sub (cohcarrier_heckedata_op_subalgebra r (W,e)
                                     gens op) a b x =
                         group_div W (a x) (b x)) /\
            (!a b x. x IN group_carrier W
                     ==> ring_mul (cohcarrier_heckedata_op_subalgebra r (W,e)
                                     gens op) a b x = a (b x)) /\
            (!a x. a IN ring_carrier
                          (cohcarrier_heckedata_op_subalgebra r (W,e) gens
                             op) /\
                   x IN group_carrier W
                   ==> a x IN group_carrier W) /\
            (!a. a IN ring_carrier
                        (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
                 ==> module_homomorphism r ((W,e),(W,e)) a) /\
            (!c. c IN ring_carrier r
                 ==> RESTRICTION (group_carrier W) (e c) IN
                     ring_carrier
                      (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)) /\
            (!gn. gn IN gens
                  ==> RESTRICTION (group_carrier W) (op gn) IN
                      ring_carrier
                       (cohcarrier_heckedata_op_subalgebra r (W,e) gens op))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE)
  THEN STRIP_TAC THEN ASM_REWRITE_TAC[ring_sub; group_div] THEN
  SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Corners along an intertwining map. Let T, T' be the operator subalgebras  *)
(* of commuting families on the modules (W,e), (W',e'), each with an         *)
(* idempotent splitting and a residue map pik, pik' of the corner of es i0,  *)
(* es' i0' to a field k that restricts to kappa on the scalars, and let w be *)
(* a module homomorphism from W to W'. If every generator op' gn of T' has a *)
(* partner t in T with op' gn o w = w o t and the same residue, and every    *)
(* generator op gn of T has a partner t' in T' with w o op gn = t' o w, then *)
(* w maps the corner of es i0 into the corner of es' i0'. Proof: the two     *)
(* partner relations extend to all of T' and of T (MLRCOMB_OP_SUBALGEBRA_    *)
(* INDUCT). For j <> i0' the partner tj of es' j has residue 0, so 1 - tj is *)
(* outside the maximal ideal ms i0 and v (1 - tj) (es i0) = es i0 for some v *)
(* (IHARA_EXISTS_MUL_MUL_EQ_OF_NOT_IN); with a partner v' of v this gives    *)
(* w x = v' (1 - es' j) (w x) on the corner, and es' j v' (1 - es' j) = 0.   *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_CORNER_INTERTWINING = prove
 (`!(r:A ring) (W:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
    (W':C group) (e':A->C->C) (gens':H->bool) (op':H->C->C)
    (k:K ring) (kappa:A->K) (w:B->C)
    n (es:num->B->B) ms i0 pik n' (es':num->C->C) ms' i0' pik'.
        module r (W,e) /\
        (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
        (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                    ==> op gn (op gn' x) = op gn' (op gn x)) /\
        module r (W',e') /\
        (!gn. gn IN gens'
              ==> module_homomorphism r ((W',e'),(W',e')) (op' gn)) /\
        (!gn gn' x. gn IN gens' /\ gn' IN gens' /\ x IN group_carrier W'
                    ==> op' gn (op' gn' x) = op' gn' (op' gn x)) /\
        module_homomorphism r ((W,e),(W',e')) w /\
        field k /\ ring_homomorphism (r,k) kappa /\
        IMAGE kappa (ring_carrier r) = ring_carrier k /\
        ihara_idempotent_splitting
          (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) n es ms /\
        i0 < n /\
        ring_homomorphism
          (ihara_corner_ring
             (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) (es i0),k)
          pik /\
        (!c. c IN ring_carrier r
             ==> pik (ring_mul
                       (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
                       (es i0) (RESTRICTION (group_carrier W) (e c))) =
                 kappa c) /\
        ihara_idempotent_splitting
          (cohcarrier_heckedata_op_subalgebra r (W',e') gens' op')
          n' es' ms' /\
        i0' < n' /\
        ring_homomorphism
          (ihara_corner_ring
             (cohcarrier_heckedata_op_subalgebra r (W',e') gens' op')
             (es' i0'),k) pik' /\
        (!c. c IN ring_carrier r
             ==> pik' (ring_mul
                        (cohcarrier_heckedata_op_subalgebra r (W',e') gens'
                           op')
                        (es' i0') (RESTRICTION (group_carrier W') (e' c))) =
                 kappa c) /\
        (!gn. gn IN gens'
              ==> ?t. t IN ring_carrier
                            (cohcarrier_heckedata_op_subalgebra r (W,e) gens
                               op) /\
                      (!x. x IN group_carrier W ==> op' gn (w x) = w (t x)) /\
                      pik (ring_mul
                            (cohcarrier_heckedata_op_subalgebra r (W,e) gens
                               op) (es i0) t) =
                      pik' (ring_mul
                             (cohcarrier_heckedata_op_subalgebra r (W',e')
                                gens' op')
                             (es' i0')
                             (RESTRICTION (group_carrier W') (op' gn)))) /\
        (!gn. gn IN gens
              ==> ?t'. t' IN ring_carrier
                             (cohcarrier_heckedata_op_subalgebra r (W',e')
                                gens' op') /\
                       !x. x IN group_carrier W ==> w (op gn x) = t' (w x))
        ==> !x. x IN IMAGE (es i0) (group_carrier W)
                ==> w x IN IMAGE (es' i0') (group_carrier W')`,
  let rr = RING_RULE
   `!(tr:X ring) u v.
        u IN ring_carrier tr /\ v IN ring_carrier tr /\ ring_mul tr u u = u
        ==> ring_mul tr u (ring_mul tr v (ring_sub tr (ring_1 tr) u)) =
            ring_0 tr` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast cs)) THEN
    LABEL_TAC "glift" (last(butlast cs)) THEN
    LABEL_TAC "gpart" (last cs)) THEN
  MP_TAC(ISPECL [`r:A ring`; `W:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  MP_TAC(ISPECL [`r:A ring`; `W':C group`; `e':A->C->C`; `gens':H->bool`;
                 `op':H->C->C`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  MP_TAC(ISPECL [`r:A ring`; `W':C group`; `e':A->C->C`; `gens':H->bool`;
                 `op':H->C->C`] COHCARRIER_HECKEDATA_OP_ALG_HOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 5 o CONJUNCTS) THEN
  ABBREV_TAC
   `tb = cohcarrier_heckedata_op_subalgebra r (W:B group,e:A->B->B)
           (gens:G->bool) op` THEN
  ABBREV_TAC
   `tb' = cohcarrier_heckedata_op_subalgebra r (W':C group,e':A->C->C)
            (gens':H->bool) op'` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  (* The map w as a homomorphism *)
  MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM
   (ASSUME `module_homomorphism (r:A ring)
      ((W:B group,e:A->B->B),(W':C group,e':A->C->C)) (w:B->C)`)) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th) THEN MP_TAC th) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_SMUL
   (ASSUME `module_homomorphism (r:A ring)
      ((W:B group,e:A->B->B),(W':C group,e':A->C->C)) (w:B->C)`)) THEN
  (* The idempotents *)
  SUBGOAL_THEN
   `(es:num->B->B) i0 IN ring_carrier tb /\
    ring_mul tb (es i0) (es i0) = es i0 /\
    maximal_ideal tb ((ms:num->(B->B)->bool) i0) /\
    (es':num->C->C) i0' IN ring_carrier tb' /\
    ring_mul tb' (es' i0') (es' i0') = es' i0' /\
    (!j. j < n' ==> es' j IN ring_carrier tb' /\
                    ring_mul tb' (es' j) (es' j) = es' j) /\
    (!j. j < n' /\ ~(j = i0')
         ==> ring_mul tb' (es' i0') (es' j) = ring_0 tb')`
  STRIP_ASSUME_TAC THENL
   [mlrcomb_asm `ihara_idempotent_splitting tb' n'
       (es':num->C->C) (ms':num->(C->C)->bool)` MP_TAC THEN
    mlrcomb_asm `ihara_idempotent_splitting tb n
       (es:num->B->B) (ms:num->(B->B)->bool)` MP_TAC THEN
    REWRITE_TAC[ihara_idempotent_splitting] THEN
    mlrcomb_asm `i0 < n` MP_TAC THEN mlrcomb_asm `i0' < n'` MP_TAC THEN
    SMT_TAC[];
    ALL_TAC] THEN
  (* The characters b |-> pik(es i0 b) and b |-> pik'(es' i0' b) *)
  MP_TAC(ISPECL [`tb:(B->B)ring`; `(es:num->B->B) i0`; `k:K ring`;
                 `pik:(B->B)->K`] MLRCOMB_CORNER_CHARACTER) THEN
  MP_TAC(ISPECL [`tb':(C->C)ring`; `(es':num->C->C) i0'`; `k:K ring`;
                 `pik':(C->C)->K`] MLRCOMB_CORNER_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  STRIP_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_SUB th)) THEN
    MP_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] th)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(pik':(C->C)->K) (ring_0 tb') = ring_0 k` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(pik':(C->C)->K) (ring_mul tb' ((es':num->C->C) i0') (ring_0 tb'))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The maximal ideal ms i0 lies in the kernel of the character *)
  MP_TAC(ISPECL [`tb:(B->B)ring`; `n:num`; `es:num->B->B`;
                 `ms:num->(B->B)->bool`; `i0:num`; `k:K ring`;
                 `pik:(B->B)->K`] MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?c:A. c IN ring_carrier r /\ (kappa:A->K) c = y`
    STRIP_ASSUME_TAC THENL
     [mlrcomb_asm `(y:K) IN ring_carrier k` MP_TAC THEN
      mlrcomb_asm `IMAGE (kappa:A->K) (ring_carrier r) = ring_carrier k`
        (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `RESTRICTION (group_carrier W) ((e:A->B->B) c)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
    `s = t ==> !b:X. b IN s ==> b IN t`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "msk") THEN
  (* Every element of tb' has a partner in tb with the same residue *)
  SUBGOAL_THEN
   `!t':C->C. t' IN ring_carrier tb'
        ==> ?t:B->B. t IN ring_carrier tb /\
                     (!x. x IN group_carrier W
                          ==> t' ((w:B->C) x) = w (t x)) /\
                     (pik:(B->B)->K)
                       (ring_mul tb ((es:num->B->B) i0) t) =
                     (pik':(C->C)->K)
                       (ring_mul tb' ((es':num->C->C) i0') t')`
  (LABEL_TAC "lift") THENL
   [EXPAND_TAC "tb'" THEN MATCH_MP_TAC MLRCOMB_OP_SUBALGEBRA_INDUCT THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `gn:H` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> USE_THEN "glift" (MP_TAC o C MATCH_MP th)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:B->B` THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      EXISTS_TAC `RESTRICTION (group_carrier W) ((e:A->B->B) c)` THEN
      ASM_SIMP_TAC[RESTRICTION];
      EXISTS_TAC `ring_0 tb:B->B` THEN ASM_SIMP_TAC[RING_0];
      EXISTS_TAC `ring_1 tb:B->B` THEN ASM_SIMP_TAC[RING_1];
      X_GEN_TAC `a':C->C` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `a:B->B` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `ring_neg tb (a:B->B)` THEN ASM_SIMP_TAC[RING_NEG];
      MAP_EVERY X_GEN_TAC [`a':C->C`; `b':C->C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:B->B` STRIP_ASSUME_TAC)
                         (X_CHOOSE_THEN `b:B->B` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `ring_add tb (a:B->B) b` THEN ASM_SIMP_TAC[RING_ADD];
      MAP_EVERY X_GEN_TAC [`a':C->C`; `b':C->C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:B->B` STRIP_ASSUME_TAC)
                         (X_CHOOSE_THEN `b:B->B` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `ring_mul tb (a:B->B) b` THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  (* Every element of tb has a partner in tb' *)
  SUBGOAL_THEN
   `!t:B->B. t IN ring_carrier tb
        ==> ?t':C->C. t' IN ring_carrier tb' /\
                      !x. x IN group_carrier W ==> (w:B->C) (t x) = t' (w x)`
  (LABEL_TAC "part") THENL
   [EXPAND_TAC "tb" THEN MATCH_MP_TAC MLRCOMB_OP_SUBALGEBRA_INDUCT THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `gn:G` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> USE_THEN "gpart" (MP_TAC o C MATCH_MP th)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t':C->C` THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      EXISTS_TAC `RESTRICTION (group_carrier W') ((e':A->C->C) c)` THEN
      ASM_SIMP_TAC[RESTRICTION];
      EXISTS_TAC `ring_0 tb':C->C` THEN ASM_SIMP_TAC[RING_0];
      EXISTS_TAC `ring_1 tb':C->C` THEN ASM_SIMP_TAC[RING_1];
      X_GEN_TAC `a:B->B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `a':C->C` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `ring_neg tb' (a':C->C)` THEN ASM_SIMP_TAC[RING_NEG];
      MAP_EVERY X_GEN_TAC [`a:B->B`; `b:B->B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a':C->C` STRIP_ASSUME_TAC)
                         (X_CHOOSE_THEN `b':C->C` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `ring_add tb' (a':C->C) b'` THEN ASM_SIMP_TAC[RING_ADD];
      MAP_EVERY X_GEN_TAC [`a:B->B`; `b:B->B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a':C->C` STRIP_ASSUME_TAC)
                         (X_CHOOSE_THEN `b':C->C` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `ring_mul tb' (a':C->C) b'` THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  (* A point x = es i0 y of the corner *)
  REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(es:num->B->B) i0 y IN group_carrier W /\
    es i0 (es i0 y) = es i0 y`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      TRANS_TAC EQ_TRANS `ring_mul tb ((es:num->B->B) i0) (es i0) y` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        mlrcomb_asm
         `!a b x. x IN group_carrier W
                  ==> ring_mul tb (a:B->B) b x = a (b x)` MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        AP_THM_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `x:B = (es:num->B->B) i0 y` THEN
  (* The idempotents es' j with j <> i0' kill w x *)
  SUBGOAL_THEN
   `!j. j < n' /\ ~(j = i0')
        ==> (es':num->C->C) j ((w:B->C) x) = group_id W'`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(es':num->C->C) j IN ring_carrier tb' /\
      ring_mul tb' (es' j) (es' j) = es' j`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "lift" (MP_TAC o SPEC `(es':num->C->C) j`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `tj:B->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(pik:(B->B)->K) (ring_mul tb ((es:num->B->B) i0) tj) = ring_0 k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(pik:(B->B)->K)
        (ring_mul tb ((es:num->B->B) i0) (ring_sub tb (ring_1 tb) tj)) =
      ring_1 k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_1; RING_SUB_RZERO]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_sub tb (ring_1 tb) (tj:B->B) IN (ms:num->(B->B)->bool) i0)`
    ASSUME_TAC THENL
     [DISCH_THEN(fun th -> USE_THEN "msk" (MP_TAC o C MATCH_MP th)) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`tb:(B->B)ring`; `(es:num->B->B) i0`;
                   `(ms:num->(B->B)->bool) i0`;
                   `ring_sub tb (ring_1 tb) (tj:B->B)`]
      IHARA_EXISTS_MUL_MUL_EQ_OF_NOT_IN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_1] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC IHARA_IDEMPOTENT_SPLITTING_OTHER_MAXIMAL THEN
      MAP_EVERY EXISTS_TAC
       [`tb:(B->B)ring`; `n:num`; `ms:num->(B->B)->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B->B` (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o AP_TERM `w:B->C` o C AP_THM `x:B`))) THEN
    USE_THEN "part" (MP_TAC o SPEC `v:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v':C->C` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`tb':(C->C)ring`; `(es':num->C->C) j`; `v':C->C`] rr) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `(w:B->C) x`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* Hence w x = es' i0' (w x) *)
  MP_TAC(ISPECL [`tb':(C->C)ring`; `n':num`; `es':num->C->C`;
                 `ms':num->(C->C)->bool`; `W':C group`; `I:(C->C)->C->C`;
                 `(w:B->C) x`; `i0':num`]
    MLRCOMB_SPLITTING_EQ_SMUL_OF_OTHERS_ZERO) THEN
  ASM_SIMP_TAC[I_THM] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(w:B->C) x` THEN CONJ_TAC THENL
     [ACCEPT_TAC th; ASM_SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* A form bf on a subgroup U of a module whose two partial maps are module   *)
(* homomorphisms into the ring (as the tree states bilinearity) is additive  *)
(* and homogeneous in each slot, pointwise.                                  *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_PAIRING_LINEAR_FACTS = prove
 (`!(r:R ring) (G:B group) (so:R->B->B) (U:B->bool) (bf:B->B->R).
        U subgroup_of G /\
        (!x. x IN U
             ==> module_homomorphism r
                   ((subgroup_generated G U,so),ring_module r) (bf x)) /\
        (!y. y IN U
             ==> module_homomorphism r
                   ((subgroup_generated G U,so),ring_module r)
                   (\x. bf x y))
        ==> (!x y. x IN U /\ y IN U ==> bf x y IN ring_carrier r) /\
            (!x. x IN U ==> bf x (group_id G) = ring_0 r) /\
            (!y. y IN U ==> bf (group_id G) y = ring_0 r) /\
            (!x a. x IN U /\ a IN U
                   ==> bf x (group_inv G a) = ring_neg r (bf x a)) /\
            (!x a. x IN U /\ a IN U
                   ==> bf (group_inv G a) x = ring_neg r (bf a x)) /\
            (!x a b. x IN U /\ a IN U /\ b IN U
                     ==> bf x (group_mul G a b) =
                         ring_add r (bf x a) (bf x b)) /\
            (!x a b. x IN U /\ a IN U /\ b IN U
                     ==> bf (group_mul G a b) x =
                         ring_add r (bf a x) (bf b x)) /\
            (!x a b. x IN U /\ a IN U /\ b IN U
                     ==> bf x (group_div G a b) =
                         ring_sub r (bf x a) (bf x b)) /\
            (!x a b. x IN U /\ a IN U /\ b IN U
                     ==> bf (group_div G a b) x =
                         ring_sub r (bf a x) (bf b x)) /\
            (!c x a. c IN ring_carrier r /\ x IN U /\ a IN U
                     ==> bf x (so c a) = ring_mul r c (bf x a)) /\
            (!c x a. c IN ring_carrier r /\ x IN U /\ a IN U
                     ==> bf (so c a) x = ring_mul r c (bf a x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; RING_ADDITIVE_GROUP;
               SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN REWRITE_TAC[group_div; ring_sub] THEN
  ASM_SIMP_TAC[IN_SUBGROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Two cancellations in an abelian group (the first is the local lemma       *)
(* mc33_ab of FLT/cohheckecomb.ml).                                          *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_ABELIAN_GROUP_CANCEL_1 = prove
 (`!G a b:A. abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G
             ==> group_mul G (group_div G (group_div G a b) a) b =
                 group_id G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_div G (group_div G a b) a = group_inv G (b:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ; GROUP_DIV; GROUP_INV] THEN
    REWRITE_TAC[group_div];
    ASM_SIMP_TAC[GROUP_MUL_LINV]]);;

let MLRCOMB_ABELIAN_GROUP_CANCEL_2 = prove
 (`!G a b:A. abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G
             ==> group_mul G (group_div G a (group_mul G a b)) b =
                 group_id G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_div G a (group_mul G a b) = group_inv G (b:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ; GROUP_MUL; GROUP_INV] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    ASM_SIMP_TAC[GROUP_MUL_LINV]]);;

(* ------------------------------------------------------------------------- *)
(* Linear combinations of two vectors x, y in a module: collecting the       *)
(* coefficients of (a x - b y) + (y - d x), and the three identities behind  *)
(* jm o im (with c for q: the scalars c + 1 and c (c + 1) of the nine        *)
(* compositions).                                                            *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_MODULE_DIV_COMBINE = prove
 (`!(r:A ring) (G:B group) (s:A->B->B) a b d x y.
        module r (G,s) /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        d IN ring_carrier r /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_div G (s a x) (s b y))
                        (group_div G y (s d x)) =
            group_div G (s (ring_sub r a d) x)
                        (s (ring_sub r b (ring_1 r)) y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th; MATCH_MP MODULE_1_SMUL th;
                 RING_1]) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`G:B group`; `(s:A->B->B) a x`; `(s:A->B->B) d x`;
                 `(s:A->B->B) b y`; `y:B`] ABELIAN_GROUP_DIV_DIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
    SIMP_TAC[]]);;

let MLRCOMB_MODULE_COMB_IDENTITIES = prove
 (`!(r:A ring) (G:B group) (s:A->B->B) c x y.
        module r (G,s) /\ c IN ring_carrier r /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G
              (group_div G
                 (s c (group_div G y (s (ring_add r c (ring_1 r)) x)))
                 (s c y))
              (s (ring_mul r c (ring_add r c (ring_1 r))) x) = group_id G /\
            group_mul G
              (group_div G (s c (s c x))
                           (s (ring_mul r c (ring_add r c (ring_1 r))) x))
              (s c x) = group_id G /\
            group_mul G
              (group_div G
                 (s c (s (ring_mul r c (ring_add r c (ring_1 r))) x))
                 (s c y))
              (group_div G y (s (ring_add r c (ring_1 r)) x)) =
            s (ring_sub r c (ring_1 r))
              (group_div G (s (ring_pow r (ring_add r c (ring_1 r)) 2) x)
                           y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `ring_add r c (ring_1 r):A IN ring_carrier r /\
    ring_sub r c (ring_1 r) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_1]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_DIV th; MATCH_MP MODULE_MUL_SMUL th;
                   MATCH_MP MODULE_SMUL th]) THEN
    MATCH_MP_TAC MLRCOMB_ABELIAN_GROUP_CANCEL_1 THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
    SUBGOAL_THEN
     `(s:A->B->B) (ring_mul r c (ring_add r c (ring_1 r))) x =
      group_mul G (s c (s c x)) (s c x)`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; MATCH_MP MODULE_ADD_SMUL th;
                     MATCH_MP MODULE_1_SMUL th; MATCH_MP MODULE_SMUL_MUL th;
                     MATCH_MP MODULE_SMUL th; RING_1]);
      MATCH_MP_TAC MLRCOMB_ABELIAN_GROUP_CANCEL_2 THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th])];
    SUBGOAL_THEN
     `(s:A->B->B) c (s (ring_mul r c (ring_add r c (ring_1 r))) x) =
      s (ring_mul r c (ring_mul r c (ring_add r c (ring_1 r)))) x`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->B->B) (ring_sub r c (ring_1 r))
        (group_div G (s (ring_pow r (ring_add r c (ring_1 r)) 2) x) y) =
      group_div G
        (s (ring_mul r (ring_sub r c (ring_1 r))
                       (ring_pow r (ring_add r c (ring_1 r)) 2)) x)
        (s (ring_sub r c (ring_1 r)) y)`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_DIV th; MATCH_MP MODULE_MUL_SMUL th;
                     MATCH_MP MODULE_SMUL th; RING_POW]);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:B group`; `s:A->B->B`;
      `ring_mul r c (ring_mul r c (ring_add r c (ring_1 r))):A`; `c:A`;
      `ring_add r c (ring_1 r):A`; `x:B`; `y:B`]
     MLRCOMB_MODULE_DIV_COMBINE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:A ring) c.
        c IN ring_carrier r
        ==> ring_sub r (ring_mul r c (ring_mul r c (ring_add r c (ring_1 r))))
                       (ring_add r c (ring_1 r)) =
            ring_mul r (ring_sub r c (ring_1 r))
                       (ring_pow r (ring_add r c (ring_1 r)) 2)`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The composition jm o im for abstract maps: three homomorphisms i1, iq, i2 *)
(* from (G,s) to (G',s'), three back j1, jq, j2, an endomorphism t of (G,s)  *)
(* and a scalar c with the nine identities (c for q):                        *)
(*   (c j2 - t jq + j1)(c i1 - iq t + i2) = (c - 1)((c + 1)^2 - t t).        *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_COMB_ADJ_COMB_ALGEBRA = prove
 (`!(r:A ring) (G:B group) (s:A->B->B) (G':C group) (s':A->C->C)
    (i1:B->C) (iq:B->C) (i2:B->C) (j1:C->B) (jq:C->B) (j2:C->B)
    (t:B->B) (c:A).
        module r (G,s) /\ module r (G',s') /\
        module_homomorphism r ((G,s),(G',s')) i1 /\
        module_homomorphism r ((G,s),(G',s')) iq /\
        module_homomorphism r ((G,s),(G',s')) i2 /\
        module_homomorphism r ((G',s'),(G,s)) j1 /\
        module_homomorphism r ((G',s'),(G,s)) jq /\
        module_homomorphism r ((G',s'),(G,s)) j2 /\
        module_homomorphism r ((G,s),(G,s)) t /\
        c IN ring_carrier r /\
        (!f. f IN group_carrier G
             ==> j1 (i1 f) = s (ring_mul r c (ring_add r c (ring_1 r))) f /\
                 jq (iq f) = s (ring_mul r c (ring_add r c (ring_1 r))) f /\
                 j2 (i2 f) = s (ring_mul r c (ring_add r c (ring_1 r))) f /\
                 j1 (iq f) = s c (t f) /\
                 jq (i1 f) = s c (t f) /\
                 jq (i2 f) = s c (t f) /\
                 j2 (iq f) = s c (t f) /\
                 j1 (i2 f) =
                 group_div G (t (t f)) (s (ring_add r c (ring_1 r)) f) /\
                 j2 (i1 f) =
                 group_div G (t (t f)) (s (ring_add r c (ring_1 r)) f))
        ==> !f. f IN group_carrier G
                ==> group_mul G
                     (group_div G
                       (s c (j2 (group_mul G'
                              (group_div G' (s' c (i1 f)) (iq (t f)))
                              (i2 f))))
                       (t (jq (group_mul G'
                              (group_div G' (s' c (i1 f)) (iq (t f)))
                              (i2 f)))))
                     (j1 (group_mul G'
                           (group_div G' (s' c (i1 f)) (iq (t f)))
                           (i2 f))) =
                    s (ring_sub r c (ring_1 r))
                      (group_div G
                        (s (ring_pow r (ring_add r c (ring_1 r)) 2) f)
                        (t (t f)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "nine" (last cs)) THEN
  X_GEN_TAC `f:B` THEN DISCH_TAC THEN
  MAP_EVERY (fun tm ->
    MP_TAC(REWRITE_RULE[FST; SND]
      (MATCH_MP MODULE_HOMOMORPHISM_PAIR_MUL (ASSUME tm))) THEN
    MP_TAC(REWRITE_RULE[FST; SND]
      (MATCH_MP MODULE_HOMOMORPHISM_PAIR_FACTS (ASSUME tm))))
   [`module_homomorphism (r:A ring)
       ((G:B group,s:A->B->B),(G':C group,s':A->C->C)) (i1:B->C)`;
    `module_homomorphism (r:A ring)
       ((G:B group,s:A->B->B),(G':C group,s':A->C->C)) (iq:B->C)`;
    `module_homomorphism (r:A ring)
       ((G:B group,s:A->B->B),(G':C group,s':A->C->C)) (i2:B->C)`;
    `module_homomorphism (r:A ring)
       ((G':C group,s':A->C->C),(G:B group,s:A->B->B)) (j1:C->B)`;
    `module_homomorphism (r:A ring)
       ((G':C group,s':A->C->C),(G:B group,s:A->B->B)) (jq:C->B)`;
    `module_homomorphism (r:A ring)
       ((G':C group,s':A->C->C),(G:B group,s:A->B->B)) (j2:C->B)`;
    `module_homomorphism (r:A ring)
       ((G:B group,s:A->B->B),(G,s)) (t:B->B)`] THEN
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_OF_ID
   (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM
     (ASSUME `module_homomorphism (r:A ring)
        ((G:B group,s:A->B->B),(G,s)) (t:B->B)`))) THEN
  ASSUME_TAC(MATCH_MP MODULE_SMUL
   (ASSUME `module (r:A ring) (G:B group,s:A->B->B)`)) THEN
  ASSUME_TAC(MATCH_MP MODULE_SMUL
   (ASSUME `module (r:A ring) (G':C group,s':A->C->C)`)) THEN
  SUBGOAL_THEN
   `(t:B->B) f IN group_carrier G /\ t (t f) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `u:B = (t:B->B) f` THEN
  ABBREV_TAC `v:B = (t:B->B) u` THEN
  REMOVE_THEN "nine" (fun th ->
    MP_TAC(SPEC `u:B` th) THEN MP_TAC(SPEC `f:B` th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(i1:B->C) f IN group_carrier G' /\ (iq:B->C) u IN group_carrier G' /\
    (i2:B->C) f IN group_carrier G'`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s':A->C->C) c ((i1:B->C) f) IN group_carrier G'`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div G' ((s':A->C->C) c ((i1:B->C) f)) ((iq:B->C) u) IN
    group_carrier G'`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(j2:C->B)
      (group_mul G' (group_div G' ((s':A->C->C) c ((i1:B->C) f))
                                  ((iq:B->C) u)) ((i2:B->C) f)) =
    group_mul G
     (group_div G
       ((s:A->B->B) c (group_div G v (s (ring_add r c (ring_1 r)) f)))
       (s c v))
     (s (ring_mul r c (ring_add r c (ring_1 r))) f) /\
    (jq:C->B)
      (group_mul G' (group_div G' ((s':A->C->C) c ((i1:B->C) f))
                                  ((iq:B->C) u)) ((i2:B->C) f)) =
    group_mul G
     (group_div G ((s:A->B->B) c (s c u))
                  (s (ring_mul r c (ring_add r c (ring_1 r))) u))
     (s c u) /\
    (j1:C->B)
      (group_mul G' (group_div G' ((s':A->C->C) c ((i1:B->C) f))
                                  ((iq:B->C) u)) ((i2:B->C) f)) =
    group_mul G
     (group_div G
       ((s:A->B->B) c (s (ring_mul r c (ring_add r c (ring_1 r))) f))
       (s c v))
     (group_div G v (s (ring_add r c (ring_1 r)) f))`
  (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `c:A`; `u:B`; `v:B`]
    MLRCOMB_MODULE_COMB_IDENTITIES) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `c:A`; `f:B`; `v:B`]
    MLRCOMB_MODULE_COMB_IDENTITIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_pow r (ring_add r c (ring_1 r)) 2:A IN ring_carrier r /\
    ring_sub r c (ring_1 r) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_ADD; RING_SUB; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:A->B->B) (ring_pow r (ring_add r c (ring_1 r)) 2) f IN
    group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_DIV_REFL; GROUP_ID; GROUP_MUL_LID; GROUP_DIV;
               MATCH_MP MODULE_SMUL_ID
                (ASSUME `module (r:A ring) (G:B group,s:A->B->B)`)]);;

(* ========================================================================= *)
(* THE MAPS im AND jm BETWEEN THE LEVELS N AND N q^2 (over any module).      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The generators T_l of level N q^2 with l <> q are generators of level N.  *)
(* A copy of the local let mc486_gens2 of                                    *)
(* COHCARRIER_IDEMPOTENT_SPLITTING_CORNER_LEVEL_MUL_SQ_PRIME                 *)
(* (FLT/cohcornerlevel.ml), up to the names.                                 *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_GENS_LEVEL_SQ = prove
 (`!N q (sp:num->bool) l.
     prime q /\ INL l IN cohcarrier_gens (N * q EXP 2) sp /\ ~(l = q)
     ==> INL l IN cohcarrier_gens N sp /\ prime l /\
         (~(l IN sp) /\ ~(l divides N * q EXP 2) \/ l divides N)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
              distinctness "sum"] THEN
  REWRITE_TAC[TAUT `(p /\ (l:num) = m) <=> (l = m /\ p)`; UNWIND_THM1] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[DIVIDES_RMUL];
    SUBGOAL_THEN `(l:num) divides N` (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`l:num`; `N:num`; `q EXP 2`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME]]);;

(* ------------------------------------------------------------------------- *)
(* im = q i_1 - i_q o T_q + i_(q^2) is a module homomorphism from H^1(N) to  *)
(* H^1(N q^2). A copy of the local let mc486_w2hom of the same theorem, up   *)
(* to the names.                                                             *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_COMB_HOMOMORPHISM = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) N q.
     ~(N = 0) /\ prime q /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
       /\
     module r (W,e)
     ==> module_homomorphism r (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (W:B
       group,e:R->B->B),cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B)) (\f. group_mul (FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B))) (group_div (FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B))) (SND (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 f))
       (cohcarrier_i_deg (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
       (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N)))
         q
       (W:B group,e:R->B->B) f))) (cohcarrier_i_deg (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
       f))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((q:num) = 0) /\ ~((q:num) EXP 2 = 0) /\ ~(1 = (0:num))`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `module r (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B)) /\
    module r (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
    group,e:R->B->B))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. cohcarrier_level_le N (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring N)))
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d /\ ~(d = 0)
     ==> module_homomorphism r (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (W:B
       group,e:R->B->B),cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B)) (cohcarrier_i_deg (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_I_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL_GEN THEN REWRITE_TAC[ETA_AX]
    THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV_GEN THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[o_DEF] MODULE_HOMOMORPHISM_COMPOSE)
    THENL
   [EXISTS_TAC `cohcarrier_h1 (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
     group,e:R->B->B)` THEN REWRITE_TAC[ETA_AX] THEN
     ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; RING_OF_NUM];
    EXISTS_TAC `cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
      N))) (W:B group,e:R->B->B)` THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[COHCARRIER_HECKE_T_HOMOMORPHISM; CARRIER_SUBGROUP_OF]]);;

(* ------------------------------------------------------------------------- *)
(* jm = q j_(q^2) - T_q o j_q + j_1 is a module homomorphism from            *)
(* H^1(N q^2) to H^1(N) (as for im).                                         *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_COMB_ADJ_HOMOMORPHISM = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) N q.
     ~(N = 0) /\ prime q /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (q EXP 2) /\
     module r (W,e)
     ==> module_homomorphism r
          (cohcarrier_h1 (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
             (W,e),
           cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (W,e))
          (\y. group_mul
                (FST(cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
                (group_div
                  (FST(cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
                  (SND(cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N))) (W,e))
                    (ring_of_num r q)
                    (cohcarrier_j_deg N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        (N * q EXP 2))))
                      (q EXP 2) (W,e) y))
                  (cohcarrier_hecke_t N
                    (group_carrier(unit_group(integer_mod_ring N))) q (W,e)
                    (cohcarrier_j_deg N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        (N * q EXP 2))))
                      q (W,e) y)))
                (cohcarrier_j_deg N
                  (group_carrier(unit_group(integer_mod_ring N)))
                  (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                  1 (W,e) y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~((q:num) = 0) /\ ~((q:num) EXP 2 = 0) /\ ~(1 = (0:num)) /\
    ~(N * q EXP 2 = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; MULT_EQ_0; PRIME_IMP_NZ] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. cohcarrier_level_le N (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring N)))
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d /\
        ~(d = 0)
        ==> module_homomorphism r
             (cohcarrier_h1 (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (W:B group,e:R->B->B),
              cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
                (W,e))
             (cohcarrier_j_deg N
                (group_carrier(unit_group(integer_mod_ring N)))
                (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                d (W,e))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_J_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL_GEN THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV_GEN THEN
  ASM_SIMP_TAC[MODULE_COHCARRIER_H1; CARRIER_SUBGROUP_OF] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] MODULE_HOMOMORPHISM_COMPOSE) THEN
  EXISTS_TAC
   `cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B)` THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; RING_OF_NUM;
               COHCARRIER_HECKE_T_HOMOMORPHISM; CARRIER_SUBGROUP_OF]);;

(* ------------------------------------------------------------------------- *)
(* U_q o im = 0: the Hecke operator T_q of level N q^2 kills im x (through   *)
(* COHCARRIER_HECKE_T_COMB_EQ_ZERO at the levels N, N q, (N q) q).           *)
(* A copy of the local let mc486_w2uq of                                     *)
(* COHCARRIER_IDEMPOTENT_SPLITTING_CORNER_LEVEL_MUL_SQ_PRIME, up to the      *)
(* names.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_HECKE_T_COMB_EQ_ZERO = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) N q (x:int^2^2->B).
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (W,e) /\
     x IN group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (W:B
         group,e:R->B->B)))
     ==> cohcarrier_hecke_t (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q (W,e)
       (group_mul (FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B))) (group_div (FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B))) (SND (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 x))
       (cohcarrier_i_deg (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
       (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N)))
         q
       (W:B group,e:R->B->B) x))) (cohcarrier_i_deg (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
       x)) =
         group_id (FST (cohcarrier_h1 (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
           group,e:R->B->B)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `N * q EXP 2 = (N * q) * q` SUBST1_TAC THENL
   [CONV_TAC NUM_RING; ALL_TAC] THEN
  REWRITE_TAC[EXP_2] THEN
  SUBGOAL_THEN `~((N:num) * q = 0) /\ ~((q:num) = 0) /\ ~(0 = (q:num))`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
     ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`; `W:B group`; `e:R->B->B`;
    `x:int^2^2->B`] COHCARRIER_HECKE_T_COMB_EQ_ZERO) THEN
  ASM_SIMP_TAC[AUXLEVEL_LEVEL_LE_TOP; GSYM COHCARRIER_I_DEG_COMP;
    MULT_CLAUSES; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* T_l o im = im o T_l for every prime l <> q (the T_l of the levels N q^2   *)
(* and N; U_l when l divides N). A copy of the local let mc486_w2tl of COH   *)
(* CARRIER_IDEMPOTENT_SPLITTING_CORNER_LEVEL_MUL_SQ_PRIME, with "l prime, l  *)
(* <> q" in the place of "INL l is a generator of level N q^2, l <> q" (the  *)
(* first three lines of the proof are new; the rest is the same up to the    *)
(* names).                                                                   *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_COMB_HECKE_T_COMM = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) N q l (x:int^2^2->B).
     ~(N = 0) /\ prime q /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
       /\
     module r (W,e) /\
     prime l /\ ~(l = q) /\
     x IN group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (W:B
         group,e:R->B->B)))
     ==> cohcarrier_hecke_t (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) l (W,e)
       (group_mul (FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B))) (group_div (FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B))) (SND (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 x))
       (cohcarrier_i_deg (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
       (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N)))
         q
       (W:B group,e:R->B->B) x))) (cohcarrier_i_deg (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
       x)) =
         group_mul (FST (cohcarrier_h1 (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
           group,e:R->B->B))) (group_div (FST (cohcarrier_h1 (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
           group,e:R->B->B))) (SND (cohcarrier_h1 (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
           group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP
             2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1
           (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
           N))) l (W,e) x))) (cohcarrier_i_deg (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
           (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
           N))) q (W:B group,e:R->B->B) (cohcarrier_hecke_t N
           (group_carrier(unit_group(integer_mod_ring N))) l (W,e) x))))
           (cohcarrier_i_deg (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP
           2) (cohcarrier_hecke_t N
             (group_carrier(unit_group(integer_mod_ring
           N))) l (W,e) x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(l:num) divides N \/ ~(l divides N * q EXP 2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:num`; `N:num`; `q EXP 2`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((q:num) = 0) /\ ~((q:num) EXP 2 = 0) /\ ~((l:num) = 0) /\
                coprime(l,q) /\ coprime(l,1) /\ coprime(l,q EXP 2)`
                  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; EXP_EQ_0; DISTINCT_PRIME_COPRIME; COPRIME_1;
     COPRIME_REXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B)) /\
    module r (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
    group,e:R->B->B))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d f. (d = 1 \/ d = q \/ d = q EXP 2) /\ f IN group_carrier(FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (W:B
     group,e:R->B->B)))
          ==> cohcarrier_hecke_t (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) l
            (W,e)
                (cohcarrier_i_deg (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                  d f) =
              cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d
                (cohcarrier_hecke_t N
                (group_carrier(unit_group(integer_mod_ring N))) l (W,e) f) /\
              cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d
                f IN group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (W:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dc")
     ASSUME_TAC) THEN
    SUBGOAL_THEN `cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d /\ ~(d =
      0) /\
                  coprime(l,d)` STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "dc" (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_CASES_TAC `(l:num) divides N` THENL
       [MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_DVD;
        MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME] THEN
      EXISTS_TAC `r:R ring` THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ASM_SMT_TAC[];
      MP_TAC(ISPECL [`r:R ring`; `N:num`; `N * q EXP 2`;
        `(group_carrier(unit_group(integer_mod_ring N)))`;
        `(group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))`;
        `d:num`;
        `W:B group`; `e:R->B->B`] COHCARRIER_I_DEG_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B)))
        ==> cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
          N))) q (W,e) f IN group_carrier(FST (cohcarrier_h1 N
          (group_carrier(unit_group(integer_mod_ring N))) (W:B
          group,e:R->B->B))) /\
            cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
              N))) l (W,e) f IN group_carrier(FST (cohcarrier_h1 N
              (group_carrier(unit_group(integer_mod_ring N))) (W:B
              group,e:R->B->B))) /\
            cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
              N))) l (W,e) (cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) q (W,e) f) =
            cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
              N))) q (W,e) (cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) l (W,e) f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `N:num`;
       `(group_carrier(unit_group(integer_mod_ring N)))`; `q:num`; `W:B
       group`; `e:R->B->B`]
        COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`r:R ring`; `N:num`;
        `(group_carrier(unit_group(integer_mod_ring N)))`; `l:num`; `W:B
        group`; `e:R->B->B`]
        COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[];
      MATCH_MP_TAC COHCARRIER_HECKE_T_COMM_OF_PRIME THEN EXISTS_TAC `r:R
        ring`
        THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c y. c IN ring_carrier r /\ y IN group_carrier(FST (cohcarrier_h1 (N * q
     EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
     group,e:R->B->B)))
          ==> SND (cohcarrier_h1 (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
            group,e:R->B->B)) c y IN group_carrier(FST (cohcarrier_h1 (N * q
            EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
              2))))
            (W:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
      group,e:R->B->B)`; `c:R`] MODULE_HOMOMORPHISM_SCALAR_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `N * q EXP 2`;
    `(group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))`; `l:num`;
    `W:B group`; `e:R->B->B`]
    COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_PAIR_FACTS)
    THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_PAIR_MUL) THEN
  SUBGOAL_THEN
   `cohcarrier_i_deg (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
     (N * q EXP 2)))) 1 x IN group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
     group,e:R->B->B))) /\
    cohcarrier_i_deg (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
      (N * q EXP 2)))) q (cohcarrier_hecke_t N
      (group_carrier(unit_group(integer_mod_ring N))) q (W,e) x) IN
    group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
      group,e:R->B->B))) /\
    cohcarrier_i_deg (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
      (N * q EXP 2)))) (q EXP 2) x IN group_carrier(FST (cohcarrier_h1 (N * q
      EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
      group,e:R->B->B)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `SND (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
    group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 x) IN
    group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
      group,e:R->B->B)))` ASSUME_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL; RING_OF_NUM; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The parabolic classes of the two levels: submodules, stable under T_q,    *)
(* and mapped to each other by the three i_d and the three j_d (COHCARRIER_  *)
(* HECKE_T_MEM_PARABOLIC_HOMS, COHCARRIER_J_DEG_MEM_PARABOLIC_HOMS and the   *)
(* lemma for i_d above).                                                     *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_PARABOLIC_PIECES = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) N q.
     ~(N = 0) /\ ~(q = 0) /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (q EXP 2) /\
     module r (W,e)
     ==> submodule r
          (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (W,e))
          (period_parabolic_homs
             (cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N)))) (W,e)) /\
         submodule r
          (cohcarrier_h1 (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
             (W,e))
          (period_parabolic_homs
             (cohcarrier_gamma_h (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))))
             (W,e)) /\
         (!x. x IN period_parabolic_homs
                    (cohcarrier_gamma_h N
                       (group_carrier(unit_group(integer_mod_ring N))))
                    (W,e)
              ==> cohcarrier_hecke_t N
                    (group_carrier(unit_group(integer_mod_ring N))) q (W,e) x
                  IN period_parabolic_homs
                       (cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring N))))
                       (W,e) /\
                  cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring
                      (N * q EXP 2)))) 1 x
                  IN period_parabolic_homs
                       (cohcarrier_gamma_h (N * q EXP 2)
                          (group_carrier(unit_group(integer_mod_ring
                            (N * q EXP 2))))) (W,e) /\
                  cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring
                      (N * q EXP 2)))) q x
                  IN period_parabolic_homs
                       (cohcarrier_gamma_h (N * q EXP 2)
                          (group_carrier(unit_group(integer_mod_ring
                            (N * q EXP 2))))) (W,e) /\
                  cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring
                      (N * q EXP 2)))) (q EXP 2) x
                  IN period_parabolic_homs
                       (cohcarrier_gamma_h (N * q EXP 2)
                          (group_carrier(unit_group(integer_mod_ring
                            (N * q EXP 2))))) (W,e)) /\
         (!y. y IN period_parabolic_homs
                    (cohcarrier_gamma_h (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring
                         (N * q EXP 2))))) (W,e)
              ==> cohcarrier_j_deg N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring
                      (N * q EXP 2)))) 1 (W,e) y
                  IN period_parabolic_homs
                       (cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring N))))
                       (W,e) /\
                  cohcarrier_j_deg N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring
                      (N * q EXP 2)))) q (W,e) y
                  IN period_parabolic_homs
                       (cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring N))))
                       (W,e) /\
                  cohcarrier_j_deg N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring
                      (N * q EXP 2)))) (q EXP 2) (W,e) y
                  IN period_parabolic_homs
                       (cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring N))))
                       (W,e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N * q EXP 2 = 0) /\ ~(q EXP 2 = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_PERIOD_PARABOLIC_HOMS THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC SUBMODULE_PERIOD_PARABOLIC_HOMS THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_HECKE_T_MEM_PARABOLIC_HOMS THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
      ALL_TAC; ALL_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MLRCOMB_I_DEG_MEM_PARABOLIC_HOMS THEN
    MAP_EVERY EXISTS_TAC
     [`r:R ring`; `N:num`;
      `group_carrier(unit_group(integer_mod_ring N))`] THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ];
    X_GEN_TAC `y:int^2^2->B` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC COHCARRIER_J_DEG_MEM_PARABOLIC_HOMS THEN
    EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* im and jm map parabolic classes to parabolic classes (the first two       *)
(* clauses of the first statement, over any module).                         *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_COMB_MEM_PARABOLIC_HOMS = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) N q f.
     ~(N = 0) /\ ~(q = 0) /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (q EXP 2) /\
     module r (W,e) /\
     f IN period_parabolic_homs
            (cohcarrier_gamma_h N
               (group_carrier(unit_group(integer_mod_ring N)))) (W,e)
     ==> group_mul
          (FST(cohcarrier_h1 (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
             (W,e)))
          (group_div
            (FST(cohcarrier_h1 (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
               (W,e)))
            (SND(cohcarrier_h1 (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
               (W,e))
              (ring_of_num r q)
              (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                1 f))
            (cohcarrier_i_deg (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
              (cohcarrier_hecke_t N
                (group_carrier(unit_group(integer_mod_ring N))) q (W,e) f)))
          (cohcarrier_i_deg (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
            (q EXP 2) f)
         IN period_parabolic_homs
              (cohcarrier_gamma_h (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))))
              (W,e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N:num`; `q:num`]
    MLRCOMB_PARABOLIC_PIECES) THEN
  ASM_REWRITE_TAC[SUBMODULE_GEN] THEN STRIP_TAC THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_SIMP_TAC[RING_OF_NUM]);;

let MLRCOMB_COMB_ADJ_MEM_PARABOLIC_HOMS = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) N q y.
     ~(N = 0) /\ ~(q = 0) /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
     cohcarrier_level_le N (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring N)))
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (q EXP 2) /\
     module r (W,e) /\
     y IN period_parabolic_homs
            (cohcarrier_gamma_h (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))))
            (W,e)
     ==> group_mul
          (FST(cohcarrier_h1 N
             (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
          (group_div
            (FST(cohcarrier_h1 N
               (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
            (SND(cohcarrier_h1 N
               (group_carrier(unit_group(integer_mod_ring N))) (W,e))
              (ring_of_num r q)
              (cohcarrier_j_deg N
                (group_carrier(unit_group(integer_mod_ring N)))
                (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (q EXP 2) (W,e) y))
            (cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) q (W,e)
              (cohcarrier_j_deg N
                (group_carrier(unit_group(integer_mod_ring N)))
                (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                q (W,e) y)))
          (cohcarrier_j_deg N
            (group_carrier(unit_group(integer_mod_ring N)))
            (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
            1 (W,e) y)
         IN period_parabolic_homs
              (cohcarrier_gamma_h N
                 (group_carrier(unit_group(integer_mod_ring N)))) (W,e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N:num`; `q:num`]
    MLRCOMB_PARABOLIC_PIECES) THEN
  ASM_REWRITE_TAC[SUBMODULE_GEN] THEN STRIP_TAC THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_SIMP_TAC[RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* jm o im = (q - 1)((q + 1)^2 - T_q o T_q) on H^1(N), over any module (the  *)
(* fourth clause of the first statement): the nine compositions              *)
(* (COHCARRIER_J_DEG_I_DEG_NINE_IDENTITIES_PRIME) and                        *)
(* MLRCOMB_COMB_ADJ_COMB_ALGEBRA.                                            *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_COMB_ADJ_COMB = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) N q f.
     ~(N = 0) /\ prime q /\ ~(q divides N) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (q EXP 2)) /\
     module r (W,e) /\
     f IN (group_carrier
           (FST(cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (W,e))))
     ==> (group_mul
          (FST(cohcarrier_h1 N
               (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
          (group_div
           (FST(cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
           (SND(cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (W,e))
            (ring_of_num r q)
            (cohcarrier_j_deg N
             (group_carrier(unit_group(integer_mod_ring N)))
             (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
             (q EXP 2) (W,e)
             (group_mul
              (FST(cohcarrier_h1 (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) (W,e)))
              (group_div
               (FST(cohcarrier_h1 (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) (W,e)))
               (SND(cohcarrier_h1 (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) (W,e)) (ring_of_num r q)
                (cohcarrier_i_deg (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP
                 2)))) 1 f))
               (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP
                2)))) q
                (cohcarrier_hecke_t N
                 (group_carrier(unit_group(integer_mod_ring N))) q (W,e)
                 f)))
              (cohcarrier_i_deg (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP
               2)))) (q EXP 2) f))))
           (cohcarrier_hecke_t N
            (group_carrier(unit_group(integer_mod_ring N))) q (W,e)
            (cohcarrier_j_deg N
             (group_carrier(unit_group(integer_mod_ring N)))
             (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
             q (W,e)
             (group_mul
              (FST(cohcarrier_h1 (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) (W,e)))
              (group_div
               (FST(cohcarrier_h1 (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) (W,e)))
               (SND(cohcarrier_h1 (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) (W,e)) (ring_of_num r q)
                (cohcarrier_i_deg (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP
                 2)))) 1 f))
               (cohcarrier_i_deg (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP
                2)))) q
                (cohcarrier_hecke_t N
                 (group_carrier(unit_group(integer_mod_ring N))) q (W,e)
                 f)))
              (cohcarrier_i_deg (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP
               2)))) (q EXP 2) f)))))
          (cohcarrier_j_deg N
           (group_carrier(unit_group(integer_mod_ring N))) (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1
           (W,e)
           (group_mul
            (FST(cohcarrier_h1 (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP
                 2)))) (W,e)))
            (group_div
             (FST(cohcarrier_h1 (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP
                  2)))) (W,e)))
             (SND(cohcarrier_h1 (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP
                  2)))) (W,e)) (ring_of_num r q)
              (cohcarrier_i_deg (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP
               2)))) 1 f))
             (cohcarrier_i_deg (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              q
              (cohcarrier_hecke_t N
               (group_carrier(unit_group(integer_mod_ring N))) q (W,e) f)))
            (cohcarrier_i_deg (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
             (q EXP 2) f)))) =
         (SND(cohcarrier_h1 N
              (group_carrier(unit_group(integer_mod_ring N))) (W,e))
          (ring_sub r (ring_of_num r q) (ring_1 r))
          (group_div
           (FST(cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
           (SND(cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (W,e))
            (ring_pow r (ring_add r (ring_of_num r q) (ring_1 r)) 2) f)
           (cohcarrier_hecke_t N
            (group_carrier(unit_group(integer_mod_ring N))) q (W,e)
            (cohcarrier_hecke_t N
             (group_carrier(unit_group(integer_mod_ring N))) q (W,e) f))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~((q:num) = 0) /\ ~((q:num) EXP 2 = 0) /\ ~(1 = (0:num)) /\
    ~(N * q EXP 2 = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; MULT_EQ_0; PRIME_IMP_NZ] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `FST
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `(cohcarrier_i_deg (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1:
      (int^2^2->B) -> (int^2^2->B))`;
    `(cohcarrier_i_deg (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q:
      (int^2^2->B) -> (int^2^2->B))`;
    `(cohcarrier_i_deg (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (q EXP 2): (int^2^2->B) -> (int^2^2->B))`;
    `cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
     (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1
     (W:B group,e:R->B->B)`;
    `cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
     (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
     (W:B group,e:R->B->B)`;
    `cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
     (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
     (q EXP 2) (W:B group,e:R->B->B)`;
    `cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N)))
     q (W:B group,e:R->B->B)`;
    `ring_of_num (r:R ring) q`] MLRCOMB_COMB_ADJ_COMB_ALGEBRA) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; CARRIER_SUBGROUP_OF; RING_OF_NUM;
                 COHCARRIER_I_DEG_HOMOMORPHISM; COHCARRIER_J_DEG_HOMOMORPHISM;
                 COHCARRIER_HECKE_T_HOMOMORPHISM] THEN
    X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`; `W:B group`; `e:R->B->B`;
                   `x:int^2^2->B`]
      COHCARRIER_J_DEG_I_DEG_NINE_IDENTITIES_PRIME) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_ADD; RING_OF_NUM_1];
    DISCH_THEN(MP_TAC o SPEC `f:int^2^2->B`) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE PAIRING FAMILY (cusp_form_bfam0_block: the body of the                *)
(* antecedent Q1a for one ring).                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The block property at one level M, pointwise: the parabolic classes W0    *)
(* form a submodule that T_l preserves, bp M is additive and homogeneous in  *)
(* each slot on W0, every T_l (l <> 0) is self-adjoint, and the diamonds are *)
(* the identity. The level data are named by equations, as in Q1a.           *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_BFAM0_BLOCK_LEVEL = prove
 (`!(r:R ring) (bp:num->(int^2^2->R)->(int^2^2->R)->R) M (Hm:int->bool)
    (h1a:(int^2^2->R)group#(R->(int^2^2->R)->(int^2^2->R)))
    (W0:(int^2^2->R)->bool).
        cusp_form_bfam0_block r bp /\ ~(M = 0) /\
        Hm = group_carrier(unit_group(integer_mod_ring M)) /\
        h1a = cohcarrier_h1 M Hm (ring_module r) /\
        W0 = period_parabolic_homs (cohcarrier_gamma_h M Hm) (ring_module r)
        ==> W0 subgroup_of FST h1a /\
            (!c x. c IN ring_carrier r /\ x IN W0 ==> SND h1a c x IN W0) /\
            (!x. x IN W0 ==> x IN group_carrier(FST h1a)) /\
            (!l x. ~(l = 0) /\ x IN W0
                   ==> cohcarrier_hecke_t M Hm l (ring_module r) x IN W0) /\
            (!du x. du IN Hm /\ x IN W0
                    ==> cohcarrier_diamond M Hm du x = x) /\
            (!l x y.
                ~(l = 0) /\ x IN W0 /\ y IN W0
                ==> bp M (cohcarrier_hecke_t M Hm l (ring_module r) x) y =
                    bp M x (cohcarrier_hecke_t M Hm l (ring_module r) y)) /\
            (!x y. x IN W0 /\ y IN W0 ==> bp M x y IN ring_carrier r) /\
            (!x. x IN W0 ==> bp M x (group_id(FST h1a)) = ring_0 r) /\
            (!y. y IN W0 ==> bp M (group_id(FST h1a)) y = ring_0 r) /\
            (!x a. x IN W0 /\ a IN W0
                   ==> bp M x (group_inv (FST h1a) a) =
                       ring_neg r (bp M x a)) /\
            (!x a. x IN W0 /\ a IN W0
                   ==> bp M (group_inv (FST h1a) a) x =
                       ring_neg r (bp M a x)) /\
            (!x a b. x IN W0 /\ a IN W0 /\ b IN W0
                     ==> bp M x (group_mul (FST h1a) a b) =
                         ring_add r (bp M x a) (bp M x b)) /\
            (!x a b. x IN W0 /\ a IN W0 /\ b IN W0
                     ==> bp M (group_mul (FST h1a) a b) x =
                         ring_add r (bp M a x) (bp M b x)) /\
            (!x a b. x IN W0 /\ a IN W0 /\ b IN W0
                     ==> bp M x (group_div (FST h1a) a b) =
                         ring_sub r (bp M x a) (bp M x b)) /\
            (!x a b. x IN W0 /\ a IN W0 /\ b IN W0
                     ==> bp M (group_div (FST h1a) a b) x =
                         ring_sub r (bp M a x) (bp M b x)) /\
            (!c x a. c IN ring_carrier r /\ x IN W0 /\ a IN W0
                     ==> bp M x (SND h1a c a) = ring_mul r c (bp M x a)) /\
            (!c x a. c IN ring_carrier r /\ x IN W0 /\ a IN W0
                     ==> bp M (SND h1a c a) x = ring_mul r c (bp M a x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cusp_form_bfam0_block] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "blk" o CONJUNCT1)
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM))))) THEN
  SUBGOAL_THEN `(Hm:int->bool) subgroup_of unit_group(integer_mod_ring M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Hm" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `Hm:int->bool`;
                 `FST(ring_module (r:R ring))`;
                 `SND(ring_module (r:R ring))`]
    SUBMODULE_PERIOD_PARABOLIC_HOMS) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE; SUBMODULE_GEN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:int^2^2->R.
        x IN W0
        ==> x IN group_carrier
              (FST(h1a:(int^2^2->R)group#(R->(int^2^2->R)->(int^2^2->R))))`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET
     (ASSUME `(W0:(int^2^2->R)->bool) subgroup_of
              FST(h1a:(int^2^2->R)group#(R->(int^2^2->R)->(int^2^2->R)))`))
    THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l x:int^2^2->R.
        ~(l = 0) /\ x IN W0
        ==> cohcarrier_hecke_t M Hm l (ring_module (r:R ring)) x IN W0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `Hm:int->bool`; `l:num`;
                   `FST(ring_module (r:R ring))`;
                   `SND(ring_module (r:R ring))`; `x:int^2^2->R`]
      COHCARRIER_HECKE_T_MEM_PARABOLIC_HOMS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!du x:int^2^2->R.
        du IN Hm /\ x IN W0 ==> cohcarrier_diamond M Hm du x = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `FST(ring_module (r:R ring))`;
                   `SND(ring_module (r:R ring))`; `du:int`; `x:int^2^2->R`]
      COHCARRIER_DIAMOND_TOP) THEN
    ASM_SIMP_TAC[PAIR; MODULE_RING_MODULE];
    ALL_TAC] THEN
  REMOVE_THEN "blk" (MP_TAC o SPECL
   [`M:num`; `Hm:int->bool`;
    `FST(h1a:(int^2^2->R)group#(R->(int^2^2->R)->(int^2^2->R)))`;
    `SND(h1a:(int^2^2->R)group#(R->(int^2^2->R)->(int^2^2->R)))`;
    `W0:(int^2^2->R)->bool`]) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 1 cs) THEN
    LABEL_TAC "tadj" (el 4 cs)) THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST(h1a:(int^2^2->R)group#(R->(int^2^2->R)->(int^2^2->R)))`;
    `SND(h1a:(int^2^2->R)group#(R->(int^2^2->R)->(int^2^2->R)))`;
    `W0:(int^2^2->R)->bool`;
    `(bp:num->(int^2^2->R)->(int^2^2->R)->R) M`]
   MLRCOMB_PAIRING_LINEAR_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN USE_THEN "tadj" MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* jm is the adjoint of im for every family bp with the block property (the  *)
(* third clause of the first statement): i_1, i_q, i_(q^2) are adjoint to    *)
(* j_(q^2), j_q, j_1, T_q is self-adjoint, and both slots are linear.        *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_COMB_ADJOINT = prove
 (`!(r:R ring) (bp:num->(int^2^2->R)->(int^2^2->R)->R) N q x y.
     cusp_form_bfam0_block r bp /\ ~(N = 0) /\ ~(q = 0) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (q EXP 2)) /\
     x IN
     (period_parabolic_homs
      (cohcarrier_gamma_h N
       (group_carrier(unit_group(integer_mod_ring N)))) (ring_module r)) /\
     y IN
     (period_parabolic_homs
      (cohcarrier_gamma_h (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))))
      (ring_module r))
     ==> bp N
         (group_mul
          (FST(cohcarrier_h1 N
               (group_carrier(unit_group(integer_mod_ring N)))
               (ring_module r)))
          (group_div
           (FST(cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N)))
                (ring_module r)))
           (SND(cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N)))
                (ring_module r)) (ring_of_num r q)
            (cohcarrier_j_deg N
             (group_carrier(unit_group(integer_mod_ring N)))
             (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
             (q EXP 2) (ring_module r) y))
           (cohcarrier_hecke_t N
            (group_carrier(unit_group(integer_mod_ring N))) q
            (ring_module r)
            (cohcarrier_j_deg N
             (group_carrier(unit_group(integer_mod_ring N)))
             (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
             q (ring_module r) y)))
          (cohcarrier_j_deg N
           (group_carrier(unit_group(integer_mod_ring N))) (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1
           (ring_module r) y)) x =
         bp (N * q EXP 2) y
         (group_mul
          (FST(cohcarrier_h1 (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP
               2)))) (ring_module r)))
          (group_div
           (FST(cohcarrier_h1 (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP
                2)))) (ring_module r)))
           (SND(cohcarrier_h1 (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP
                2)))) (ring_module r)) (ring_of_num r q)
            (cohcarrier_i_deg (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
             1 x))
           (cohcarrier_i_deg (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
            (cohcarrier_hecke_t N
             (group_carrier(unit_group(integer_mod_ring N))) q
             (ring_module r) x)))
          (cohcarrier_i_deg (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
           (q EXP 2) x))`,
  let keep = [0;1;2;3;4;6;7;8;9;10;11;12;13;14;15;16] in
  let degtac d d' =
    USE_THEN "deg" (MP_TAC o SPECL
     [`N:num`; `N * q EXP 2`; `Hm:int->bool`; `Hm2:int->bool`; d; d';
      `W0:(int^2^2->R)->bool`; `W1:(int^2^2->R)->bool`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_EQ];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N * q EXP 2 = 0) /\ ~(q EXP 2 = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `1 * q EXP 2 = (N * q EXP 2) DIV N /\ q * q = (N * q EXP 2) DIV N /\
    q EXP 2 * 1 = (N * q EXP 2) DIV N`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIV_MULT; EXP_2; MULT_CLAUSES]; ALL_TAC] THEN
  mlrcomb_asm `cusp_form_bfam0_block (r:R ring) bp`
   (LABEL_TAC "deg" o CONJUNCT2 o REWRITE_RULE[cusp_form_bfam0_block]) THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(ring_module (r:R ring))`;
                 `SND(ring_module (r:R ring))`; `N:num`; `q:num`]
    MLRCOMB_PARABOLIC_PIECES) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `bp:num->(int^2^2->R)->(int^2^2->R)->R`; `N * q EXP 2`;
    `group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))`;
    `cohcarrier_h1 (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
     (ring_module (r:R ring))`;
    `period_parabolic_homs
     (cohcarrier_gamma_h (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))))
     (ring_module (r:R ring))`]
   MLRCOMB_BFAM0_BLOCK_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) keep)) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `bp:num->(int^2^2->R)->(int^2^2->R)->R`; `N:num`;
    `group_carrier(unit_group(integer_mod_ring N))`;
    `cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (r:R ring))`;
    `period_parabolic_homs
     (cohcarrier_gamma_h N
      (group_carrier(unit_group(integer_mod_ring N))))
     (ring_module (r:R ring))`]
   MLRCOMB_BFAM0_BLOCK_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) keep) THEN
    MP_TAC(ISPECL
     [`q:num`;
      `cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
       (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
       (ring_module (r:R ring)) (y:int^2^2->R)`;
      `x:int^2^2->R`] (el 5 cs))) THEN
  ABBREV_TAC `Hm = group_carrier(unit_group(integer_mod_ring N))` THEN
  ABBREV_TAC
   `Hm2 = group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))` THEN
  ABBREV_TAC
   `W0 = period_parabolic_homs (cohcarrier_gamma_h N Hm)
    (ring_module (r:R ring))` THEN
  ABBREV_TAC
   `W1 = period_parabolic_homs (cohcarrier_gamma_h (N * q EXP 2) Hm2)
    (ring_module (r:R ring))` THEN
  ABBREV_TAC `G1 = FST (cohcarrier_h1 N Hm (ring_module (r:R ring)))` THEN
  ABBREV_TAC `s1 = SND (cohcarrier_h1 N Hm (ring_module (r:R ring)))` THEN
  ABBREV_TAC
   `G2 = FST
    (cohcarrier_h1 (N * q EXP 2) Hm2 (ring_module (r:R ring)))` THEN
  ABBREV_TAC
   `s2 = SND
    (cohcarrier_h1 (N * q EXP 2) Hm2 (ring_module (r:R ring)))` THEN
  SUBGOAL_THEN
   `(cohcarrier_j_deg N Hm (N * q EXP 2) Hm2 (q EXP 2)
     (ring_module (r:R ring)) (y:int^2^2->R)) IN (W0:(int^2^2->R)->bool)
    /\
    (cohcarrier_j_deg N Hm (N * q EXP 2) Hm2 q (ring_module (r:R ring))
     (y:int^2^2->R)) IN W0 /\
    (cohcarrier_j_deg N Hm (N * q EXP 2) Hm2 1 (ring_module (r:R ring))
     (y:int^2^2->R)) IN W0 /\
    (cohcarrier_hecke_t N Hm q (ring_module (r:R ring)) (x:int^2^2->R)) IN
    W0 /\ (cohcarrier_i_deg (N * q EXP 2) Hm2 1 (x:int^2^2->R)) IN
    (W1:(int^2^2->R)->bool) /\
    (cohcarrier_i_deg (N * q EXP 2) Hm2 (q EXP 2) (x:int^2^2->R)) IN W1`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(cohcarrier_hecke_t N Hm q (ring_module (r:R ring))
     (cohcarrier_j_deg N Hm (N * q EXP 2) Hm2 q (ring_module (r:R ring))
      (y:int^2^2->R))) IN (W0:(int^2^2->R)->bool) /\
    (cohcarrier_i_deg (N * q EXP 2) Hm2 q
     (cohcarrier_hecke_t N Hm q (ring_module (r:R ring)) (x:int^2^2->R)))
    IN (W1:(int^2^2->R)->bool) /\
    ((s1:R->(int^2^2->R)->(int^2^2->R)) (ring_of_num (r:R ring) q)
     (cohcarrier_j_deg N Hm (N * q EXP 2) Hm2 (q EXP 2)
      (ring_module (r:R ring)) (y:int^2^2->R))) IN W0 /\
    ((s2:R->(int^2^2->R)->(int^2^2->R)) (ring_of_num (r:R ring) q)
     (cohcarrier_i_deg (N * q EXP 2) Hm2 1 (x:int^2^2->R))) IN W1`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_div (G1:(int^2^2->R)group)
     ((s1:R->(int^2^2->R)->(int^2^2->R)) (ring_of_num (r:R ring) q)
      (cohcarrier_j_deg N Hm (N * q EXP 2) Hm2 (q EXP 2)
       (ring_module (r:R ring)) (y:int^2^2->R)))
     (cohcarrier_hecke_t N Hm q (ring_module (r:R ring))
      (cohcarrier_j_deg N Hm (N * q EXP 2) Hm2 q (ring_module (r:R ring))
       (y:int^2^2->R)))) IN (W0:(int^2^2->R)->bool) /\
    (group_div (G2:(int^2^2->R)group)
     ((s2:R->(int^2^2->R)->(int^2^2->R)) (ring_of_num (r:R ring) q)
      (cohcarrier_i_deg (N * q EXP 2) Hm2 1 (x:int^2^2->R)))
     (cohcarrier_i_deg (N * q EXP 2) Hm2 q
      (cohcarrier_hecke_t N Hm q (ring_module (r:R ring)) (x:int^2^2->R))))
    IN (W1:(int^2^2->R)->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(bp:num->(int^2^2->R)->(int^2^2->R)->R) N
    (cohcarrier_j_deg N Hm (N * q EXP 2) Hm2 (q EXP 2)
     (ring_module (r:R ring)) (y:int^2^2->R)) (x:int^2^2->R) = bp
    (N * q EXP 2) (y:int^2^2->R)
    (cohcarrier_i_deg (N * q EXP 2) Hm2 1 (x:int^2^2->R)) /\
    bp N
    (cohcarrier_j_deg N Hm (N * q EXP 2) Hm2 q (ring_module (r:R ring))
     (y:int^2^2->R))
    (cohcarrier_hecke_t N Hm q (ring_module (r:R ring)) (x:int^2^2->R))
    = bp (N * q EXP 2) (y:int^2^2->R)
    (cohcarrier_i_deg (N * q EXP 2) Hm2 q
     (cohcarrier_hecke_t N Hm q (ring_module (r:R ring)) (x:int^2^2->R))) /\
    bp N
    (cohcarrier_j_deg N Hm (N * q EXP 2) Hm2 1 (ring_module (r:R ring))
     (y:int^2^2->R)) (x:int^2^2->R) = bp (N * q EXP 2) (y:int^2^2->R)
    (cohcarrier_i_deg (N * q EXP 2) Hm2 (q EXP 2) (x:int^2^2->R))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [degtac `1` `q EXP 2`; degtac `q:num` `q:num`; degtac `q EXP 2` `1`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Every element of the Hecke operator subalgebra of level N preserves the   *)
(* parabolic classes and is self-adjoint for a family bp with the block      *)
(* property (the sixth clause of the first statement): induction over the    *)
(* subalgebra; the generators T_l are self-adjoint by the block property,    *)
(* the diamonds are the identity, and the elements of the subalgebra         *)
(* commute.                                                                  *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT = prove
 (`!(r:R ring) (bp:num->(int^2^2->R)->(int^2^2->R)->R) N (sp:num->bool) b.
     cusp_form_bfam0_block r bp /\ ~(N = 0) /\
     b IN ring_carrier
     (cohcarrier_heckedata_op_subalgebra r
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module r)) (cohcarrier_gens N sp)
      (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module r)))
     ==> (!x. x IN
          (period_parabolic_homs
           (cohcarrier_gamma_h N
            (group_carrier(unit_group(integer_mod_ring N))))
           (ring_module r)) ==> b x IN
          (period_parabolic_homs
           (cohcarrier_gamma_h N
            (group_carrier(unit_group(integer_mod_ring N))))
           (ring_module r))) /\
         (!x y. x IN
                (period_parabolic_homs
                 (cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N))))
                 (ring_module r)) /\ y IN
                (period_parabolic_homs
                 (cohcarrier_gamma_h N
                  (group_carrier(unit_group(integer_mod_ring N))))
                 (ring_module r))
                ==> bp N (b x) y = bp N x (b y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SPEC_TAC(`b:(int^2^2->R)->(int^2^2->R)`,
           `b:(int^2^2->R)->(int^2^2->R)`) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `bp:num->(int^2^2->R)->(int^2^2->R)->R`; `N:num`;
    `group_carrier(unit_group(integer_mod_ring N))`;
    `cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (r:R ring))`;
    `period_parabolic_homs
     (cohcarrier_gamma_h N
      (group_carrier(unit_group(integer_mod_ring N))))
     (ring_module (r:R ring))`]
   MLRCOMB_BFAM0_BLOCK_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `module r
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (r:R ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(GEN `gn:num+int` (GEN `f:int^2^2->R` (ISPECL
   [`r:R ring`; `N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
    `sp:num->bool`; `FST(ring_module (r:R ring))`;
    `SND(ring_module (r:R ring))`; `gn:num+int`; `f:int^2^2->R`]
   COHCARRIER_OP_FAMILY_MEM_PARABOLIC_HOMS))) THEN
  MP_TAC(GEN `gn:num+int` (GEN `gn':num+int` (GEN `f:int^2^2->R` (ISPECL
   [`r:R ring`; `N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
    `sp:num->bool`; `FST(ring_module (r:R ring))`;
    `SND(ring_module (r:R ring))`; `gn:num+int`; `gn':num+int`;
    `f:int^2^2->R`] COHCARRIER_OP_FAMILY_COMM)))) THEN
  MP_TAC(GEN `gn:num+int` (ISPECL
   [`r:R ring`; `N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
    `sp:num->bool`; `FST(ring_module (r:R ring))`;
    `SND(ring_module (r:R ring))`; `gn:num+int`]
   COHCARRIER_OP_FAMILY_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE; CARRIER_SUBGROUP_OF] THEN
  ABBREV_TAC `Hm = group_carrier(unit_group(integer_mod_ring N))` THEN
  ABBREV_TAC
   `W0 = period_parabolic_homs (cohcarrier_gamma_h N Hm)
    (ring_module (r:R ring))` THEN
  ABBREV_TAC `G1 = FST (cohcarrier_h1 N Hm (ring_module (r:R ring)))` THEN
  ABBREV_TAC `s1 = SND (cohcarrier_h1 N Hm (ring_module (r:R ring)))` THEN
  SUBGOAL_THEN
   `cohcarrier_h1 N Hm (ring_module (r:R ring)) = (G1,s1)`
  SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G1"; "s1"] THEN REWRITE_TAC[PAIR]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G1:(int^2^2->R)group`;
    `s1:R->(int^2^2->R)->(int^2^2->R)`; `cohcarrier_gens N sp`;
    `cohcarrier_op_family N Hm (ring_module (r:R ring))`]
   MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `tb = cohcarrier_heckedata_op_subalgebra r
    ((G1:(int^2^2->R)group),(s1:R->(int^2^2->R)->(int^2^2->R)))
    (cohcarrier_gens N sp)
    (cohcarrier_op_family N Hm (ring_module (r:R ring)))` THEN
  STRIP_TAC THEN EXPAND_TAC "tb" THEN
  MATCH_MP_TAC MLRCOMB_OP_SUBALGEBRA_INDUCT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `gn:num+int` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM(MP_TAC o check
     (aconv `(gn:num+int) IN cohcarrier_gens N sp` o concl)) THEN
    ASM_REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    X_GEN_TAC `c:R` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ASM_SIMP_TAC[IN_SUBGROUP_ID];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    X_GEN_TAC `a:(int^2^2->R)->(int^2^2->R)` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV];
    MAP_EVERY X_GEN_TAC
     [`a1:(int^2^2->R)->(int^2^2->R)`; `a2:(int^2^2->R)->(int^2^2->R)`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_MUL];
    MAP_EVERY X_GEN_TAC
     [`a1:(int^2^2->R)->(int^2^2->R)`; `a2:(int^2^2->R)->(int^2^2->R)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:int^2^2->R.
          z IN W0
          ==> (a2:(int^2^2->R)->(int^2^2->R))
                ((a1:(int^2^2->R)->(int^2^2->R)) z) = a1 (a2 z)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:int^2^2->R` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`tb:((int^2^2->R)->(int^2^2->R))ring`;
        `a2:(int^2^2->R)->(int^2^2->R)`; `a1:(int^2^2->R)->(int^2^2->R)`]
       RING_MUL_SYM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o C AP_THM `z:int^2^2->R`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* STATEMENT 1.                                                              *)
(* Six clauses over a ring r: im and jm map parabolic classes to parabolic   *)
(* classes; jm is the adjoint of im for the pairing family; jm o im = (q -   *)
(* 1)((q + 1)^2 - T_q o T_q) on H^1(N); im o T_l = T_l o im for every prime  *)
(* l <> q; every element of the Hecke operator subalgebra of level N (any    *)
(* set sp) preserves the parabolic classes and is self-adjoint.              *)
(*                                                                           *)
(* H^1 is cohcarrier_h1 of the full unit group over ring_module r; the       *)
(* parabolic classes are the set period_parabolic_homs (clauses 1, 2 give    *)
(* the memberships); the natural multiples are the scalars ring_of_num r q,  *)
(* and (q - 1), (q + 1)^2 are ring_sub r (ring_of_num r q) (ring_1 r) and    *)
(* ring_pow r (ring_add r (ring_of_num r q) (ring_1 r)) 2, as in the insert  *)
(* clauses of the ladder; the algebra of the operator family is              *)
(* cohcarrier_heckedata_op_subalgebra; the family is cusp_form_bfam0 r       *)
(* (FLT/mf_bfam.ml).                                                         *)
(*                                                                           *)
(* _GEN: for EVERY family bp with cusp_form_bfam0_block r bp, any ring r.    *)
(* The statement itself: for cusp_form_bfam0 r, by the statement Q1a         *)
(* (MLJD_Q1A: existence of a family with the block property for every such   *)
(* ring), in the manner of CUSP_FORM_BFAM_LEVEL_BLOCK.                       *)
(* ========================================================================= *)

let MLRCOMB_LEVEL_RAISING_COMB_PARABOLIC_ADJOINT_COMP_OF_PRIME_GEN = prove
 (`!(r:R ring) (bp:num->(int^2^2->R)->(int^2^2->R)->R) N q.
     cusp_form_bfam0_block r bp /\ ~(N = 0) /\ prime q /\ ~(q divides N) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2))
     ==> (!f. f IN (period_parabolic_homs
                    (cohcarrier_gamma_h N
                     (group_carrier(unit_group(integer_mod_ring N))))
                    (ring_module r))
              ==> (group_mul
                   (FST(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N * q
                        EXP 2)))) (ring_module r)))
                   (group_div
                    (FST(cohcarrier_h1 (N * q EXP 2)
                         (group_carrier(unit_group(integer_mod_ring (N * q
                         EXP 2)))) (ring_module r)))
                    (SND(cohcarrier_h1 (N * q EXP 2)
                         (group_carrier(unit_group(integer_mod_ring (N * q
                         EXP 2)))) (ring_module r)) (ring_of_num r q)
                     (cohcarrier_i_deg (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q EXP
                      2)))) 1 f))
                    (cohcarrier_i_deg (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q EXP
                     2)))) q
                     (cohcarrier_hecke_t N
                      (group_carrier(unit_group(integer_mod_ring N))) q
                      (ring_module r) f)))
                   (cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) (q EXP 2) f))
                  IN (period_parabolic_homs
                      (cohcarrier_gamma_h (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N *
                       q EXP 2))))) (ring_module r))) /\
         (!y. y IN (period_parabolic_homs
                    (cohcarrier_gamma_h (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q EXP
                     2))))) (ring_module r))
              ==> (group_mul
                   (FST(cohcarrier_h1 N
                        (group_carrier(unit_group(integer_mod_ring N)))
                        (ring_module r)))
                   (group_div
                    (FST(cohcarrier_h1 N
                         (group_carrier(unit_group(integer_mod_ring N)))
                         (ring_module r)))
                    (SND(cohcarrier_h1 N
                         (group_carrier(unit_group(integer_mod_ring N)))
                         (ring_module r)) (ring_of_num r q)
                     (cohcarrier_j_deg N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q EXP
                      2)))) (q EXP 2) (ring_module r) y))
                    (cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) q
                     (ring_module r)
                     (cohcarrier_j_deg N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q EXP
                      2)))) q (ring_module r) y)))
                   (cohcarrier_j_deg N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) 1 (ring_module r) y))
                  IN (period_parabolic_homs
                      (cohcarrier_gamma_h N
                       (group_carrier(unit_group(integer_mod_ring N))))
                      (ring_module r))) /\
         (!x y.
            x IN (period_parabolic_homs
                  (cohcarrier_gamma_h N
                   (group_carrier(unit_group(integer_mod_ring N))))
                  (ring_module r)) /\
            y IN (period_parabolic_homs
                  (cohcarrier_gamma_h (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2))))) (ring_module r))
            ==> bp N
                 (group_mul
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r)))
                  (group_div
                   (FST(cohcarrier_h1 N
                        (group_carrier(unit_group(integer_mod_ring N)))
                        (ring_module r)))
                   (SND(cohcarrier_h1 N
                        (group_carrier(unit_group(integer_mod_ring N)))
                        (ring_module r)) (ring_of_num r q)
                    (cohcarrier_j_deg N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q EXP
                     2)))) (q EXP 2) (ring_module r) y))
                   (cohcarrier_hecke_t N
                    (group_carrier(unit_group(integer_mod_ring N))) q
                    (ring_module r)
                    (cohcarrier_j_deg N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q EXP
                     2)))) q (ring_module r) y)))
                  (cohcarrier_j_deg N
                   (group_carrier(unit_group(integer_mod_ring N)))
                   (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) 1 (ring_module r) y))
                 x =
                bp (N * q EXP 2) y
                 (group_mul
                  (FST(cohcarrier_h1 (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N *
                       q EXP 2)))) (ring_module r)))
                  (group_div
                   (FST(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N *
                        q EXP 2)))) (ring_module r)))
                   (SND(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N *
                        q EXP 2)))) (ring_module r)) (ring_of_num r q)
                    (cohcarrier_i_deg (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q
                     EXP 2)))) 1 x))
                   (cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q
                    EXP 2)))) q
                    (cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) q
                     (ring_module r) x)))
                  (cohcarrier_i_deg (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q
                   EXP 2)))) (q EXP 2) x))) /\
         (!f.
            f IN (group_carrier
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r))))
            ==> (group_mul
                 (FST(cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module r)))
                 (group_div
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r)))
                  (SND(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r)) (ring_of_num r q)
                   (cohcarrier_j_deg N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) (q EXP 2) (ring_module r)
                    (group_mul
                     (FST(cohcarrier_h1 (N * q EXP 2)
                          (group_carrier(unit_group(integer_mod_ring (N *
                          q EXP 2)))) (ring_module r)))
                     (group_div
                      (FST(cohcarrier_h1 (N * q EXP 2)
                           (group_carrier(unit_group(integer_mod_ring (N
                           * q EXP 2)))) (ring_module r)))
                      (SND(cohcarrier_h1 (N * q EXP 2)
                           (group_carrier(unit_group(integer_mod_ring (N
                           * q EXP 2)))) (ring_module r))
                       (ring_of_num r q)
                       (cohcarrier_i_deg (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N * q
                        EXP 2)))) 1 f))
                      (cohcarrier_i_deg (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N * q
                       EXP 2)))) q
                       (cohcarrier_hecke_t N
                        (group_carrier(unit_group(integer_mod_ring N))) q
                        (ring_module r) f)))
                     (cohcarrier_i_deg (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q
                      EXP 2)))) (q EXP 2) f))))
                  (cohcarrier_hecke_t N
                   (group_carrier(unit_group(integer_mod_ring N))) q
                   (ring_module r)
                   (cohcarrier_j_deg N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) q (ring_module r)
                    (group_mul
                     (FST(cohcarrier_h1 (N * q EXP 2)
                          (group_carrier(unit_group(integer_mod_ring (N *
                          q EXP 2)))) (ring_module r)))
                     (group_div
                      (FST(cohcarrier_h1 (N * q EXP 2)
                           (group_carrier(unit_group(integer_mod_ring (N
                           * q EXP 2)))) (ring_module r)))
                      (SND(cohcarrier_h1 (N * q EXP 2)
                           (group_carrier(unit_group(integer_mod_ring (N
                           * q EXP 2)))) (ring_module r))
                       (ring_of_num r q)
                       (cohcarrier_i_deg (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N * q
                        EXP 2)))) 1 f))
                      (cohcarrier_i_deg (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N * q
                       EXP 2)))) q
                       (cohcarrier_hecke_t N
                        (group_carrier(unit_group(integer_mod_ring N))) q
                        (ring_module r) f)))
                     (cohcarrier_i_deg (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q
                      EXP 2)))) (q EXP 2) f)))))
                 (cohcarrier_j_deg N
                  (group_carrier(unit_group(integer_mod_ring N)))
                  (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP
                  2)))) 1 (ring_module r)
                  (group_mul
                   (FST(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N * q
                        EXP 2)))) (ring_module r)))
                   (group_div
                    (FST(cohcarrier_h1 (N * q EXP 2)
                         (group_carrier(unit_group(integer_mod_ring (N *
                         q EXP 2)))) (ring_module r)))
                    (SND(cohcarrier_h1 (N * q EXP 2)
                         (group_carrier(unit_group(integer_mod_ring (N *
                         q EXP 2)))) (ring_module r)) (ring_of_num r q)
                     (cohcarrier_i_deg (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q
                      EXP 2)))) 1 f))
                    (cohcarrier_i_deg (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q
                     EXP 2)))) q
                     (cohcarrier_hecke_t N
                      (group_carrier(unit_group(integer_mod_ring N))) q
                      (ring_module r) f)))
                   (cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) (q EXP 2) f)))) =
                (SND(cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (ring_module r))
                 (ring_sub r (ring_of_num r q) (ring_1 r))
                 (group_div
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r)))
                  (SND(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r))
                   (ring_pow r
                    (ring_add r (ring_of_num r q) (ring_1 r)) 2) f)
                  (cohcarrier_hecke_t N
                   (group_carrier(unit_group(integer_mod_ring N))) q
                   (ring_module r)
                   (cohcarrier_hecke_t N
                    (group_carrier(unit_group(integer_mod_ring N))) q
                    (ring_module r) f))))) /\
         (!l f.
            prime l /\ ~(l = q) /\
            f IN (group_carrier
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r))))
            ==> (group_mul
                 (FST(cohcarrier_h1 (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q
                      EXP 2)))) (ring_module r)))
                 (group_div
                  (FST(cohcarrier_h1 (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N * q
                       EXP 2)))) (ring_module r)))
                  (SND(cohcarrier_h1 (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N * q
                       EXP 2)))) (ring_module r)) (ring_of_num r q)
                   (cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) 1
                    (cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) l
                     (ring_module r) f)))
                  (cohcarrier_i_deg (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) q
                   (cohcarrier_hecke_t N
                    (group_carrier(unit_group(integer_mod_ring N))) q
                    (ring_module r)
                    (cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) l
                     (ring_module r) f))))
                 (cohcarrier_i_deg (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP
                  2)))) (q EXP 2)
                  (cohcarrier_hecke_t N
                   (group_carrier(unit_group(integer_mod_ring N))) l
                   (ring_module r) f))) =
                (cohcarrier_hecke_t (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP
                 2)))) l (ring_module r)
                 (group_mul
                  (FST(cohcarrier_h1 (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N *
                       q EXP 2)))) (ring_module r)))
                  (group_div
                   (FST(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N *
                        q EXP 2)))) (ring_module r)))
                   (SND(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N *
                        q EXP 2)))) (ring_module r)) (ring_of_num r q)
                    (cohcarrier_i_deg (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q
                     EXP 2)))) 1 f))
                   (cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q
                    EXP 2)))) q
                    (cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) q
                     (ring_module r) f)))
                  (cohcarrier_i_deg (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q
                   EXP 2)))) (q EXP 2) f)))) /\
         (!(sp:num->bool) b.
            b IN ring_carrier
                  (cohcarrier_heckedata_op_subalgebra r
                   (cohcarrier_h1 N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module r)) (cohcarrier_gens N sp)
                   (cohcarrier_op_family N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module r)))
            ==> (!x. x IN (period_parabolic_homs
                           (cohcarrier_gamma_h N
                            (group_carrier(unit_group(integer_mod_ring N))))
                           (ring_module r))
                     ==> b x IN (period_parabolic_homs
                                 (cohcarrier_gamma_h N
                                  (group_carrier(unit_group(integer_mod_ring
                                  N)))) (ring_module r))) /\
                (!x y.
                   x IN (period_parabolic_homs
                         (cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring
                          N)))) (ring_module r)) /\
                   y IN (period_parabolic_homs
                         (cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring N))))
                         (ring_module r))
                   ==> bp N (b x) y =
                       bp N x (b y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `FST(ring_module (r:R ring))`;
                   `SND(ring_module (r:R ring))`; `N:num`; `q:num`;
                   `f:int^2^2->R`] MLRCOMB_COMB_MEM_PARABOLIC_HOMS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `FST(ring_module (r:R ring))`;
                   `SND(ring_module (r:R ring))`; `N:num`; `q:num`;
                   `y:int^2^2->R`] MLRCOMB_COMB_ADJ_MEM_PARABOLIC_HOMS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MLRCOMB_COMB_ADJOINT THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `f:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `FST(ring_module (r:R ring))`;
                   `SND(ring_module (r:R ring))`; `N:num`; `q:num`;
                   `f:int^2^2->R`] MLRCOMB_COMB_ADJ_COMB) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    MAP_EVERY X_GEN_TAC [`l:num`; `f:int^2^2->R`] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:R ring`; `FST(ring_module (r:R ring))`;
                   `SND(ring_module (r:R ring))`; `N:num`; `q:num`;
                   `l:num`; `f:int^2^2->R`] MLRCOMB_COMB_HECKE_T_COMM) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT THEN
    EXISTS_TAC `sp:num->bool` THEN ASM_REWRITE_TAC[]]);;

let MLRCOMB_LEVEL_RAISING_COMB_PARABOLIC_ADJOINT_COMP_OF_PRIME = prove
 (`!(r:R ring) (p:num) N q.
     integral_domain r /\ ring_char r = 0 /\ local_ring r /\
     prime p /\ ~(p = 2) /\ ~ring_unit r (ring_of_num r p) /\
     ~(N = 0) /\ prime q /\ ~(q divides N) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2))
     ==> (!f. f IN (period_parabolic_homs
                    (cohcarrier_gamma_h N
                     (group_carrier(unit_group(integer_mod_ring N))))
                    (ring_module r))
              ==> (group_mul
                   (FST(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N * q
                        EXP 2)))) (ring_module r)))
                   (group_div
                    (FST(cohcarrier_h1 (N * q EXP 2)
                         (group_carrier(unit_group(integer_mod_ring (N * q
                         EXP 2)))) (ring_module r)))
                    (SND(cohcarrier_h1 (N * q EXP 2)
                         (group_carrier(unit_group(integer_mod_ring (N * q
                         EXP 2)))) (ring_module r)) (ring_of_num r q)
                     (cohcarrier_i_deg (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q EXP
                      2)))) 1 f))
                    (cohcarrier_i_deg (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q EXP
                     2)))) q
                     (cohcarrier_hecke_t N
                      (group_carrier(unit_group(integer_mod_ring N))) q
                      (ring_module r) f)))
                   (cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) (q EXP 2) f))
                  IN (period_parabolic_homs
                      (cohcarrier_gamma_h (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N *
                       q EXP 2))))) (ring_module r))) /\
         (!y. y IN (period_parabolic_homs
                    (cohcarrier_gamma_h (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q EXP
                     2))))) (ring_module r))
              ==> (group_mul
                   (FST(cohcarrier_h1 N
                        (group_carrier(unit_group(integer_mod_ring N)))
                        (ring_module r)))
                   (group_div
                    (FST(cohcarrier_h1 N
                         (group_carrier(unit_group(integer_mod_ring N)))
                         (ring_module r)))
                    (SND(cohcarrier_h1 N
                         (group_carrier(unit_group(integer_mod_ring N)))
                         (ring_module r)) (ring_of_num r q)
                     (cohcarrier_j_deg N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q EXP
                      2)))) (q EXP 2) (ring_module r) y))
                    (cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) q
                     (ring_module r)
                     (cohcarrier_j_deg N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q EXP
                      2)))) q (ring_module r) y)))
                   (cohcarrier_j_deg N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) 1 (ring_module r) y))
                  IN (period_parabolic_homs
                      (cohcarrier_gamma_h N
                       (group_carrier(unit_group(integer_mod_ring N))))
                      (ring_module r))) /\
         (!x y.
            x IN (period_parabolic_homs
                  (cohcarrier_gamma_h N
                   (group_carrier(unit_group(integer_mod_ring N))))
                  (ring_module r)) /\
            y IN (period_parabolic_homs
                  (cohcarrier_gamma_h (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2))))) (ring_module r))
            ==> cusp_form_bfam0 r N
                 (group_mul
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r)))
                  (group_div
                   (FST(cohcarrier_h1 N
                        (group_carrier(unit_group(integer_mod_ring N)))
                        (ring_module r)))
                   (SND(cohcarrier_h1 N
                        (group_carrier(unit_group(integer_mod_ring N)))
                        (ring_module r)) (ring_of_num r q)
                    (cohcarrier_j_deg N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q EXP
                     2)))) (q EXP 2) (ring_module r) y))
                   (cohcarrier_hecke_t N
                    (group_carrier(unit_group(integer_mod_ring N))) q
                    (ring_module r)
                    (cohcarrier_j_deg N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q EXP
                     2)))) q (ring_module r) y)))
                  (cohcarrier_j_deg N
                   (group_carrier(unit_group(integer_mod_ring N)))
                   (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) 1 (ring_module r) y))
                 x =
                cusp_form_bfam0 r (N * q EXP 2) y
                 (group_mul
                  (FST(cohcarrier_h1 (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N *
                       q EXP 2)))) (ring_module r)))
                  (group_div
                   (FST(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N *
                        q EXP 2)))) (ring_module r)))
                   (SND(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N *
                        q EXP 2)))) (ring_module r)) (ring_of_num r q)
                    (cohcarrier_i_deg (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q
                     EXP 2)))) 1 x))
                   (cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q
                    EXP 2)))) q
                    (cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) q
                     (ring_module r) x)))
                  (cohcarrier_i_deg (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q
                   EXP 2)))) (q EXP 2) x))) /\
         (!f.
            f IN (group_carrier
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r))))
            ==> (group_mul
                 (FST(cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module r)))
                 (group_div
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r)))
                  (SND(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r)) (ring_of_num r q)
                   (cohcarrier_j_deg N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) (q EXP 2) (ring_module r)
                    (group_mul
                     (FST(cohcarrier_h1 (N * q EXP 2)
                          (group_carrier(unit_group(integer_mod_ring (N *
                          q EXP 2)))) (ring_module r)))
                     (group_div
                      (FST(cohcarrier_h1 (N * q EXP 2)
                           (group_carrier(unit_group(integer_mod_ring (N
                           * q EXP 2)))) (ring_module r)))
                      (SND(cohcarrier_h1 (N * q EXP 2)
                           (group_carrier(unit_group(integer_mod_ring (N
                           * q EXP 2)))) (ring_module r))
                       (ring_of_num r q)
                       (cohcarrier_i_deg (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N * q
                        EXP 2)))) 1 f))
                      (cohcarrier_i_deg (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N * q
                       EXP 2)))) q
                       (cohcarrier_hecke_t N
                        (group_carrier(unit_group(integer_mod_ring N))) q
                        (ring_module r) f)))
                     (cohcarrier_i_deg (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q
                      EXP 2)))) (q EXP 2) f))))
                  (cohcarrier_hecke_t N
                   (group_carrier(unit_group(integer_mod_ring N))) q
                   (ring_module r)
                   (cohcarrier_j_deg N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) q (ring_module r)
                    (group_mul
                     (FST(cohcarrier_h1 (N * q EXP 2)
                          (group_carrier(unit_group(integer_mod_ring (N *
                          q EXP 2)))) (ring_module r)))
                     (group_div
                      (FST(cohcarrier_h1 (N * q EXP 2)
                           (group_carrier(unit_group(integer_mod_ring (N
                           * q EXP 2)))) (ring_module r)))
                      (SND(cohcarrier_h1 (N * q EXP 2)
                           (group_carrier(unit_group(integer_mod_ring (N
                           * q EXP 2)))) (ring_module r))
                       (ring_of_num r q)
                       (cohcarrier_i_deg (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N * q
                        EXP 2)))) 1 f))
                      (cohcarrier_i_deg (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N * q
                       EXP 2)))) q
                       (cohcarrier_hecke_t N
                        (group_carrier(unit_group(integer_mod_ring N))) q
                        (ring_module r) f)))
                     (cohcarrier_i_deg (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q
                      EXP 2)))) (q EXP 2) f)))))
                 (cohcarrier_j_deg N
                  (group_carrier(unit_group(integer_mod_ring N)))
                  (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP
                  2)))) 1 (ring_module r)
                  (group_mul
                   (FST(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N * q
                        EXP 2)))) (ring_module r)))
                   (group_div
                    (FST(cohcarrier_h1 (N * q EXP 2)
                         (group_carrier(unit_group(integer_mod_ring (N *
                         q EXP 2)))) (ring_module r)))
                    (SND(cohcarrier_h1 (N * q EXP 2)
                         (group_carrier(unit_group(integer_mod_ring (N *
                         q EXP 2)))) (ring_module r)) (ring_of_num r q)
                     (cohcarrier_i_deg (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q
                      EXP 2)))) 1 f))
                    (cohcarrier_i_deg (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q
                     EXP 2)))) q
                     (cohcarrier_hecke_t N
                      (group_carrier(unit_group(integer_mod_ring N))) q
                      (ring_module r) f)))
                   (cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) (q EXP 2) f)))) =
                (SND(cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (ring_module r))
                 (ring_sub r (ring_of_num r q) (ring_1 r))
                 (group_div
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r)))
                  (SND(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r))
                   (ring_pow r
                    (ring_add r (ring_of_num r q) (ring_1 r)) 2) f)
                  (cohcarrier_hecke_t N
                   (group_carrier(unit_group(integer_mod_ring N))) q
                   (ring_module r)
                   (cohcarrier_hecke_t N
                    (group_carrier(unit_group(integer_mod_ring N))) q
                    (ring_module r) f))))) /\
         (!l f.
            prime l /\ ~(l = q) /\
            f IN (group_carrier
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r))))
            ==> (group_mul
                 (FST(cohcarrier_h1 (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q
                      EXP 2)))) (ring_module r)))
                 (group_div
                  (FST(cohcarrier_h1 (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N * q
                       EXP 2)))) (ring_module r)))
                  (SND(cohcarrier_h1 (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N * q
                       EXP 2)))) (ring_module r)) (ring_of_num r q)
                   (cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP
                    2)))) 1
                    (cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) l
                     (ring_module r) f)))
                  (cohcarrier_i_deg (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) q
                   (cohcarrier_hecke_t N
                    (group_carrier(unit_group(integer_mod_ring N))) q
                    (ring_module r)
                    (cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) l
                     (ring_module r) f))))
                 (cohcarrier_i_deg (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP
                  2)))) (q EXP 2)
                  (cohcarrier_hecke_t N
                   (group_carrier(unit_group(integer_mod_ring N))) l
                   (ring_module r) f))) =
                (cohcarrier_hecke_t (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP
                 2)))) l (ring_module r)
                 (group_mul
                  (FST(cohcarrier_h1 (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N *
                       q EXP 2)))) (ring_module r)))
                  (group_div
                   (FST(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N *
                        q EXP 2)))) (ring_module r)))
                   (SND(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N *
                        q EXP 2)))) (ring_module r)) (ring_of_num r q)
                    (cohcarrier_i_deg (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q
                     EXP 2)))) 1 f))
                   (cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q
                    EXP 2)))) q
                    (cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) q
                     (ring_module r) f)))
                  (cohcarrier_i_deg (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q
                   EXP 2)))) (q EXP 2) f)))) /\
         (!(sp:num->bool) b.
            b IN ring_carrier
                  (cohcarrier_heckedata_op_subalgebra r
                   (cohcarrier_h1 N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module r)) (cohcarrier_gens N sp)
                   (cohcarrier_op_family N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module r)))
            ==> (!x. x IN (period_parabolic_homs
                           (cohcarrier_gamma_h N
                            (group_carrier(unit_group(integer_mod_ring N))))
                           (ring_module r))
                     ==> b x IN (period_parabolic_homs
                                 (cohcarrier_gamma_h N
                                  (group_carrier(unit_group(integer_mod_ring
                                  N)))) (ring_module r))) /\
                (!x y.
                   x IN (period_parabolic_homs
                         (cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring
                          N)))) (ring_module r)) /\
                   y IN (period_parabolic_homs
                         (cohcarrier_gamma_h N
                          (group_carrier(unit_group(integer_mod_ring N))))
                         (ring_module r))
                   ==> cusp_form_bfam0 r N (b x) y =
                       cusp_form_bfam0 r N x (b y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJ (INST_TYPE [`:R`,`:L`] MLJD_Q1A)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPECL [`r:R ring`; `p:num`])
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  REWRITE_TAC[GSYM cusp_form_bfam0] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:R ring`; `cusp_form_bfam0 (r:R ring)`; `N:num`; `q:num`]
   MLRCOMB_LEVEL_RAISING_COMB_PARABOLIC_ADJOINT_COMP_OF_PRIME_GEN) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE CORNER STATEMENT: auxiliary facts.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The generators by cases, and the generators T_l of level N as generators  *)
(* of level N q^2 (q in sp, q not dividing N: then l <> q).                  *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_GENS_CASES = prove
 (`!M (sp:num->bool) gn.
     gn IN cohcarrier_gens M sp <=>
     (?l. gn = INL l /\ prime l /\
          (~(l IN sp) /\ ~(l divides M) \/ l divides M)) \/
     (?d. gn = INR d /\
          d IN group_carrier(unit_group(integer_mod_ring M)))`,
  REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]);;

let MLRCOMB_GENS_LEVEL_SQ_UP = prove
 (`!N q (sp:num->bool) l.
     prime q /\ ~(q divides N) /\ q IN sp /\ INL l IN cohcarrier_gens N sp
     ==> INL l IN cohcarrier_gens (N * q EXP 2) sp /\ prime l /\ ~(l = q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum"; distinctness "sum";
              UNWIND_THM1] THEN
  STRIP_TAC THEN
  (SUBGOAL_THEN `~(l:num = q)` ASSUME_TAC THENL
    [ASM_MESON_TAC[]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIVIDES_RMUL]);;

(* ------------------------------------------------------------------------- *)
(* The operator family of a nonzero level M with the full unit group: H^1 is *)
(* a module, the operators are module endomorphisms and commute (COHCARRIER_ *)
(* OP_FAMILY_COMM), and the diamond operators are the identity (COHCARRIER_  *)
(* DIAMOND_TOP).                                                             *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_OP_FAMILY_LEVEL_FACTS = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) M (sp:num->bool).
     ~(M = 0) /\ module r (W,e)
     ==> module r
          (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
             (W,e)) /\
         (!gn. gn IN cohcarrier_gens M sp
               ==> module_homomorphism r
                    (cohcarrier_h1 M
                       (group_carrier(unit_group(integer_mod_ring M))) (W,e),
                     cohcarrier_h1 M
                       (group_carrier(unit_group(integer_mod_ring M))) (W,e))
                    (cohcarrier_op_family M
                       (group_carrier(unit_group(integer_mod_ring M))) (W,e)
                       gn)) /\
         (!gn gn' x.
               gn IN cohcarrier_gens M sp /\ gn' IN cohcarrier_gens M sp /\
               x IN group_carrier(FST(cohcarrier_h1 M
                      (group_carrier(unit_group(integer_mod_ring M))) (W,e)))
               ==> cohcarrier_op_family M
                     (group_carrier(unit_group(integer_mod_ring M))) (W,e) gn
                     (cohcarrier_op_family M
                        (group_carrier(unit_group(integer_mod_ring M))) (W,e)
                        gn' x) =
                   cohcarrier_op_family M
                     (group_carrier(unit_group(integer_mod_ring M))) (W,e) gn'
                     (cohcarrier_op_family M
                        (group_carrier(unit_group(integer_mod_ring M))) (W,e)
                        gn x)) /\
         (!d x.
               INR d IN cohcarrier_gens M sp /\
               x IN group_carrier(FST(cohcarrier_h1 M
                      (group_carrier(unit_group(integer_mod_ring M))) (W,e)))
               ==> cohcarrier_op_family M
                     (group_carrier(unit_group(integer_mod_ring M))) (W,e)
                     (INR d) x = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COHCARRIER_OP_FAMILY_MODULE_HOMOMORPHISM THEN
    EXISTS_TAC `sp:num->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_OP_FAMILY_COMM THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `sp:num->bool`] THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum"; distinctness "sum";
                UNWIND_THM1] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `W:B group`; `e:R->B->B`; `d:int`;
                   `x:int^2^2->B`] COHCARRIER_DIAMOND_TOP) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism pik from the corner ring of the idempotent es i0 of a *)
(* splitting: es i0 is an idempotent of the ring, pik 0 = 0 and pik (es i0)  *)
(* = 1 (the zero and the one of the corner ring are ring_0 and es i0).       *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_CORNER_RESIDUE_FACTS = prove
 (`!(tb:A ring) n (es:num->A) ms i0 (k:K ring) (pik:A->K).
     ihara_idempotent_splitting tb n es ms /\ i0 < n /\
     ring_homomorphism (ihara_corner_ring tb (es i0),k) pik
     ==> es i0 IN ring_carrier tb /\
         ring_mul tb (es i0) (es i0) = es i0 /\
         pik (ring_0 tb) = ring_0 k /\
         pik (es i0) = ring_1 k /\
         pik (ring_mul tb (es i0) (ring_0 tb)) = ring_0 k /\
         pik (ring_mul tb (es i0) (ring_1 tb)) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(es:num->A) i0 IN ring_carrier tb /\
    ring_mul tb (es i0) (es i0) = es i0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [ihara_idempotent_splitting]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID] THEN
  MP_TAC(ISPECL [`tb:A ring`; `(es:num->A) i0`] IHARA_CORNER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ihara_corner_ring (tb:A ring) ((es:num->A) i0)`;
                 `k:K ring`; `pik:A->K`] RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`ihara_corner_ring (tb:A ring) ((es:num->A) i0)`;
                 `k:K ring`; `pik:A->K`] RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The second statement over any module (W,e), without the hypotheses that   *)
(* the twin carries and that are not needed: im maps the corner of es i0 at  *)
(* level N into the corner of es' i0' at level N q^2. The partners for       *)
(* MLRCOMB_CORNER_INTERTWINING: for the generators of level N q^2, T_q -> 0  *)
(* (MLRCOMB_HECKE_T_COMB_EQ_ZERO; both residues are 0), T_l -> T_l for l <>  *)
(* q (MLRCOMB_COMB_HECKE_T_COMM; the residues agree by the hypotheses on     *)
(* thetabar, thetabar'), a diamond -> 1 (the diamonds are the identity; both *)
(* residues are 1); for the generators of level N, T_l -> T_l (l <> q since  *)
(* q is in sp and does not divide N) and a diamond -> 1.                     *)
(* ------------------------------------------------------------------------- *)

let MLRCOMB_LEVEL_RAISING_COMB_MEM_CORNER_SUBMODULE_OF_PRIME_GEN = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) (k:K ring) (kappa:R->K) N q
    (sp:num->bool) (thetabar:num+int->K) (thetabar':num+int->K)
    n (es:num->(int^2^2->B)->(int^2^2->B)) ms i0 pik
    n' (es':num->(int^2^2->B)->(int^2^2->B)) ms' i0' pik' f.
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ q IN sp /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (q EXP 2)) /\
     module r (W,e) /\
     field k /\ ring_homomorphism (r,k) kappa /\
     IMAGE kappa (ring_carrier r) = ring_carrier k /\
     (!l. prime l /\ ~(l IN sp) /\ ~(l divides N * q EXP 2)
          ==> thetabar' (INL l) = thetabar (INL l)) /\
     (!l. prime l /\ l divides N ==> thetabar' (INL l) = thetabar (INL l)) /\
     thetabar' (INL q) = ring_0 k /\
     ihara_idempotent_splitting
      (cohcarrier_heckedata_op_subalgebra r
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
        (W,e)) (cohcarrier_gens N sp)
       (cohcarrier_op_family N
        (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
      n es ms /\
     i0 < n /\
     ring_homomorphism
      (ihara_corner_ring
        (cohcarrier_heckedata_op_subalgebra r
         (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (W,e)) (cohcarrier_gens N sp)
         (cohcarrier_op_family N
          (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
        (es i0),k) pik /\
     (!c. c IN ring_carrier r
          ==> (pik
               (ring_mul
                (cohcarrier_heckedata_op_subalgebra r
                 (cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (W,e))
                 (cohcarrier_gens N sp)
                 (cohcarrier_op_family N
                  (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
                (es i0)
                (RESTRICTION
                 (group_carrier
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (W,e))))
                 (SND(cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (W,e)) c)))) =
              kappa c) /\
     (!gn. gn IN cohcarrier_gens N sp
           ==> (pik
                (ring_mul
                 (cohcarrier_heckedata_op_subalgebra r
                  (cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (W,e))
                  (cohcarrier_gens N sp)
                  (cohcarrier_op_family N
                   (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
                 (es i0)
                 (RESTRICTION
                  (group_carrier
                   (FST(cohcarrier_h1 N
                        (group_carrier(unit_group(integer_mod_ring N)))
                        (W,e))))
                  (cohcarrier_op_family N
                   (group_carrier(unit_group(integer_mod_ring N))) (W,e)
                   gn)))) =
               thetabar gn) /\
     ihara_idempotent_splitting
      (cohcarrier_heckedata_op_subalgebra r
       (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W,e))
       (cohcarrier_gens (N * q EXP 2) sp)
       (cohcarrier_op_family (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W,e)))
      n' es' ms' /\
     i0' < n' /\
     ring_homomorphism
      (ihara_corner_ring
        (cohcarrier_heckedata_op_subalgebra r
         (cohcarrier_h1 (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W,e))
         (cohcarrier_gens (N * q EXP 2) sp)
         (cohcarrier_op_family (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W,e)))
        (es' i0'),k) pik' /\
     (!c. c IN ring_carrier r
          ==> (pik'
               (ring_mul
                (cohcarrier_heckedata_op_subalgebra r
                 (cohcarrier_h1 (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP
                  2)))) (W,e)) (cohcarrier_gens (N * q EXP 2) sp)
                 (cohcarrier_op_family (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP
                  2)))) (W,e))) (es' i0')
                (RESTRICTION
                 (group_carrier
                  (FST(cohcarrier_h1 (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N * q
                       EXP 2)))) (W,e))))
                 (SND(cohcarrier_h1 (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q
                      EXP 2)))) (W,e)) c)))) =
              kappa c) /\
     (!gn. gn IN cohcarrier_gens (N * q EXP 2) sp
           ==> (pik'
                (ring_mul
                 (cohcarrier_heckedata_op_subalgebra r
                  (cohcarrier_h1 (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) (W,e)) (cohcarrier_gens (N * q EXP 2) sp)
                  (cohcarrier_op_family (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) (W,e))) (es' i0')
                 (RESTRICTION
                  (group_carrier
                   (FST(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N * q
                        EXP 2)))) (W,e))))
                  (cohcarrier_op_family (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) (W,e) gn)))) =
               thetabar' gn) /\
     f IN IMAGE (es i0)
           (group_carrier
            (FST(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (W,e))))
     ==> (group_mul
          (FST(cohcarrier_h1 (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
               (W,e)))
          (group_div
           (FST(cohcarrier_h1 (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (W,e)))
           (SND(cohcarrier_h1 (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (W,e)) (ring_of_num r q)
            (cohcarrier_i_deg (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1
             f))
           (cohcarrier_i_deg (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
            (cohcarrier_hecke_t N
             (group_carrier(unit_group(integer_mod_ring N))) q (W,e) f)))
          (cohcarrier_i_deg (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
           (q EXP 2) f))
         IN IMAGE (es' i0')
             (group_carrier
              (FST(cohcarrier_h1 (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) (W,e))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N * q EXP 2 = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  (* The two levels: modules, operators, commutation, diamonds *)
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N:num`;
                 `sp:num->bool`] MLRCOMB_OP_FAMILY_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N * q EXP 2`;
                 `sp:num->bool`] MLRCOMB_OP_FAMILY_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* The residues of 0 and 1 *)
  MP_TAC(ISPECL
   [`cohcarrier_heckedata_op_subalgebra r
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B)) (cohcarrier_gens N sp)
     (cohcarrier_op_family N
      (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `n:num`; `es:num->(int^2^2->B)->(int^2^2->B)`;
    `ms:num->((int^2^2->B)->(int^2^2->B))->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->B)->(int^2^2->B))->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`cohcarrier_heckedata_op_subalgebra r
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B)) (cohcarrier_gens (N * q EXP 2) sp)
     (cohcarrier_op_family (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `n':num`; `es':num->(int^2^2->B)->(int^2^2->B)`;
    `ms':num->((int^2^2->B)->(int^2^2->B))->bool`; `i0':num`; `k:K ring`;
    `pik':((int^2^2->B)->(int^2^2->B))->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* The operations of the two subalgebras on vectors *)
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `cohcarrier_gens N sp`;
    `cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N)))
     (W:B group,e:R->B->B)`]
   MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `cohcarrier_gens (N * q EXP 2) sp`;
    `cohcarrier_op_family (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
     (W:B group,e:R->B->B)`]
   MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* The map w = im *)
  ABBREV_TAC
   `(w:(int^2^2->B)->(int^2^2->B)) =
    \f:int^2^2->B.
       group_mul
       (FST(cohcarrier_h1 (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP
            2)))) (W:B group,e:R->B->B)))
       (group_div
        (FST(cohcarrier_h1 (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP
             2)))) (W:B group,e:R->B->B)))
        (SND(cohcarrier_h1 (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP
             2)))) (W:B group,e:R->B->B)) (ring_of_num r q)
         (cohcarrier_i_deg (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          1 f))
        (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         q
         (cohcarrier_hecke_t N
          (group_carrier(unit_group(integer_mod_ring N))) q
          (W:B group,e:R->B->B) f)))
       (cohcarrier_i_deg (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (q EXP 2) f)` THEN
  SUBGOAL_THEN
   `module_homomorphism r
     ((cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (W:B group,e:R->B->B)),
      (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (W:B group,e:R->B->B)))
     (w:(int^2^2->B)->(int^2^2->B))`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC MLRCOMB_COMB_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th) THEN
    ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_OF_ID
     (CONJUNCT1(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th)))) THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `cohcarrier_gens N sp`;
    `cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N)))
     (W:B group,e:R->B->B)`;
    `FST
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `cohcarrier_gens (N * q EXP 2) sp`;
    `cohcarrier_op_family (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
     (W:B group,e:R->B->B)`;
    `k:K ring`; `kappa:R->K`; `w:(int^2^2->B)->(int^2^2->B)`;
    `n:num`; `es:num->(int^2^2->B)->(int^2^2->B)`;
    `ms:num->((int^2^2->B)->(int^2^2->B))->bool`; `i0:num`;
    `pik:((int^2^2->B)->(int^2^2->B))->K`;
    `n':num`; `es':num->(int^2^2->B)->(int^2^2->B)`;
    `ms':num->((int^2^2->B)->(int^2^2->B))->bool`; `i0':num`;
    `pik':((int^2^2->B)->(int^2^2->B))->K`]
   MLRCOMB_CORNER_INTERTWINING) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `f:int^2^2->B`) THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "w" THEN REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* Partners for the generators of level N q^2 *)
    X_GEN_TAC `gn:num+int` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MLRCOMB_GENS_CASES]) THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))
     (X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))
    THENL
     [ASM_CASES_TAC `l:num = q` THENL
       [UNDISCH_THEN `l:num = q` SUBST_ALL_TAC THEN
        EXISTS_TAC
         `ring_0
          (cohcarrier_heckedata_op_subalgebra r
           (cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N)))
            (W:B group,e:R->B->B)) (cohcarrier_gens N sp)
           (cohcarrier_op_family N
            (group_carrier(unit_group(integer_mod_ring N)))
            (W:B group,e:R->B->B)))` THEN
        REWRITE_TAC[RING_0] THEN CONJ_TAC THENL
         [X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN
          ASM_SIMP_TAC[COHCARRIER_OP_FAMILY] THEN
          EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
          MATCH_MP_TAC MLRCOMB_HECKE_T_COMB_EQ_ZERO THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `INL l IN cohcarrier_gens N sp /\
        (thetabar':num+int->K) (INL l) = (thetabar:num+int->K) (INL l)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(SPECL [`N:num`; `q:num`; `sp:num->bool`; `l:num`]
          MLRCOMB_GENS_LEVEL_SQ) THEN
        ASM_REWRITE_TAC[] THEN
        mlrcomb_asm
         `!l. prime l /\ ~(l IN sp) /\ ~(l divides N * q EXP 2)
              ==> (thetabar':num+int->K) (INL l) =
                  (thetabar:num+int->K) (INL l)` MP_TAC THEN
        mlrcomb_asm
         `!l. prime l /\ l divides N
              ==> (thetabar':num+int->K) (INL l) =
                  (thetabar:num+int->K) (INL l)` MP_TAC THEN
        mlrcomb_asm `prime l` MP_TAC THEN MESON_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC
       `RESTRICTION
        (group_carrier
         (FST(cohcarrier_h1 N
              (group_carrier(unit_group(integer_mod_ring N)))
              (W:B group,e:R->B->B))))
        (cohcarrier_op_family N
         (group_carrier(unit_group(integer_mod_ring N)))
         (W:B group,e:R->B->B) (INL l))` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; COHCARRIER_OP_FAMILY] THEN
        EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC MLRCOMB_COMB_HECKE_T_COMM THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      EXISTS_TAC
       `ring_1
        (cohcarrier_heckedata_op_subalgebra r
         (cohcarrier_h1 N
          (group_carrier(unit_group(integer_mod_ring N)))
          (W:B group,e:R->B->B)) (cohcarrier_gens N sp)
         (cohcarrier_op_family N
          (group_carrier(unit_group(integer_mod_ring N)))
          (W:B group,e:R->B->B)))` THEN
      REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`r:R ring`; `N * q EXP 2`; `sp:num->bool`;
                       `W:B group`; `e:R->B->B`; `d:int`]
          COHCARRIER_OP_FAMILY_DIAMOND_EQ_RING_1) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[]]];
    (* Partners for the generators of level N *)
    X_GEN_TAC `gn:num+int` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MLRCOMB_GENS_CASES]) THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))
    THENL
     [MP_TAC(SPECL [`N:num`; `q:num`; `sp:num->bool`; `l:num`]
        MLRCOMB_GENS_LEVEL_SQ_UP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      EXISTS_TAC
       `RESTRICTION
        (group_carrier
         (FST(cohcarrier_h1 (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP
              2)))) (W:B group,e:R->B->B))))
        (cohcarrier_op_family (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         (W:B group,e:R->B->B) (INL l))` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; COHCARRIER_OP_FAMILY] THEN
      CONV_TAC SYM_CONV THEN EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MLRCOMB_COMB_HECKE_T_COMM THEN ASM_REWRITE_TAC[];
      EXISTS_TAC
       `ring_1
        (cohcarrier_heckedata_op_subalgebra r
         (cohcarrier_h1 (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (W:B group,e:R->B->B)) (cohcarrier_gens (N * q EXP 2) sp)
         (cohcarrier_op_family (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (W:B group,e:R->B->B)))` THEN
      REWRITE_TAC[RING_1] THEN
      X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]]);;

(* ========================================================================= *)
(* THE SECOND STATEMENT: for q not dividing N and q in sp, im maps the       *)
(* corner of the idempotent                                                  *)
(* es i0 of a splitting of the Hecke operator subalgebra of level N into the *)
(* corner of es' i0' at level N q^2, when the residue characters thetabar,   *)
(* thetabar' of the two corners agree away from q and thetabar' (U_q) = 0.   *)
(*                                                                           *)
(* The statement has the form of the twin _of_dvd (the final theorem of      *)
(* FLT/heckedatalevelraise.ml) at the levels N and N q^2: coefficients       *)
(* ring_module r; the residue field is a field k with a surjective ring      *)
(* homomorphism kappa from r; an algebra homomorphism pik of the corner ring *)
(* is a ring homomorphism whose values on the scalars are those of kappa;    *)
(* the corner submodule is the image of es i0 on H^1. The hypotheses         *)
(* local_ring r and the two commutation hypotheses (which are theorems here: *)
(* COHCARRIER_OP_FAMILY_COMM) are kept; the proof does not use them (see     *)
(* _GEN).                                                                    *)
(* ========================================================================= *)

let MLRCOMB_LEVEL_RAISING_COMB_MEM_CORNER_SUBMODULE_OF_PRIME = prove
 (`!(r:R ring) (k:K ring) (kappa:R->K) N q (sp:num->bool)
    (thetabar:num+int->K) (thetabar':num+int->K)
    n (es:num->(int^2^2->R)->(int^2^2->R)) ms i0 pik
    n' (es':num->(int^2^2->R)->(int^2^2->R)) ms' i0' pik' f.
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ q IN sp /\ local_ring r /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q) /\
     (cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (q EXP 2)) /\
     field k /\ ring_homomorphism (r,k) kappa /\
     IMAGE kappa (ring_carrier r) = ring_carrier k /\
     (!gn gn' x.
        gn IN cohcarrier_gens N sp /\ gn' IN cohcarrier_gens N sp /\
        x IN (group_carrier
              (FST(cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N)))
                   (ring_module r))))
        ==> (cohcarrier_op_family N
             (group_carrier(unit_group(integer_mod_ring N)))
             (ring_module r) gn
             (cohcarrier_op_family N
              (group_carrier(unit_group(integer_mod_ring N)))
              (ring_module r) gn' x)) =
            (cohcarrier_op_family N
             (group_carrier(unit_group(integer_mod_ring N)))
             (ring_module r) gn'
             (cohcarrier_op_family N
              (group_carrier(unit_group(integer_mod_ring N)))
              (ring_module r) gn x))) /\
     (!gn gn' x.
        gn IN cohcarrier_gens (N * q EXP 2) sp /\
        gn' IN cohcarrier_gens (N * q EXP 2) sp /\
        x IN (group_carrier
              (FST(cohcarrier_h1 (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) (ring_module r))))
        ==> (cohcarrier_op_family (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
             (ring_module r) gn
             (cohcarrier_op_family (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              (ring_module r) gn' x)) =
            (cohcarrier_op_family (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP
             2)))) (ring_module r) gn'
             (cohcarrier_op_family (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP
              2)))) (ring_module r) gn x))) /\
     (!l. prime l /\ ~(l IN sp) /\ ~(l divides N * q EXP 2)
          ==> thetabar' (INL l) = thetabar (INL l)) /\
     (!l. prime l /\ l divides N ==> thetabar' (INL l) = thetabar (INL l)) /\
     thetabar' (INL q) = ring_0 k /\
     ihara_idempotent_splitting
      (cohcarrier_heckedata_op_subalgebra r
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
        (ring_module r)) (cohcarrier_gens N sp)
       (cohcarrier_op_family N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module r)))
      n es ms /\
     i0 < n /\
     ring_homomorphism
      (ihara_corner_ring
        (cohcarrier_heckedata_op_subalgebra r
         (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (ring_module r)) (cohcarrier_gens N sp)
         (cohcarrier_op_family N
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module r)))
        (es i0),k) pik /\
     (!c. c IN ring_carrier r
          ==> (pik
               (ring_mul
                (cohcarrier_heckedata_op_subalgebra r
                 (cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N)))
                  (ring_module r)) (cohcarrier_gens N sp)
                 (cohcarrier_op_family N
                  (group_carrier(unit_group(integer_mod_ring N)))
                  (ring_module r))) (es i0)
                (RESTRICTION
                 (group_carrier
                  (FST(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module r))))
                 (SND(cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module r)) c)))) =
              kappa c) /\
     (!gn. gn IN cohcarrier_gens N sp
           ==> (pik
                (ring_mul
                 (cohcarrier_heckedata_op_subalgebra r
                  (cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N)))
                   (ring_module r)) (cohcarrier_gens N sp)
                  (cohcarrier_op_family N
                   (group_carrier(unit_group(integer_mod_ring N)))
                   (ring_module r))) (es i0)
                 (RESTRICTION
                  (group_carrier
                   (FST(cohcarrier_h1 N
                        (group_carrier(unit_group(integer_mod_ring N)))
                        (ring_module r))))
                  (cohcarrier_op_family N
                   (group_carrier(unit_group(integer_mod_ring N)))
                   (ring_module r) gn)))) =
               thetabar gn) /\
     ihara_idempotent_splitting
      (cohcarrier_heckedata_op_subalgebra r
       (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (ring_module r)) (cohcarrier_gens (N * q EXP 2) sp)
       (cohcarrier_op_family (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (ring_module r)))
      n' es' ms' /\
     i0' < n' /\
     ring_homomorphism
      (ihara_corner_ring
        (cohcarrier_heckedata_op_subalgebra r
         (cohcarrier_h1 (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (ring_module r)) (cohcarrier_gens (N * q EXP 2) sp)
         (cohcarrier_op_family (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (ring_module r)))
        (es' i0'),k) pik' /\
     (!c. c IN ring_carrier r
          ==> (pik'
               (ring_mul
                (cohcarrier_heckedata_op_subalgebra r
                 (cohcarrier_h1 (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP
                  2)))) (ring_module r))
                 (cohcarrier_gens (N * q EXP 2) sp)
                 (cohcarrier_op_family (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP
                  2)))) (ring_module r))) (es' i0')
                (RESTRICTION
                 (group_carrier
                  (FST(cohcarrier_h1 (N * q EXP 2)
                       (group_carrier(unit_group(integer_mod_ring (N * q
                       EXP 2)))) (ring_module r))))
                 (SND(cohcarrier_h1 (N * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring (N * q
                      EXP 2)))) (ring_module r)) c)))) =
              kappa c) /\
     (!gn. gn IN cohcarrier_gens (N * q EXP 2) sp
           ==> (pik'
                (ring_mul
                 (cohcarrier_heckedata_op_subalgebra r
                  (cohcarrier_h1 (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) (ring_module r))
                  (cohcarrier_gens (N * q EXP 2) sp)
                  (cohcarrier_op_family (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) (ring_module r))) (es' i0')
                 (RESTRICTION
                  (group_carrier
                   (FST(cohcarrier_h1 (N * q EXP 2)
                        (group_carrier(unit_group(integer_mod_ring (N * q
                        EXP 2)))) (ring_module r))))
                  (cohcarrier_op_family (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) (ring_module r) gn)))) =
               thetabar' gn) /\
     f IN IMAGE (es i0)
           (group_carrier
            (FST(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N)))
                 (ring_module r))))
     ==> (group_mul
          (FST(cohcarrier_h1 (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
               (ring_module r)))
          (group_div
           (FST(cohcarrier_h1 (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (ring_module r)))
           (SND(cohcarrier_h1 (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (ring_module r)) (ring_of_num r q)
            (cohcarrier_i_deg (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1
             f))
           (cohcarrier_i_deg (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
            (cohcarrier_hecke_t N
             (group_carrier(unit_group(integer_mod_ring N))) q
             (ring_module r) f)))
          (cohcarrier_i_deg (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
           (q EXP 2) f))
         IN IMAGE (es' i0')
             (group_carrier
              (FST(cohcarrier_h1 (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP
                   2)))) (ring_module r))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `FST(ring_module (r:R ring))`; `SND(ring_module (r:R ring))`;
    `k:K ring`; `kappa:R->K`; `N:num`; `q:num`; `sp:num->bool`;
    `thetabar:num+int->K`; `thetabar':num+int->K`;
    `n:num`; `es:num->(int^2^2->R)->(int^2^2->R)`;
    `ms:num->((int^2^2->R)->(int^2^2->R))->bool`; `i0:num`;
    `pik:((int^2^2->R)->(int^2^2->R))->K`;
    `n':num`; `es':num->(int^2^2->R)->(int^2^2->R)`;
    `ms':num->((int^2^2->R)->(int^2^2->R))->bool`; `i0':num`;
    `pik':((int^2^2->R)->(int^2^2->R))->K`; `f:int^2^2->R`]
   MLRCOMB_LEVEL_RAISING_COMB_MEM_CORNER_SUBMODULE_OF_PRIME_GEN) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_raisecomb_saved_interface;;
type_invention_error := ml_aut_raisecomb_saved_tie;;
