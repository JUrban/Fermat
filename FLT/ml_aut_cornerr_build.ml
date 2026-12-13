(* ========================================================================= *)
(* The corner of level N r for the rung at p (modularity lifting, the        *)
(* automorphic side): LEMMAS FOR A NONZERO CLASS OF LEVEL N r FROM LEVEL N.  *)
(*                                                                           *)
(* The corner of level N r of the rung at p (COHCARRIER_RUNG_AT_P,           *)
(* FLT/cohrungp.ml) is built from ONE nonzero class of                       *)
(* H^1(Gamma_H0(N r),O) on which the operators T_l, U_q and the diamonds are *)
(* topologically nilpotent after subtraction of lifts of their residues.     *)
(* Such a class is the image under the degeneracy map i_1 of a nonzero class *)
(* of the corner of level N; this file holds lemmas for that. No theorem of  *)
(* this file has hypotheses.                                                 *)
(*                                                                           *)
(* Section 1:                                                                *)
(*   MLCR_CORNER_RING_PROJECTION: x |-> e x is a ring homomorphism onto the  *)
(*     corner ring of an idempotent e.                                       *)
(*   MLCR_I_DEG_ONE_INJECTIVE: i_1 from a level (M,H) to a level (M',H')     *)
(*     above it is injective on H^1 with torsion-free coefficients in        *)
(*     characteristic 0 (j_1 after i_1 is the index).                        *)
(* Section 2:                                                                *)
(*   MLCR_SPLITTING_CHARACTER_NILPOTENT: in an idempotent splitting of the   *)
(*     operator subalgebra of Hecke data with a character pk of the corner   *)
(*     ring of e_i, an operator op g with pk (e_i (op g)) = res c is         *)
(*     topologically nilpotent on the corner after subtraction of c.         *)
(* Section 3:                                                                *)
(*   MLCR_CORNER_NONZERO: the corner is not zero when a nonzero module is    *)
(*     isomorphic to it.                                                     *)
(*                                                                           *)
(* The needs lines follow, with the reason for each.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

let ml_aut_cornerr_build_saved_tie = !type_invention_error;;

(* The needs lines; what the text cites of a file is named at its line (of   *)
(* three of them: nothing). The four other files come first, then the two    *)
(* ml_ files. The three blocks of prioritize calls fix the                   *)
(* numeral priorities under which a fresh load of this file reads the files  *)
(* that the lines after them bring, as fresh loads of those lines read them. *)

(* Nothing of this file is cited by the text below.                          *)
type_invention_error := false;;
needs "FLT/iaavoid.ml";;

(* Nothing of this file is cited by the text below.                          *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/cohparaeis.ml";;
needs "FLT/cohdescent.ml";;

(* Nothing of this file is cited by the text below.                          *)
type_invention_error := false;;
needs "FLT/mf_bfam.ml";;

(* USED: MLRC_RING_SUB_POW_APPLY. Its closure has the files with the         *)
(* degeneracy maps and the Hecke data.                                       *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_p_refine_coh.ml";;

(* USED: MLCR_ITER_RESTRICTION.                                              *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_cornerr.ml";;

let ml_aut_cornerr_build_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Two general lemmas.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Multiplication by an idempotent is a ring homomorphism onto its corner    *)
(* ring.                                                                     *)
(* ------------------------------------------------------------------------- *)

let MLCR_CORNER_RING_PROJECTION = prove
 (`!(B:X ring) e.
        e IN ring_carrier B /\ ring_mul B e e = e
        ==> ring_homomorphism(B,ihara_corner_ring B e) (ring_mul B e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:X ring`; `e:X`] IHARA_CORNER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE; RING_MUL_RZERO; RING_MUL_RID; RING_MUL_RNEG;
               RING_ADD_LDISTRIB; RING_MUL;
               RING_RULE
                `ring_mul B (ring_mul B e x) (ring_mul B e y) =
                 ring_mul B (ring_mul B e e) (ring_mul B x y):X`]);;

(* ========================================================================= *)
(* Section 2. A character of a corner ring and topological nilpotence.       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Hecke data (gens, op) on a finitely generated module V over r, an         *)
(* idempotent splitting (e, m) of their operator subalgebra and a ring       *)
(* homomorphism pk of the corner ring of e i to a field k that is the        *)
(* residue map res on the scalars. If pk (e i (op g)) = res c then op g - c  *)
(* is topologically nilpotent at every class of the corner of e i: the       *)
(* kernel of t |-> pk (e i t) is a maximal ideal that does not contain e i,  *)
(* so it is m i, and the powers of an element of m i send the corner into    *)
(* the powers of the maximal ideal (iharacornerpow.ml).                      *)
(* ------------------------------------------------------------------------- *)

let MLCR_SPLITTING_CHARACTER_NILPOTENT = prove
 (`!(r:R ring) mo (k:K ring) res (V:M group) so (gens:G->bool)
    (op:G->M->M) n e m i pk g c x j.
        noetherian_ring r /\ maximal_ideal r mo /\ field k /\
        ring_epimorphism (r,k) res /\
        module r (V,so) /\ finitely_generated_module r (V,so) /\
        (!g. g IN gens ==> module_homomorphism r ((V,so),(V,so)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x)) /\
        ihara_idempotent_splitting
          (cohcarrier_heckedata_op_subalgebra r (V,so) gens op) n e m /\
        i < n /\
        ring_homomorphism
          (ihara_corner_ring
             (cohcarrier_heckedata_op_subalgebra r (V,so) gens op) (e i),k)
          pk /\
        (!a. a IN ring_carrier r
             ==> pk (ring_mul
                       (cohcarrier_heckedata_op_subalgebra r (V,so) gens op)
                       (e i) (RESTRICTION (group_carrier V) (so a))) =
                 res a) /\
        g IN gens /\ c IN ring_carrier r /\
        pk (ring_mul (cohcarrier_heckedata_op_subalgebra r (V,so) gens op)
                     (e i) (RESTRICTION (group_carrier V) (op g))) = res c /\
        x IN ihara_corner_submodule (V,I) (e i)
        ==> ?d. ITER d (\y. group_div V (op g y) (so c y)) x IN
                module_ideal_pow r (V,so) mo j`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `TT = cohcarrier_heckedata_op_subalgebra (r:R ring)
           (V:M group,so:R->M->M) (gens:G->bool) (op:G->M->M)` THEN
  ABBREV_TAC
   `sc = \a:R. RESTRICTION (group_carrier (V:M group)) ((so:R->M->M) a)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:R. (sc:R->M->M) a = RESTRICTION (group_carrier (V:M group)) (so a)`
  (LABEL_TAC "SCE") THENL
   [EXPAND_TAC "sc" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `V:M group`; `so:R->M->M`; `gens:G->bool`;
                 `op:G->M->M`] QHL_OP_SUBALGEBRA_FINITE) THEN
  MP_TAC(ISPECL [`r:R ring`; `V:M group`; `so:R->M->M`; `gens:G->bool`;
                 `op:G->M->M`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA) THEN
  MP_TAC(ISPECL [`r:R ring`; `V:M group`; `so:R->M->M`; `gens:G->bool`;
                 `op:G->M->M`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "PV") (K ALL_TAC))) THEN
  DISCH_THEN(LABEL_TAC "IMG") THEN
  DISCH_THEN(LABEL_TAC "FIN") THEN
  SUBGOAL_THEN `ring_homomorphism (r:R ring,TT:(M->M)ring) sc`
  (LABEL_TAC "SCH") THENL
   [USE_THEN "FIN" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[finite_algebra]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:R. a IN ring_carrier r
          ==> RESTRICTION (group_carrier (V:M group)) ((so:R->M->M) a) IN
              ring_carrier (TT:(M->M)ring)`
  (LABEL_TAC "SCC") THENL
   [USE_THEN "SCH" (MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "SCE" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:G. h IN gens
          ==> RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) h) IN
              ring_carrier (TT:(M->M)ring)`
  (LABEL_TAC "GEN") THENL
   [X_GEN_TAC `h:G` THEN DISCH_TAC THEN
    USE_THEN "IMG" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `poly_var (r:R ring) (h:G)` THEN
    USE_THEN "PV" (fun th -> ASM_SIMP_TAC[th; POLY_VAR]);
    ALL_TAC] THEN
  SUBGOAL_THEN `module (TT:(M->M)ring) (V:M group,I)` (LABEL_TAC "MOD") THENL
   [MP_TAC(ISPECL [`r:R ring`; `V:M group`; `so:R->M->M`;
                   `IMAGE (op:G->M->M) gens`]
      MODULE_BICOMMUTANT_FAMILY_MODULE) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "TT" THEN
    REWRITE_TAC[cohcarrier_heckedata_op_subalgebra; module_def;
                CONJUNCT2 SUBRING_GENERATED] THEN
    SMT_TAC[REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:M->M) y. a IN ring_carrier TT /\ y IN group_carrier (V:M group)
                 ==> a y IN group_carrier V`
  (LABEL_TAC "ACT") THENL
   [MP_TAC(ISPECL [`TT:(M->M)ring`; `V:M group`; `I:(M->M)->M->M`]
      MODULE_SMUL) THEN
    ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [ihara_idempotent_splitting]) THEN
  SUBGOAL_THEN
   `(e:num->M->M) i IN ring_carrier TT /\ ring_mul TT (e i) (e i) = e i`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:M) IN group_carrier V` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:M) IN ihara_corner_submodule (V,I) ((e:num->M->M) i)` THEN
    REWRITE_TAC[ihara_corner_submodule; IN_IMAGE; I_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:M`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "ACT" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`TT:(M->M)ring`; `(e:num->M->M) i`] IHARA_CORNER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`TT:(M->M)ring`; `(e:num->M->M) i`]
    MLCR_CORNER_RING_PROJECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (TT:(M->M)ring,k:K ring)
      ((pk:(M->M)->K) o ring_mul TT ((e:num->M->M) i))`
  (LABEL_TAC "PH") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ihara_corner_ring (TT:(M->M)ring) ((e:num->M->M) i)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_epimorphism (TT:(M->M)ring,k:K ring)
      ((pk:(M->M)->K) o ring_mul TT ((e:num->M->M) i))`
  (LABEL_TAC "PE") THENL
   [REWRITE_TAC[ring_epimorphism] THEN
    CONJ_TAC THENL [USE_THEN "PH" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [USE_THEN "PH"
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]);
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; o_THM] THEN X_GEN_TAC `y:K` THEN
    DISCH_TAC THEN
    UNDISCH_TAC `ring_epimorphism (r:R ring,k:K ring) res` THEN
    REWRITE_TAC[ring_epimorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:R` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION (group_carrier (V:M group)) ((so:R->M->M) a)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`TT:(M->M)ring`; `k:K ring`;
                 `(pk:(M->M)->K) o ring_mul TT ((e:num->M->M) i)`]
    MAXIMAL_IDEAL_EPIMORPHISM_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `ring_kernel (TT:(M->M)ring,k:K ring)
       ((pk:(M->M)->K) o ring_mul TT ((e:num->M->M) i))` o
    check (fun th -> is_forall(concl th) &&
                     is_imp(snd(dest_forall(concl th))) &&
                     is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(pk:(M->M)->K) ((e:num->M->M) i) = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
     `ring_homomorphism
        (ihara_corner_ring (TT:(M->M)ring) ((e:num->M->M) i),k:K ring)
        pk`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `i':num = i` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:num->M->M) i IN (m:num->(M->M)->bool) i'` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM; o_THM] THEN
    UNDISCH_TAC `field (k:K ring)` THEN REWRITE_TAC[field] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub TT (RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) g))
                (RESTRICTION (group_carrier V) ((so:R->M->M) c)) IN
    (m:num->(M->M)->bool) i`
  (LABEL_TAC "TM") THENL
   [ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    CONJ_TAC THENL [MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "PH" (fun th ->
      MP_TAC(SPECL
       [`RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) g)`;
        `RESTRICTION (group_carrier (V:M group)) ((so:R->M->M) c)`]
       (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
    ASM_SIMP_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_epimorphism (r:R ring,k:K ring) res` THEN
    SIMP_TAC[ring_epimorphism];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    rator(lhs(concl th)) = `m:num->(M->M)->bool`)) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `mo:R->bool`; `TT:(M->M)ring`; `sc:R->M->M`; `n:num`;
    `e:num->M->M`; `m:num->(M->M)->bool`; `i:num`;
    `ring_sub TT (RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) g))
                 (RESTRICTION (group_carrier V) ((so:R->M->M) c))`;
    `V:M group`; `so:R->M->M`; `I:(M->M)->M->M`; `j:num`]
   IHARA_EXISTS_POW_SMUL_CORNER_IN_MODULE_IDEAL_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num` THEN
  DISCH_THEN(MP_TAC o SPEC `x:M`) THEN ASM_REWRITE_TAC[I_THM] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `TT:(M->M)ring`; `sc:R->M->M`; `V:M group`; `so:R->M->M`;
    `RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) g)`; `c:R`;
    `d:num`; `x:M`] MLRC_RING_SUB_POW_APPLY) THEN
  USE_THEN "SCE" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`V:M group`; `so:R->M->M`; `c:R`; `(op:G->M->M) g`;
                 `d:num`; `x:M`] MLCR_ITER_RESTRICTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:M` THEN DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) g) y IN
        group_carrier V`
      MP_TAC THENL
       [USE_THEN "ACT" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[RESTRICTION]];
      SUBGOAL_THEN
       `RESTRICTION (group_carrier (V:M group)) ((so:R->M->M) c) y IN
        group_carrier V`
      MP_TAC THENL
       [USE_THEN "ACT" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[RESTRICTION]]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Section 3. A corner that is not zero.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The corner of an idempotent of a splitting of the operator subalgebra of  *)
(* H^1 is not zero when a nonzero module is isomorphic to it.                *)
(* ------------------------------------------------------------------------- *)

let MLCR_CORNER_NONZERO = prove
 (`!(r:R ring) M (H:int->bool) (S:num->bool) (V:B group) (e:R->B->B)
    n es ms i (Gm:X group) (sm:R->X->X) f.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\
        ihara_idempotent_splitting
          (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 M H (V,e))
             (cohcarrier_gens M S) (cohcarrier_op_family M H (V,e)))
          n es ms /\
        i < n /\
        module_isomorphism r
          ((Gm,sm),
           (subgroup_generated (FST(cohcarrier_h1 M H (V,e)))
              (IMAGE (es i) (group_carrier(FST(cohcarrier_h1 M H (V,e))))),
            SND(cohcarrier_h1 M H (V,e)))) f /\
        ~(group_carrier Gm = {group_id Gm})
        ==> ?x. x IN IMAGE (es i)
                       (group_carrier(FST(cohcarrier_h1 M H (V,e)))) /\
                ~(x = group_id(FST(cohcarrier_h1 M H (V,e))))`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `G1:(int^2^2->B)group`
   (X_CHOOSE_THEN `s1:R->(int^2^2->B)->(int^2^2->B)` ASSUME_TAC)
   (ISPEC `cohcarrier_h1 M (H:int->bool) (V:B group,e:R->B->B)`
      PAIR_SURJECTIVE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `(V:B group,e:R->B->B)`]
    MODULE_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G1:(int^2^2->B)group`;
    `s1:R->(int^2^2->B)->(int^2^2->B)`; `cohcarrier_gens M S`;
    `cohcarrier_op_family M (H:int->bool) (V:B group,e:R->B->B)`]
   QHL_OP_SUBALGEBRA_ELEMENTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `S:num->bool`;
                     `V:B group`; `e:R->B->B`; `g:num+int`]
        COHCARRIER_OP_FAMILY_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `S:num->bool`;
                     `V:B group`; `e:R->B->B`; `g:num+int`; `g':num+int`;
                     `x:int^2^2->B`]
        COHCARRIER_OP_FAMILY_COMM) THEN
      ASM_REWRITE_TAC[FST]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(es:num->(int^2^2->B)->(int^2^2->B)) i` o
    CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[ihara_idempotent_splitting]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o CONJUNCT2) THEN
  SUBGOAL_THEN
   `IMAGE ((es:num->(int^2^2->B)->(int^2^2->B)) i) (group_carrier G1)
    subgroup_of G1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G1:(int^2^2->B)group` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [module_isomorphism]) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM; group_homomorphism;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?m:X. m IN group_carrier Gm /\ ~(m = group_id Gm)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `Gm:X group` GROUP_ID) THEN
    UNDISCH_TAC `~(group_carrier (Gm:X group) = {group_id Gm})` THEN
    SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(f:X->int^2^2->B) m` THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ASM_SMT_TAC[GROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cornerr_build_saved_interface;;
type_invention_error := ml_aut_cornerr_build_saved_tie;;
