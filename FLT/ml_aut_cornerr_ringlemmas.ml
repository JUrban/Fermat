(* ========================================================================= *)
(* Corners of rings of operators: general lemmas for the ring clauses of the *)
(* corner of level N r at the rung at p (modularity lifting, the automorphic *)
(* side).                                                                    *)
(*                                                                           *)
(* The lemmas are stated for any rings, modules and levels; none of them     *)
(* speaks in the letters of the rung.                                        *)
(*                                                                           *)
(* Section 1, general lemmas:                                                *)
(*   MLCRE_RELATION_ISOMORPHISM: a relation between two rings that is closed *)
(*     under the ring operations, total on both sides and relates 0 only to  *)
(*     0 is the graph of a ring isomorphism.                                 *)
(*   MLCRE_CORNER_SQUARE_ONE: in the corner ring of the idempotent e i of a  *)
(*     splitting, an element u with u u = e i is e i or - e i when 2 is      *)
(*     invertible.                                                           *)
(*   MLCRE_ABELIAN_INV_MUL: the inverse of a product in an abelian group.    *)
(* Section 2:                                                                *)
(*   MLCRE_TWO_COPIES_CORNER_RING: a corner cs of a ring ta of operators     *)
(*     that is the sum j1 gm + j2 gm of two copies of a faithful module gm   *)
(*     over a ring ra, with generators of ra and of ta that FOLLOW each      *)
(*     other (t (j1 m1 + j2 m2) = j1 (a m1) + j2 (a m2) on cs): the corner   *)
(*     ring is isomorphic to ra, and every element of it follows its image.  *)
(* Section 3, topological nilpotence at a class:                             *)
(*   MLCRE_ITER_FIXED_SCALAR: the iterates of y |-> op y - c y at a class    *)
(*     whose scalar multiples op fixes, with 1 - c in an ideal.              *)
(*   MLCRE_EIGENSPACE_IN_CORNER: Hecke data on a finitely generated module   *)
(*     over a noetherian local ring, an idempotent splitting (e, m) of their *)
(*     operator subalgebra and a character pk of the corner ring of e i with *)
(*     the residues res (c g) on the operators: a class at which every       *)
(*     op g - c g is topologically nilpotent lies in the corner of e i.      *)
(* Section 4, the coefficient ring, the levels N and N r, operators on the   *)
(* sum of two images of a level:                                             *)
(*   MLCRE_RING_FACTS, MLCRE_TWO_UNIT: a discrete valuation ring with a      *)
(*     residue map onto a field; 2 is a unit when the residue field has odd  *)
(*     characteristic.                                                       *)
(*   MLCRE_LEVEL_ARITH, MLCRE_LEVEL_LE_OF_SUBGROUP: the arithmetic of the    *)
(*     levels N and N r for an auxiliary prime r.                            *)
(*   MLCRE_CORNER_ISO_FACTS: a module isomorphic to the corner of an         *)
(*     idempotent of the operator subalgebra of H^1, elementwise.            *)
(*   MLCRE_I_DEG_PAIR_HECKE_T: the Hecke operator at q on the sum of two     *)
(*     images of a level under degeneracy maps of degrees prime to q.        *)
(*   MLCRE_FOLLOW_SCALAR, MLCRE_FOLLOW_SIGN, MLCRE_COMPOSE_HOM: operators    *)
(*     that follow a scalar, 1 or -1; a linear map followed by another.      *)
(*   MLCRE_CORNER_SIGN: an operator whose square is the identity on the      *)
(*     corner of a splitting is the identity or minus the identity there,    *)
(*     when the corner ring is faithful on the corner and 2 is invertible.   *)
(*                                                                           *)
(* No theorem of this file has hypotheses. The needs lines follow, with what *)
(* the text cites from each.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 16 theorems of this file are kept.   *)

let ml_aut_cornerr_ringlemmas_saved_tie = !type_invention_error;;

(* The needs lines. Both are used by the text; the cited theorems are named  *)
(* at each line. A fresh load of this file reads every file of the closure   *)
(* of a line under the numeral priorities of a fresh load of that line, so   *)
(* no prioritize call stands between them.                                   *)

(* USED: MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL, MLRCOMB_CORNER_CHARACTER (the  *)
(* maximal ideal m i of a splitting is the kernel of a character of the      *)
(* corner ring of e i).                                                      *)
type_invention_error := false;;
needs "FLT/ml_aut_raisecomb.ml";;

(* USED: MLCR_ITER_RESTRICTION. Its closure has FLT/ml_p_refine_coh.ml       *)
(* (MLRC_RING_SUB_POW_APPLY, MLRC_CORNER_ACTION, MLRC_I_DEG_IN_H1,           *)
(* MLRC_MODULE_HOMOMORPHISM_FACTS) and the files that the text cites: the    *)
(* corners of idempotents (FLT/iharacorner.ml, iharacornerring.ml,           *)
(* iharacornergen.ml), the Hecke data (FLT/heckedata.ml,                     *)
(* heckedatamlprod.ml, heckeinst.ml, heckeopcomm.ml), the degeneracy maps    *)
(* and the Hecke operators (FLT/cohcarrier.ml, cohlevelmaps.ml,              *)
(* cohheckecomm.ml, cohheckecommdvd.ml, auxlevel.ml), residue maps           *)
(* (FLT/artinlocal.ml), powers of ideals (Algebra/completion.ml,             *)
(* ANT/ideal_arith.ml).                                                      *)
type_invention_error := false;;
needs "FLT/ml_aut_cornerr.ml";;

let ml_aut_cornerr_ringlemmas_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Hidden assumptions. A universally quantified implication among the        *)
(* assumptions is used by ASM_REWRITE_TAC and ASM_SIMP_TAC on its own (an    *)
(* instance of it is rewritten to T, a conclusion "x = c" rewrites every     *)
(* term). Such facts are kept in the form I p, which no rewriting touches,   *)
(* and are taken out by name.                                                *)
(* ------------------------------------------------------------------------- *)

let mlcre_hide th = EQ_MP (SYM(ISPEC (concl th) I_THM)) th;;
let mlcre_show th = EQ_MP (ISPEC (rand(concl th)) I_THM) th;;
let MLCRE_HIDE_TAC s th = LABEL_TAC s (mlcre_hide th);;
let MLCRE_USE s ttac = USE_THEN s (ttac o mlcre_show);;

(* ------------------------------------------------------------------------- *)
(* The generalized eigenspace lies in the corner. Hecke data (gens, op) on a *)
(* finitely generated module V over a noetherian local ring r, an idempotent *)
(* splitting (e, m) of their operator subalgebra, a character pk of the      *)
(* corner ring of e i with the residues res a on the scalars and res (c g)   *)
(* on the operators, and a nonzero class x0 of the corner. A class x of V at *)
(* which every op g - c g is topologically nilpotent lies in the corner of   *)
(* e i: each op g - c g lies in m i, the kernel of b |-> pk (e i b)          *)
(* (MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL), the op g and the scalars generate  *)
(* the operator subalgebra, and the criterion                                *)
(* IHARA_MEM_CORNER_OF_POW_SUB_SMUL_IN_IDEAL_POW applies. (The proof does    *)
(* not use the class x0; its two hypotheses are kept in the statement.)      *)
(* ------------------------------------------------------------------------- *)

let MLCRE_EIGENSPACE_IN_CORNER =
  let sct = `\a:R. RESTRICTION (group_carrier (V:M group)) ((so:R->M->M) a)`
  and five = [`r:R ring`; `V:M group`; `so:R->M->M`; `gens:G->bool`;
              `op:G->M->M`] in
  prove
 (`!(r:R ring) mo (k:K ring) res (V:M group) so (gens:G->bool)
    (op:G->M->M) n e m i pk (c:G->R) x0 x.
        local_ring r /\ noetherian_ring r /\ maximal_ideal r mo /\ field k /\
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
        (!g. g IN gens
             ==> c g IN ring_carrier r /\
                 pk (ring_mul
                       (cohcarrier_heckedata_op_subalgebra r (V,so) gens op)
                       (e i) (RESTRICTION (group_carrier V) (op g))) =
                 res (c g)) /\
        x0 IN ihara_corner_submodule (V,I) (e i) /\ ~(x0 = group_id V) /\
        x IN group_carrier V /\
        (!g j. g IN gens
               ==> ?d. ITER d (\y. group_div V (op g y) (so (c g) y)) x IN
                       module_ideal_pow r (V,so) mo j)
        ==> x IN ihara_corner_submodule (V,I) (e i)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `tb = cohcarrier_heckedata_op_subalgebra (r:R ring)
           (V:M group,so:R->M->M) (gens:G->bool) (op:G->M->M)` THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    MAP_EVERY (fun (s,n) -> LABEL_TAC s (el (n - 1) hs))
     ["lr",1; "nr",2; "mx",3; "fk",4; "ep",5; "mr",6; "fg",7; "spl",10;
      "il",11; "pkh",12; "x0c",15; "x0n",16; "xc",17] THEN
    MAP_EVERY (fun (s,n) -> MLCRE_HIDE_TAC s (el (n - 1) hs))
     ["oph",8; "opc",9; "pks",13; "pkg",14; "nil",18]) THEN
  MLCRE_USE "oph" (fun a -> MLCRE_USE "opc" (fun b ->
    MP_TAC(ISPECL five QHL_OP_SUBALGEBRA_FINITE) THEN
    MP_TAC(ISPECL five COHCARRIER_HECKEDATA_OP_SUBALGEBRA) THEN
    MP_TAC(ISPECL five COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ASM_REWRITE_TAC[a; b])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (MLCRE_HIDE_TAC "pv") (K ALL_TAC))) THEN
  DISCH_THEN(LABEL_TAC "img") THEN
  DISCH_THEN(LABEL_TAC "fin") THEN
  USE_THEN "fin"
   (LABEL_TAC "sch" o CONJUNCT1 o REWRITE_RULE[finite_algebra]) THEN
  SUBGOAL_THEN
   `!a:R. a IN ring_carrier r
          ==> RESTRICTION (group_carrier (V:M group)) ((so:R->M->M) a) IN
              ring_carrier (tb:(M->M)ring)`
  (LABEL_TAC "scc") THENL
   [USE_THEN "sch" (MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:G. h IN gens
          ==> RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) h) IN
              ring_carrier (tb:(M->M)ring)`
  (LABEL_TAC "gen") THENL
   [X_GEN_TAC `h:G` THEN DISCH_TAC THEN
    USE_THEN "img" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `poly_var (r:R ring) (h:G)` THEN
    MLCRE_USE "pv" (fun th -> ASM_SIMP_TAC[th; POLY_VAR]);
    ALL_TAC] THEN
  SUBGOAL_THEN `module (tb:(M->M)ring) (V:M group,I)` (LABEL_TAC "mod") THENL
   [MP_TAC(ISPECL [`r:R ring`; `V:M group`; `so:R->M->M`;
                   `IMAGE (op:G->M->M) gens`]
      MODULE_BICOMMUTANT_FAMILY_MODULE) THEN
    MLCRE_USE "oph" (fun a ->
      ASM_REWRITE_TAC[a; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM]) THEN
    ANTS_TAC THENL
     [MLCRE_USE "opc" (fun b -> MESON_TAC[b]); ALL_TAC] THEN
    EXPAND_TAC "tb" THEN
    REWRITE_TAC[cohcarrier_heckedata_op_subalgebra; module_def;
                CONJUNCT2 SUBRING_GENERATED] THEN
    SMT_TAC[REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:M->M) y. a IN ring_carrier tb /\ y IN group_carrier (V:M group)
                 ==> a y IN group_carrier V`
  (LABEL_TAC "act") THENL
   [MP_TAC(ISPECL [`tb:(M->M)ring`; `V:M group`; `I:(M->M)->M->M`]
      MODULE_SMUL) THEN
    ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "spl" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [ihara_idempotent_splitting]) THEN
  SUBGOAL_THEN
   `(e:num->M->M) i IN ring_carrier tb /\ ring_mul tb (e i) (e i) = e i`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:G) y. g IN gens /\ y IN group_carrier (V:M group)
              ==> (op:G->M->M) g y IN group_carrier V`
  (LABEL_TAC "opv") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) g) y IN
      group_carrier V`
    MP_TAC THENL
     [USE_THEN "act" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:R) y. a IN ring_carrier r /\ y IN group_carrier (V:M group)
              ==> (so:R->M->M) a y IN group_carrier V`
  (LABEL_TAC "sov") THENL
   [USE_THEN "mr" (ACCEPT_TAC o MATCH_MP MODULE_SMUL); ALL_TAC] THEN
  SUBGOAL_THEN `!g:G. g IN gens ==> (c:G->R) g IN ring_carrier r`
  (LABEL_TAC "cg") THENL
   [MLCRE_USE "pkg" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:G) d y.
        g IN gens /\ y IN group_carrier (V:M group)
        ==> ring_pow tb
              (ring_sub tb (RESTRICTION (group_carrier V) ((op:G->M->M) g))
                           (RESTRICTION (group_carrier V)
                              ((so:R->M->M) ((c:G->R) g)))) d y =
            ITER d (\z. group_div V (op g z) (so (c g) z)) y`
  (LABEL_TAC "pow") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; `tb:(M->M)ring`; sct; `V:M group`; `so:R->M->M`;
      `RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) g)`;
      `(c:G->R) g`; `d:num`; `y:M`] MLRC_RING_SUB_POW_APPLY) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC MLCR_ITER_RESTRICTION THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:G. g IN gens
          ==> ring_sub tb (RESTRICTION (group_carrier (V:M group))
                             ((op:G->M->M) g))
                          (RESTRICTION (group_carrier V)
                             ((so:R->M->M) ((c:G->R) g))) IN
              (m:num->(M->M)->bool) i`
  (LABEL_TAC "tm") THENL
   [X_GEN_TAC `g:G` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`tb:(M->M)ring`; `n:num`; `e:num->M->M`; `m:num->(M->M)->bool`;
      `i:num`; `k:K ring`; `pk:(M->M)->K`]
     MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      USE_THEN "ep" (MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_epimorphism]) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `y:K`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:R` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `RESTRICTION (group_carrier (V:M group)) ((so:R->M->M) a)` THEN
      MLCRE_USE "pks" (fun ps -> ASM_SIMP_TAC[ps]);
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`tb:(M->M)ring`; `(e:num->M->M) i`; `k:K ring`;
                   `pk:(M->M)->K`] MLRCOMB_CORNER_CHARACTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) g)`;
      `RESTRICTION (group_carrier (V:M group))
         ((so:R->M->M) ((c:G->R) g))`] o
     MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MLCRE_USE "pks" (fun ps -> MLCRE_USE "pkg" (fun pg ->
      ASM_SIMP_TAC[ps; pg])) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:R ring` THEN CONJ_TAC THENL
     [USE_THEN "ep" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[ring_epimorphism]);
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `cl = \t:M->M. (c:G->R)
           (@g. g IN gens /\
                RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) g) =
                t)` THEN
  SUBGOAL_THEN
   `!g0:G. g0 IN gens
           ==> ?g1. g1 IN gens /\
                    RESTRICTION (group_carrier (V:M group))
                      ((op:G->M->M) g1) =
                    RESTRICTION (group_carrier V) (op g0) /\
                    (cl:(M->M)->R) (RESTRICTION (group_carrier V) (op g0)) =
                    (c:G->R) g1`
  (MLCRE_HIDE_TAC "ccd") THENL
   [X_GEN_TAC `g0:G` THEN DISCH_TAC THEN
    EXISTS_TAC
     `@g:G. g IN gens /\
            RESTRICTION (group_carrier (V:M group)) ((op:G->M->M) g) =
            RESTRICTION (group_carrier V) (op g0)` THEN
    EXPAND_TAC "cl" THEN REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `g0:G` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `mo:R->bool`; `tb:(M->M)ring`; sct; `V:M group`;
    `I:(M->M)->M->M`; `so:R->M->M`; `n:num`; `e:num->M->M`;
    `m:num->(M->M)->bool`; `i:num`;
    `IMAGE (\g:G. RESTRICTION (group_carrier (V:M group))
                    ((op:G->M->M) g)) gens`;
    `cl:(M->M)->R`; `x:M`]
   IHARA_MEM_CORNER_OF_POW_SUB_SMUL_IN_IDEAL_POW) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[RESTRICTION];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `(V:M group,so:R->M->M)`; `mo:R->bool`;
                   `w:M`] KRULL_INTERSECTION_LOCAL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; FST];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    EXPAND_TAC "tb" THEN REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN
    REWRITE_TAC[SUBSET_REFL];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g0:G` THEN DISCH_TAC THEN
    MLCRE_USE "ccd" (MP_TAC o SPEC `g0:G`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g1:G` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "rq") SUBST1_TAC))) THEN
    REMOVE_THEN "rq" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `g0:G` THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN
    MLCRE_USE "ccd" (MP_TAC o SPEC `g0:G`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g1:G` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "rq") SUBST1_TAC))) THEN
    REMOVE_THEN "rq" (SUBST1_TAC o SYM) THEN
    MLCRE_USE "nil" (MP_TAC o SPECL [`g1:G`; `j:num`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `d:num` THEN USE_THEN "pow" (fun th -> ASM_SIMP_TAC[th])]);;

(* ========================================================================= *)
(* Section 4. The coefficient ring, the levels N and N r, the corner of      *)
(* level N as a module, operators on the sum of two images of a level.       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A DVR with a residue map onto a field: the ring facts that the cited      *)
(* theorems ask for.                                                         *)
(* ------------------------------------------------------------------------- *)

let MLCRE_RING_FACTS = prove
 (`!(l:B ring) (kf:K ring) pl.
        DVR l /\ residue_map (l,kf) pl /\ field kf
        ==> local_ring l /\ noetherian_ring l /\ integral_domain l /\
            ring_epimorphism (l,kf) pl /\ ring_homomorphism (l,kf) pl /\
            maximal_ideal l (ring_kernel (l,kf) pl) /\
            ring_ideal l (ring_kernel (l,kf) pl) /\
            module_torsion l (ring_module l) =
            {group_id (FST (ring_module l))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `PID (l:B ring) /\ local_ring l /\ noetherian_ring l /\ integral_domain l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (l:B ring)` THEN REWRITE_TAC[DVR] THEN
    SIMP_TAC[PID_IMP_NOETHERIAN_RING; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_epimorphism (l:B ring,kf:K ring) pl` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (l:B ring,kf:K ring) pl` THEN
    SIMP_TAC[residue_map];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,kf:K ring) pl` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_epimorphism (l:B ring,kf:K ring) pl` THEN
    SIMP_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal l (ring_kernel (l:B ring,kf:K ring) pl)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHISM_KERNEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  SUBGOAL_THEN `group_id (FST (ring_module (l:B ring))) = ring_0 l`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_TORSION_RING_MODULE_INTEGRAL_DOMAIN THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A module (Gm,sm) isomorphic by f to the corner of an idempotent of a      *)
(* splitting of the operator subalgebra of H^1 (the corner as a subgroup,    *)
(* with the scalars of H^1): what the isomorphism says elementwise. The      *)
(* proof text is that of MLCR_CORNER_NONZERO (ml_aut_cornerr_build.ml).      *)
(* ------------------------------------------------------------------------- *)

let MLCRE_CORNER_ISO_FACTS = prove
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
            SND(cohcarrier_h1 M H (V,e)))) f
        ==> (!m. m IN group_carrier Gm
                 ==> f m IN IMAGE (es i)
                             (group_carrier(FST(cohcarrier_h1 M H (V,e))))) /\
            (!m. m IN group_carrier Gm
                 ==> f m IN group_carrier(FST(cohcarrier_h1 M H (V,e)))) /\
            (!y. y IN IMAGE (es i)
                        (group_carrier(FST(cohcarrier_h1 M H (V,e))))
                 ==> ?m. m IN group_carrier Gm /\ f m = y) /\
            (!m. m IN group_carrier Gm /\
                 f m = group_id(FST(cohcarrier_h1 M H (V,e)))
                 ==> m = group_id Gm) /\
            (!a m. a IN ring_carrier r /\ m IN group_carrier Gm
                   ==> f (sm a m) = SND(cohcarrier_h1 M H (V,e)) a (f m)) /\
            (!m m'. m IN group_carrier Gm /\ m' IN group_carrier Gm
                    ==> f (group_mul Gm m m') =
                        group_mul (FST(cohcarrier_h1 M H (V,e)))
                          (f m) (f m')) /\
            f (group_id Gm) = group_id(FST(cohcarrier_h1 M H (V,e)))`,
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
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_isomorphism]) THEN
  ASM_SIMP_TAC[module_homomorphism; GROUP_ISOMORPHISM; group_homomorphism;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G1:(int^2^2->B)group`;
    `IMAGE ((es:num->(int^2^2->B)->(int^2^2->B)) i) (group_carrier G1)`]
   SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    ASM SET_TAC[];
    ASM SET_TAC[];
    ASM_SMT_TAC[GROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cornerr_ringlemmas_saved_interface;;
type_invention_error := ml_aut_cornerr_ringlemmas_saved_tie;;
