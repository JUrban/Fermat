(* ========================================================================= *)
(* The corner of the localized cohomology of Gamma_0(N) over the local       *)
(* anemic Hecke algebra: the multiplicity 2 at every point, the ranks, and   *)
(* the faithful action (modularity lifting, the automorphic side).           *)
(*                                                                           *)
(* Setting: N the level, sp a finite set of primes that contains the primes  *)
(* of N, O a complete discrete valuation ring of characteristic 0 with       *)
(* residue map pl onto the finite field k, theta a character of              *)
(* gamma0_hecke_algebra N sp with values in k, thetabar its extension to all *)
(* generators, Th = hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl   *)
(* theta, Mo = the localized cohomology cohcarrier_ml_at O N top sp k pl     *)
(* thetabar, and a corner realization (eT, bT, n, es, ms, i0, pik, e): an    *)
(* action eT of Th on Mo and an O-linear isomorphism e of Mo onto the corner *)
(* C = es i0 (H^1(Gamma_0(N), O)), which consists of parabolic classes, with *)
(* e (eT (T_l) x) = T_l (e x) for the primes l outside sp. The level is      *)
(* restricted by three hypotheses: (L1) a prime t with t^2 | N has t^3 not   *)
(* dividing N, t <> p and thetabar (INL t) = 0; (L2) thetabar is 1 on the    *)
(* diamonds; (L3) at a prime t that divides N exactly once every newform of  *)
(* a point of Th has t in its level, with the sign thetabar (INL t).         *)
(*                                                                           *)
(* ML_T1_CORNER_MULT (M): for a point (Ap, hAp, chp) of Th in a complete     *)
(* discrete valuation ring and a field of fractions (Fr, jf) of Ap, the      *)
(* classes over Fr in the span of the corner that are eigenclasses of the    *)
(* T_l (l outside sp) at the values of the point have a basis of 2 elements. *)
(* ML_T1_CORNER_RANK (B): for a point piT of Th over O the part of Mo killed *)
(* by the kernel of piT is not 0 and has rank 2, and rank Mo = 2 * rank Th.  *)
(* ML_T1_RUNG_RANK_LE (C): the rank inequality between the eigenspaces of    *)
(* the levels N q^2 and N. ML_T1_CORNER_FAITHFUL (F): an element of Th that  *)
(* kills Mo is 0.                                                            *)
(*                                                                           *)
(* How the proofs go. (M): the point is the system of a newform f0 of a      *)
(* level M0 dividing N (MLPT_POINT_NEWFORM). Over Fr the part of the system  *)
(* in the parabolic classes that the U_q with q^2 | N kill has a basis of    *)
(* 2 * #{d | d divides N DIV M0, no such q divides d} elements (ML_DMULT,    *)
(* MLDM_NILPOTENT_KERNEL); by (L3) the count is 1 (MLCM_COUNT_ONE,           *)
(* MLCM_PART_BASIS). That part is the set of the statement: a class of the   *)
(* set is parabolic and killed by those U_q (ML_T1_CORNER_UQ_AT_POINT); a    *)
(* class of the part is an eigenclass of every generator (T_l by             *)
(* hypothesis, U_q = 0 at q^2 | N, U_q = the sign of f0 at q || N by         *)
(* ML_DSCALAR, the diamonds are the identity) at values that reduce to       *)
(* thetabar, so it lies in the span of the corner (MLCRP_EIGENCLASS_IN_SPAN, *)
(* MLCRE_EIGENSPACE_IN_CORNER). (B), (F): Th acts on C through e; the rank   *)
(* statements MODULE_DIMENSION_POINT_MULTIPLICITY and MODULE_POINT_          *)
(* MULTIPLICITY_FAITHFUL, in the form of the modules of classes (MLCM_RANK_  *)
(* H1), at the points of Th (GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS) with (M) at  *)
(* every point; the result is carried back to Mo along e (MLCM_DIMENSION_    *)
(* TRANSPORT). (C): (B) at the two levels and MLRSQ_MODULAR_LEVEL_SQ.        *)
(*                                                                           *)
(* Section 1: general lemmas. Section 2: the setting. Section 3: (M).        *)
(* Section 4: (B), (F). Section 5: (C).                                      *)
(* The needs lines, with what the text cites from each, follow.              *)
(* ========================================================================= *)

let ml_aut_cornermult_saved_tie = !type_invention_error;;

(* The order of the lines and the numeral priorities set before some of them *)
(* are such that every file of the closure is read as a fresh load of the    *)
(* line that brings it reads it. The last eight lines add no file and name   *)
(* files that the text cites.                                                *)

(* ml_aut_cornerr_ringlemmas.ml: MLCRE_EIGENSPACE_IN_CORNER.                 *)
type_invention_error := false;;
needs "FLT/ml_aut_cornerr_ringlemmas.ml";;
(* ml_aut_cornerhecke.ml: ML_T1_CORNER_UQ_AT_POINT.                          *)
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/ml_aut_cornerhecke.ml";;
(* ml_aut_classcoeff.ml: MLCRP_EIGENCLASS_IN_SPAN, MLCRP_H1_PRODUCT_FORMS,   *)
(* MLCRP_BASIS_TRANSPORT, MLCRP_SPAN_ENDOMORPHISM, MLCRP_PARABOLIC_COEFF_    *)
(* MAP, MLCRP_TRIVIAL_MODULE_DIMENSION.                                      *)
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/ml_aut_classcoeff.ml";;
(* ml_aut_dmult.ml: ML_DMULT, MLDM_NILPOTENT_KERNEL.                         *)
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/ml_aut_dmult.ml";;
(* ml_aut_rungsq.ml: MLRSQ_MODULAR_LEVEL_SQ, MLRSQ_ISO_FACTS,                *)
(* MLRSQ_HECKE_LOCAL_FACTS.                                                  *)
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/ml_aut_rungsq.ml";;
(* ml_p_pointrank.ml: MODULE_DIMENSION_POINT_MULTIPLICITY, MODULE_POINT_     *)
(* MULTIPLICITY_FAITHFUL, MLPR_KERNEL_PART_SUBMODULE.                        *)
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/ml_p_pointrank.ml";;
(* cohcornerlevel.ml: COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE.          *)
type_invention_error := false;;
needs "FLT/cohcornerlevel.ml";;
(* mf_bfam.ml: the constant cusp_form_bfam0 of the statements.               *)
type_invention_error := false;;
needs "FLT/mf_bfam.ml";;
(* ml_aut_t1.ml: ML_T1_RING, MLT1_HECKEDATA, MLT1_H1_BASIS,                  *)
(* MLT1_PARABOLIC_IN_H1.                                                     *)
type_invention_error := false;;
needs "FLT/ml_aut_t1.ml";;
(* ml_p_refine_trace.ml: GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS, _REDUCED_FINITE, *)
(* DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE.                                     *)
type_invention_error := false;;
needs "FLT/ml_p_refine_trace.ml";;
(* ml_aut_mult.ml: ML_DSCALAR.                                               *)
type_invention_error := false;;
needs "FLT/ml_aut_mult.ml";;
(* ml_aut_point.ml: MLPT_POINT_NEWFORM.                                      *)
type_invention_error := false;;
needs "FLT/ml_aut_point.ml";;
(* ml_aut_lift.ml: MLLIFT_COEFF_MAP_IN_H1, MLLIFT_COEFF_MAP_HECKE_T.         *)
type_invention_error := false;;
needs "FLT/ml_aut_lift.ml";;
(* ml_p_refine_coh.ml: MLRC_SUBMODULE_SUBSET, MLRC_SUBMODULE_SUBGROUP.       *)
type_invention_error := false;;
needs "FLT/ml_p_refine_coh.ml";;

let ml_aut_cornermult_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Tools.                                                                    *)
(* ========================================================================= *)

(* The variant of prove that accepts hypotheses (for the theorems that rest  *)
(* on statements of files that are not yet in the tree; it is prove when     *)
(* those statements are theorems).                                           *)

let MLCM_PROVE (t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ -> failwith "MLCM_PROVE: wrong theorem";;

(* A term given as a string, read with the types of the free variables of    *)
(* the goal and of its assumptions (the variables of the statements of this  *)
(* file have long types).                                                    *)

let mlcm_parse_ctx (fvs:term list) (s:string) =
  let ptm,l = (parse_preterm o lex o explode) s in
  if l <> [] then failwith "mlcm_parse_ctx: unparsed input" else
  let env = map (fun v -> let n,ty = dest_var v in n,pretype_of_type ty)
                fvs in
  term_of_preterm(retypecheck env ptm);;

let MLCM_CTX_TAC (ss:string list) (ttac:term list -> tactic) : tactic =
  fun (asl,w) ->
    let fvs = freesl (w::map (concl o snd) asl) in
    ttac (map (mlcm_parse_ctx fvs) ss) (asl,w);;

(* A conjunction (or any of its parts) from a list of facts, up to alpha.    *)

let mlcm_prove_conj (facts:thm list) (tm:term) : thm =
  let rec pc tm =
    try find (fun th -> aconv (concl th) tm) facts
    with Failure _ ->
      if is_conj tm then (let l,r = dest_conj tm in CONJ (pc l) (pc r))
      else failwith ("mlcm_prove_conj: " ^ string_of_term tm) in
  pc tm;;

let MLCM_HYPS_TAC : tactic =
  fun (asl,w) -> ACCEPT_TAC (mlcm_prove_conj (map snd asl) w) (asl,w);;

(* The conjuncts of a theorem as labelled assumptions.                       *)

let MLCM_LABELS (labs:string list) (th:thm) : tactic =
  MAP_EVERY (fun (l,t) -> LABEL_TAC l t) (zip labs (CONJUNCTS th));;

(* The assumption with a given label, handed to a function of theorems.      *)

let MLCM_USE (labs:string list) (f:thm list -> tactic) : tactic =
  fun (asl,w) -> f (map (fun l -> assoc l asl) labs) (asl,w);;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The count behind the multiplicity 2: M0 divides N and every prime that    *)
(* divides N exactly once divides M0. Then 1 is the only divisor of N DIV M0 *)
(* that no prime q with q^2 | N divides. (The twin at a level N r is         *)
(* MLCRP_COUNT of FLT/ml_aut_classcoeff.ml.)                                 *)
(* ------------------------------------------------------------------------- *)

let MLCM_COUNT_ONE = prove
 (`!N M0.
        ~(N = 0) /\ M0 divides N /\
        (!q. prime q /\ q divides N /\ ~(q EXP 2 divides N) ==> q divides M0)
        ==> CARD {d | d divides N DIV M0 /\
                      !q. q IN {q | prime q /\ q EXP 2 divides N}
                          ==> ~(q divides d)} = 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "new"))) THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` (LABEL_TAC "nt")) THEN
  SUBGOAL_THEN `~(M0 = 0) /\ ~(t = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DE_MORGAN_THM; GSYM MULT_EQ_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `N DIV M0 = t` SUBST1_TAC THENL
   [USE_THEN "nt" SUBST1_TAC THEN MATCH_MP_TAC DIV_MULT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{d | d divides t /\
         !q. q IN {q | prime q /\ q EXP 2 divides N} ==> ~(q divides d)} =
    {1}`
  SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_SING]] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_FACTOR) THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(q:num) divides t` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN `(q:num) divides N` ASSUME_TAC THENL
     [USE_THEN "nt" SUBST1_TAC THEN MATCH_MP_TAC DIVIDES_LMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `q EXP 2 divides N` THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(q:num) divides M0` ASSUME_TAC THENL
     [USE_THEN "new" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(q EXP 2 divides N)` THEN REWRITE_TAC[] THEN
    USE_THEN "nt" SUBST1_TAC THEN REWRITE_TAC[EXP_2] THEN
    MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIVIDES_1; DIVIDES_ONE] THEN
    MESON_TAC[PRIME_1]]);;

(* ------------------------------------------------------------------------- *)
(* Two elements of a local ring O with one residue have images under a       *)
(* homomorphism that reflects units whose difference is not a unit.          *)
(* ------------------------------------------------------------------------- *)

let MLCM_RESIDUE_NONUNIT = prove
 (`!(O:B ring) (kf:K ring) pl (Ap:P ring) hAp c0 cf.
        residue_map (O,kf) pl /\ ring_homomorphism (O,Ap) hAp /\
        (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
        c0 IN ring_carrier O /\ cf IN ring_carrier O /\ pl c0 = pl cf
        ==> ~ring_unit Ap (ring_sub Ap (hAp c0) (hAp cf))`,
  REPEAT GEN_TAC THEN INTRO_TAC "res hom un c0 cf eq" THEN
  SUBGOAL_THEN `ring_sub O (c0:B) cf IN ring_carrier O` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub Ap ((hAp:B->P) c0) (hAp cf) = hAp (ring_sub O c0 cf)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "hom" (fun th ->
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  REMOVE_THEN "un" (MP_TAC o SPEC `ring_sub O (c0:B) cf`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `ring_sub O (c0:B) cf`]
    RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "res" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  REWRITE_TAC[ring_epimorphism] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  MATCH_MP_TAC RING_SUB_REFL THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A module structure carried along an isomorphism of the additive groups:   *)
(* if (G,s) is a module over R and (f,gi) are mutually inverse isomorphisms *)
(* of G and G', then a acts on G' as f o s a o gi.                           *)
(* ------------------------------------------------------------------------- *)

let MLCM_MODULE_TRANSPORT = prove
 (`!(R:A ring) (G:X group) s (G':Y group) (f:X->Y) gi.
        module R (G,s) /\ group_isomorphisms (G,G') (f,gi)
        ==> module R (G',(\a y. f (s a (gi y))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_isomorphisms] THEN
  INTRO_TAC "md fh gh gf fg" THEN
  USE_THEN "fh" (STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  USE_THEN "gh" (STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  USE_THEN "md" (fun th -> MAP_EVERY ASSUME_TAC
   [MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_SMUL_MUL th;
    MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_MUL_SMUL th;
    MATCH_MP MODULE_1_SMUL th]) THEN
  REWRITE_TAC[module_def] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:X group`; `G':Y group`]
      ISOMORPHIC_GROUP_ABELIANNESS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[isomorphic_group; group_isomorphism;
                  group_isomorphisms] THEN
      MAP_EVERY EXISTS_TAC [`f:X->Y`; `gi:Y->X`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "md" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP)];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The dimension of a submodule Y0 of a finite free module over a principal  *)
(* ideal domain is the dimension of its image under an injective module      *)
(* homomorphism. (MLCRP_BASIS_TRANSPORT of FLT/ml_aut_classcoeff.ml          *)
(* carries a basis; the submodule has a finite basis by                      *)
(* PID_SUBMODULE_FINITE_BASIS.)                                              *)
(* ------------------------------------------------------------------------- *)

let MLCM_DIMENSION_TRANSPORT = prove
 (`!(r:A ring) (G1:X group) s1 (G2:Y group) s2 (f:X->Y) Y0.
        ~(ring_1 r = ring_0 r) /\ PID r /\
        module r (G1,s1) /\ module r (G2,s2) /\
        (?s. FINITE s /\ module_basis r (G1,s1) s) /\
        module_homomorphism r ((G1,s1),(G2,s2)) f /\
        (!x y. x IN group_carrier G1 /\ y IN group_carrier G1 /\ f x = f y
               ==> x = y) /\
        submodule r (G1,s1) Y0
        ==> module_dimension r (subgroup_generated G2 (IMAGE f Y0),s2) =
            module_dimension r (subgroup_generated G1 Y0,s1)`,
  REPEAT GEN_TAC THEN INTRO_TAC "nz pid m1 m2 (@s. fs bs) hom inj sub" THEN
  SUBGOAL_THEN `submodule r (G2:Y group,s2:A->Y->Y) (IMAGE (f:X->Y) Y0)`
  (LABEL_TAC "sub2") THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(G1:X group,s1:A->X->X)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G1:X group`; `s1:A->X->X`; `s:X->bool`;
                 `Y0:X->bool`] PID_SUBMODULE_FINITE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:X->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fb") (LABEL_TAC "bb"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G1:X group`; `s1:A->X->X`; `G2:Y group`; `s2:A->Y->Y`;
    `f:X->Y`; `Y0:X->bool`; `b:X->bool`; `CARD(b:X->bool)`]
   MLCRP_BASIS_TRANSPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[HAS_SIZE] THEN MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `s1:A->X->X`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_dimension r (subgroup_generated (G1:X group) Y0,s1:A->X->X) =
    CARD (b:X->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULE_DIMENSION_FINITE_BASIS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension r
      (subgroup_generated (G2:Y group) (IMAGE (f:X->Y) Y0),s2:A->Y->Y) =
    CARD (IMAGE f (b:X->bool))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULE_DIMENSION_FINITE_BASIS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Classes and coefficients (the notions of FLT/ml_aut_classcoeff.ml).       *)
(* The span of the changes of coefficients of a set of parabolic classes     *)
(* consists of parabolic classes.                                            *)
(* ------------------------------------------------------------------------- *)

let MLCM_SPAN_PARABOLIC = prove
 (`!(O:A ring) (rk:B ring) rho M (H:int->bool) (cs:(int^2^2->A)->bool).
        H subgroup_of unit_group(integer_mod_ring M) /\
        group_homomorphism
         (ring_additive_group O,ring_additive_group rk) rho /\
        cs SUBSET period_parabolic_homs (cohcarrier_gamma_h M H)
                    (ring_module O)
        ==> module_span rk (cohcarrier_h1 M H (ring_module rk))
              (IMAGE (cohcarrier_coeff_map M H rho) cs) SUBSET
            period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module rk)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`rk:B ring`; `M:num`; `H:int->bool`; `ring_additive_group (rk:B ring)`;
      `ring_mul (rk:B ring)`] SUBMODULE_PERIOD_PARABOLIC_HOMS) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    MATCH_MP_TAC(SET_RULE
     `(s:C->bool) SUBSET t ==> u INTER s SUBSET t`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `f:int^2^2->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLCRP_PARABOLIC_COEFF_MAP THEN EXISTS_TAC `O:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(cs:(int^2^2->A)->bool) SUBSET
      period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module O)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The change of coefficients as a RESTRICTION (the form in which the       *)
(* statements of this file write it).                                        *)

let MLCM_CAST = prove
 (`!M (H:int->bool) (rho:A->B).
        (\y. RESTRICTION (cohcarrier_gamma_h M H) (\x. rho (y x))) =
        cohcarrier_coeff_map M H rho`,
  REWRITE_TAC[FUN_EQ_THM; cohcarrier_coeff_map; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* The rank statements MODULE_DIMENSION_POINT_MULTIPLICITY and MODULE_POINT_ *)
(* MULTIPLICITY_FAITHFUL of FLT/ml_p_pointrank.ml in the form of the         *)
(* modules of classes: gm = Gamma_H(M), the submodule sm inside H^1(M,H;O),  *)
(* ANY action ac of the algebra Tr on sm, the operators thf i l module       *)
(* endomorphisms of H^1 over the point fields. The forms of H^1 inside the   *)
(* product module are MLCRP_H1_PRODUCT_FORMS; the operator of l restricts to *)
(* the span of the classes of sm by MLCRP_SPAN_ENDOMORPHISM.                 *)
(* ------------------------------------------------------------------------- *)

let mlcm_rank_h1_tm =
 `!(O:B ring) (kf:K ring) (pl:B->K) (Tr:X ring) (hT:B->X) M (H:int->bool)
   (sm:(int^2^2->B)->bool) (ac:X->(int^2^2->B)->(int^2^2->B))
   (ls:L->bool) (tl:L->X) dm
   n (Ap:num->P ring) hAp chp (Fr:num->Q ring) jf
   (thf:num->L->(int^2^2->Q)->(int^2^2->Q)).
     H subgroup_of unit_group(integer_mod_ring M) /\
     residue_map (O,kf) pl /\ DVR O /\
     adically_complete O (ring_kernel (O,kf) pl) /\
     FINITE(ring_carrier kf) /\ ring_char O = 0 /\
     ring_homomorphism(O,Tr) hT /\ finite_algebra (O,Tr) hT /\
     (!c x. c IN ring_carrier O /\ x IN ring_carrier Tr /\
            ring_mul Tr (hT c) x = ring_0 Tr
            ==> c = ring_0 O \/ x = ring_0 Tr) /\
     (!i. i < n
          ==> DVR(Ap i) /\
              (?mp. maximal_ideal (Ap i) mp /\
                    adically_complete (Ap i) mp /\
                    FINITE(ring_carrier(quotient_ring (Ap i) mp))) /\
              ring_char(Ap i) = 0 /\
              ring_homomorphism(O,Ap i) (hAp i) /\
              finite_algebra (O,Ap i) (hAp i) /\
              (!c. c IN ring_carrier O /\ ring_unit (Ap i) (hAp i c)
                   ==> ring_unit O c) /\
              ring_homomorphism(Tr,Ap i) (chp i) /\
              (!c. c IN ring_carrier O ==> chp i (hT c) = hAp i c) /\
              (!x. x IN ring_carrier Tr /\ ring_unit (Ap i) (chp i x)
                   ==> ring_unit Tr x)) /\
     (!x. x IN ring_carrier Tr /\
          (!i. i < n ==> chp i x = ring_0 (Ap i))
          ==> x = ring_0 Tr) /\
     (?a. a IN ring_carrier O /\ ~(a = ring_0 O) /\
          !y. (!i. i < n ==> y i IN ring_carrier (Ap i))
              ==> ?x. x IN ring_carrier Tr /\
                      !i. i < n
                          ==> chp i x =
                              ring_mul (Ap i) (hAp i a) (y i)) /\
     submodule O (cohcarrier_h1 M H (ring_module O)) sm /\
     (?b. FINITE b /\
          module_basis O
           (subgroup_generated (FST(cohcarrier_h1 M H (ring_module O))) sm,
            SND(cohcarrier_h1 M H (ring_module O))) b) /\
     module Tr
      (subgroup_generated (FST(cohcarrier_h1 M H (ring_module O))) sm,ac) /\
     (!c y. c IN ring_carrier O /\ y IN sm
            ==> ac (hT c) y = SND(cohcarrier_h1 M H (ring_module O)) c y) /\
     (!l. l IN ls ==> tl l IN ring_carrier Tr) /\
     ring_carrier
      (subring_generated Tr
        (IMAGE hT (ring_carrier O) UNION IMAGE tl ls)) =
     ring_carrier Tr /\
     (!i. i < n
          ==> field_of_fractions (Ap i,Fr i) (jf i) /\
              (!l y. l IN ls /\ y IN sm
                     ==> thf i l
                          (RESTRICTION (cohcarrier_gamma_h M H)
                            (\x. jf i (hAp i (y x)))) =
                         RESTRICTION (cohcarrier_gamma_h M H)
                          (\x. jf i (hAp i (ac (tl l) y x)))) /\
              (!l. l IN ls
                   ==> module_homomorphism (Fr i)
                        (cohcarrier_h1 M H (ring_module (Fr i)),
                         cohcarrier_h1 M H (ring_module (Fr i)))
                        (thf i l)) /\
              ?bf. module_basis (Fr i)
                    (subgroup_generated
                      (FST(cohcarrier_h1 M H (ring_module (Fr i))))
                      {z | z IN module_span (Fr i)
                                 (cohcarrier_h1 M H (ring_module (Fr i)))
                                 (IMAGE (\y. RESTRICTION
                                              (cohcarrier_gamma_h M H)
                                              (\x. jf i (hAp i (y x))))
                                        sm) /\
                           !l. l IN ls
                               ==> thf i l z =
                                   SND(cohcarrier_h1 M H
                                        (ring_module (Fr i)))
                                      (jf i (chp i (tl l))) z},
                     SND(cohcarrier_h1 M H (ring_module (Fr i)))) bf /\
                   bf HAS_SIZE dm)
     ==> module_dimension O
          (subgroup_generated (FST(cohcarrier_h1 M H (ring_module O))) sm,
           SND(cohcarrier_h1 M H (ring_module O))) =
         dm * module_dimension O (algebra_module (O,Tr) hT) /\
         (!pt. ring_homomorphism(Tr,O) pt /\
               (!c. c IN ring_carrier O ==> pt(hT c) = c)
               ==> module_dimension O
                    (subgroup_generated
                      (FST(cohcarrier_h1 M H (ring_module O)))
                      {y | y IN sm /\
                           !a. a IN ring_kernel (Tr,O) pt
                               ==> ac a y =
                                   group_id
                                    (FST(cohcarrier_h1 M H
                                          (ring_module O)))},
                     SND(cohcarrier_h1 M H (ring_module O))) = dm) /\
         (~(dm = 0)
          ==> !a. a IN ring_carrier Tr /\
                  (!y. y IN sm
                       ==> ac a y =
                           group_id(FST(cohcarrier_h1 M H (ring_module O))))
                  ==> a = ring_0 Tr)`;;

(* The two statements of FLT/ml_p_pointrank.ml at gm = Gamma_H(M), and       *)
(* their hypothesis on the points (the last conjunct of the antecedent).     *)

let mlcm_rank_args =
  [`O:B ring`; `kf:K ring`; `pl:B->K`; `Tr:X ring`; `hT:B->X`;
   `cohcarrier_gamma_h M H`; `sm:(int^2^2->B)->bool`;
   `ac:X->(int^2^2->B)->(int^2^2->B)`; `ls:L->bool`; `tl:L->X`; `dm:num`;
   `n:num`; `Ap:num->P ring`; `hAp:num->B->P`; `chp:num->X->P`;
   `Fr:num->Q ring`; `jf:num->P->Q`;
   `thf:num->L->(int^2^2->Q)->(int^2^2->Q)`];;

let mlcm_rank_i1 = ISPECL mlcm_rank_args MODULE_DIMENSION_POINT_MULTIPLICITY
and mlcm_rank_i2 = ISPECL mlcm_rank_args MODULE_POINT_MULTIPLICITY_FAITHFUL;;

let mlcm_rank_ppm = el 17 (conjuncts(lhand(concl mlcm_rank_i1)));;

(* The hypotheses with labels; the forms of H^1(O) in the product module.    *)

let mlcm_rank_tac_1 : tactic =
  REPEAT GEN_TAC THEN
  INTRO_TAC ("hsub res dvr cpl fin ch0 hom fa tf pts inj cond sub bas md " ^
             "act tlc gen pp") THEN
  USE_THEN "hsub" (fun th ->
    let cl = CONJUNCTS(MATCH_MP (ISPEC `O:B ring` MLCRP_H1_PRODUCT_FORMS)
                                th) in
    LABEL_TAC "e1" (SYM(el 0 cl)) THEN LABEL_TAC "e3" (SYM(el 1 cl)) THEN
    LABEL_TAC "f3" (el 2 cl) THEN LABEL_TAC "f5" (el 4 cl)) THEN
  USE_THEN "sub" (fun th ->
    LABEL_TAC "smsub" (MATCH_MP MLRC_SUBMODULE_SUBSET th) THEN
    LABEL_TAC "smsg" (MATCH_MP MLRC_SUBMODULE_SUBGROUP th)) THEN
  USE_THEN "f3" (fun th -> USE_THEN "smsub" (fun ss ->
    LABEL_TAC "e2" (SYM(MATCH_MP th ss)))) THEN
  USE_THEN "f5" (fun th -> USE_THEN "sub" (fun ss ->
    LABEL_TAC "subpm" (MATCH_MP th ss))) THEN
  USE_THEN "smsg" (LABEL_TAC "csm" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP);;

(* The hypothesis on the point i in the product module, first part: the      *)
(* facts of the point, the forms of H^1 over Fr i, the set s of the classes  *)
(* of sm over Fr i.                                                          *)

let mlcm_rank_tac_2a : tactic =
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "pp" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MLCM_LABELS ["p1"; "p2"; "p3"; "p4"]) THEN
  USE_THEN "pts" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "ahom" (el 3 (CONJUNCTS th))) THEN
  USE_THEN "p1" (LABEL_TAC "jhom" o el 3 o CONJUNCTS o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ring_additive_group (O:B ring),
      ring_additive_group ((Fr:num->Q ring) i))
     (\v. (jf:num->P->Q) i ((hAp:num->B->P) i v))`
  (LABEL_TAC "jhg") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    MP_TAC(ISPECL
     [`O:B ring`; `(Ap:num->P ring) i`; `(Fr:num->Q ring) i`;
      `(hAp:num->B->P) i`; `(jf:num->P->Q) i`]
     RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  USE_THEN "hsub" (fun th ->
    let cl = CONJUNCTS(MATCH_MP
      (ISPEC `(Fr:num->Q ring) i` MLCRP_H1_PRODUCT_FORMS) th) in
    LABEL_TAC "q1" (SYM(el 0 cl)) THEN LABEL_TAC "g3" (el 2 cl) THEN
    LABEL_TAC "g4" (el 3 cl)) THEN
  ABBREV_TAC
   `s = IMAGE (\y. RESTRICTION (cohcarrier_gamma_h M H)
                     (\x. (jf:num->P->Q) i ((hAp:num->B->P) i (y x))))
              (sm:(int^2^2->B)->bool)` THEN
  SUBGOAL_THEN
   `(s:(int^2^2->Q)->bool) SUBSET
    group_carrier(FST(cohcarrier_h1 M H (ring_module ((Fr:num->Q ring) i))))`
  (LABEL_TAC "ssub") THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`O:B ring`; `(Fr:num->Q ring) i`; `M:num`; `H:int->bool`;
      `ring_module (O:B ring)`; `ring_module ((Fr:num->Q ring) i)`;
      `\v:B. (jf:num->P->Q) i ((hAp:num->B->P) i v)`; `y:int^2^2->B`]
     MLLIFT_COEFF_MAP_IN_H1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    cohcarrier_coeff_map; o_DEF] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "smsub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* Second part: the spans and generated subgroups in both forms; what stays  *)
(* is that the operator of l restricts to the span of s.                     *)

let mlcm_rank_tac_2b : tactic =
  USE_THEN "g4" (fun th -> USE_THEN "ssub" (fun ss ->
    LABEL_TAC "q2" (SYM(MATCH_MP th ss)))) THEN
  SUBGOAL_THEN
   `module_span ((Fr:num->Q ring) i)
      (cohcarrier_h1 M H (ring_module (Fr i))) (s:(int^2^2->Q)->bool)
    SUBSET group_carrier(FST(cohcarrier_h1 M H (ring_module (Fr i))))`
  (LABEL_TAC "wss") THENL
   [MATCH_MP_TAC MLRC_SUBMODULE_SUBSET THEN
    EXISTS_TAC `(Fr:num->Q ring) i` THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  USE_THEN "g3" (fun th -> USE_THEN "wss" (fun ss ->
    LABEL_TAC "q3" (SYM(MATCH_MP th ss)))) THEN
  USE_THEN "p4" (fun th ->
    let e_tm =
      rand(lhand(rand(rator(lhand(snd(dest_exists(concl th))))))) in
    USE_THEN "g3" (MP_TAC o SPEC e_tm)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "wss" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "q4" o SYM)] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:L` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(Fr:num->Q ring) i`;
    `FST(cohcarrier_h1 M H (ring_module ((Fr:num->Q ring) i)))`;
    `SND(cohcarrier_h1 M H (ring_module ((Fr:num->Q ring) i)))`;
    `s:(int^2^2->Q)->bool`;
    `(thf:num->L->(int^2^2->Q)->(int^2^2->Q)) i l`]
   MLCRP_SPAN_ENDOMORPHISM) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    USE_THEN "p3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:int^2^2->Q` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  EXPAND_TAC "s" THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2->B`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  USE_THEN "p2" (MP_TAC o SPECL [`l:L`; `y:int^2^2->B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(ac:X->(int^2^2->B)->(int^2^2->B)) (tl (l:L)) y IN sm`
  ASSUME_TAC THENL
   [USE_THEN "md" (MP_TAC o
      SPECL [`(tl:L->X) l`; `y:int^2^2->B`] o MATCH_MP MODULE_SMUL) THEN
    USE_THEN "csm" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "tlc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (cohcarrier_gamma_h M H)
      (\x. (jf:num->P->Q) i ((hAp:num->B->P) i
             ((ac:X->(int^2^2->B)->(int^2^2->B)) (tl (l:L)) y x))) IN
    IMAGE (\y. RESTRICTION (cohcarrier_gamma_h M H)
                 (\x. (jf:num->P->Q) i ((hAp:num->B->P) i (y x))))
          (sm:(int^2^2->B)->bool)`
  MP_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(ac:X->(int^2^2->B)->(int^2^2->B)) (tl (l:L)) y` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_SPAN_INC_CARRIER THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ssub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[];;

(* The conclusions: the forms of the product module rewritten back.          *)

let mlcm_rank_tac_3 : tactic =
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c2")) THEN
  DISCH_THEN(LABEL_TAC "c3") THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "c3" ACCEPT_TAC] THEN
  X_GEN_TAC `pt:X->B` THEN STRIP_TAC THEN
  USE_THEN "c2" (MP_TAC o SPEC `pt:X->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "f3" MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  USE_THEN "smsub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[];;

let MLCM_RANK_H1 = MLCM_PROVE
 (mlcm_rank_h1_tm,
  mlcm_rank_tac_1 THEN
  SUBGOAL_THEN mlcm_rank_ppm (LABEL_TAC "ppm") THENL
   [mlcm_rank_tac_2a THEN mlcm_rank_tac_2b; ALL_TAC] THEN
  MP_TAC mlcm_rank_i2 THEN MP_TAC mlcm_rank_i1 THEN ASM_REWRITE_TAC[] THEN
  mlcm_rank_tac_3);;

(* ------------------------------------------------------------------------- *)
(* The part of the system of a newform f0 of level M0 in the parabolic       *)
(* classes of Gamma_0(N) over a field rk, when every prime that divides N    *)
(* exactly once divides M0 and no cube of a prime divides N: the classes of  *)
(* the part that every U_q with q^2 | N kills have a basis of 2 elements.    *)
(* (ML_DMULT at Q2 = {q | prime q /\ q^2 | N}: the count is 2 * 1 by         *)
(* MLCM_COUNT_ONE, and "nilpotent" is "killed" by MLDM_NILPOTENT_KERNEL.)    *)
(* ------------------------------------------------------------------------- *)

let MLCM_PART_BASIS = prove
 (`!N (sp:num->bool) (rk:B ring) (c:num->B) M0 (f0:complex->complex)
   (e:complex->B).
     ~(N = 0) /\ FINITE sp /\ (!q. prime q /\ q divides N ==> q IN sp) /\
     field rk /\ ring_char rk = 0 /\
     M0 divides N /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     ring_monomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},rk)
            e /\
     (!l. prime l /\ ~(l IN sp) ==> e(qcoefficient (&1) f0 l) = c l) /\
     (!q. prime q /\ q EXP 2 divides N ==> ~(q EXP 3 divides N)) /\
     (!q. prime q /\ q divides N /\ ~(q EXP 2 divides N) ==> q divides M0)
     ==> ?b. module_basis rk
              (subgroup_generated
                (FST(cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module rk)))
                {z | z IN period_parabolic_homs
                           (cohcarrier_gamma_h N
                             (group_carrier(unit_group(integer_mod_ring N))))
                           (ring_module rk) /\
                     (!l. prime l /\ ~(l IN sp)
                          ==> cohcarrier_hecke_t N
                                (group_carrier(unit_group
                                  (integer_mod_ring N))) l
                                (ring_module rk) z =
                              SND(cohcarrier_h1 N
                                   (group_carrier(unit_group
                                     (integer_mod_ring N)))
                                   (ring_module rk)) (c l) z) /\
                     (!q. prime q /\ q EXP 2 divides N
                          ==> cohcarrier_hecke_t N
                                (group_carrier(unit_group
                                  (integer_mod_ring N))) q
                                (ring_module rk) z =
                              group_id
                               (FST(cohcarrier_h1 N
                                     (group_carrier(unit_group
                                       (integer_mod_ring N)))
                                     (ring_module rk))))},
               SND(cohcarrier_h1 N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module rk))) b /\
             b HAS_SIZE 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLCM_LABELS
   ["n0"; "fs"; "prs"; "fld"; "ch0"; "m0"; "nf"; "q1"; "ne"; "mono";
    "eval"; "cube"; "lev"]) THEN
  SUBGOAL_THEN
   `!q. prime q /\ q EXP 2 divides N
        ==> prime q /\ q EXP 2 divides N /\ ~(q EXP 3 divides N)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cube" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM] (ISPECL
   [`N:num`; `sp:num->bool`; `rk:B ring`; `c:num->B`; `M0:num`;
    `f0:complex->complex`; `e:complex->B`;
    `{q | prime q /\ q EXP 2 divides N}`] ML_DMULT)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `M0:num`] MLCM_COUNT_ONE) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 * 1 = 2`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(int^2^2->B)->bool` THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:int^2^2->B` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "zl") (LABEL_TAC "zn"))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "zn" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
    SUBGOAL_THEN `~(q EXP 3 divides N)` ASSUME_TAC THENL
     [USE_THEN "cube" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`N:num`; `sp:num->bool`; `rk:B ring`; `c:num->B`; `M0:num`;
      `f0:complex->complex`; `e:complex->B`; `q:num`]
     MLDM_NILPOTENT_KERNEL) THEN
    ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:num`; `z:int^2^2->B`]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zk"))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    EXISTS_TAC `SUC 0` THEN REWRITE_TAC[ITER] THEN
    USE_THEN "zk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* What a discrete valuation ring O with a residue map pl onto k is; the     *)
(* facts of a homomorphism hAp of O into a discrete valuation ring Ap of     *)
(* characteristic 0 with a field of fractions (Fr,jf), when a prime p is not *)
(* a unit of O (hAp is injective: DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE); a   *)
(* group that is not trivial has a nonzero element.                          *)
(* ------------------------------------------------------------------------- *)

let MLCM_RING_FACTS = prove
 (`!(O:R ring) (k:K ring) pl.
        DVR O /\ residue_map (O,k) pl
        ==> PID O /\ integral_domain O /\ local_ring O /\
            noetherian_ring O /\ ~(ring_1 O = ring_0 O) /\ field k /\
            ring_epimorphism (O,k) pl /\ ring_homomorphism (O,k) pl /\
            IMAGE pl (ring_carrier O) = ring_carrier k /\
            maximal_ideal O (ring_kernel (O,k) pl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PID (O:R ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (O:R ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_epimorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  ASM_REWRITE_TAC[ring_epimorphism] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RESIDUE_MAP_IMP_LOCAL_RING];
    ASM_MESON_TAC[PID_IMP_NOETHERIAN_RING];
    ASM_SMT_TAC[integral_domain];
    ASM_MESON_TAC[RESIDUE_MAP_FIELD];
    ASM_MESON_TAC[RESIDUE_MAP_MAXIMAL_IDEAL]]);;

let MLCM_POINT_FACTS = prove
 (`!(O:R ring) (k:K ring) pl p (Ap:P ring) hAp (Fr:F ring) jf.
        DVR O /\ residue_map (O,k) pl /\ prime p /\
        ~ring_unit O (ring_of_num O p) /\
        DVR Ap /\ ring_char Ap = 0 /\ ring_homomorphism (O,Ap) hAp /\
        field_of_fractions (Ap,Fr) jf
        ==> PID Ap /\ integral_domain Ap /\ field Fr /\ ring_char Fr = 0 /\
            ring_monomorphism (Ap,Fr) jf /\ ring_homomorphism (Ap,Fr) jf /\
            (!c. c IN ring_carrier O /\ hAp c = ring_0 Ap ==> c = ring_0 O) /\
            group_homomorphism
             (ring_additive_group O,ring_additive_group Fr)
             (\v. jf (hAp v))`,
  REPEAT GEN_TAC THEN INTRO_TAC "dvr res pp pnu adv ach0 ahom fof" THEN
  USE_THEN "fof" (MLCM_LABELS ["adom"; "ffld"; "jmono"; "jhom"] o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "adv" MP_TAC THEN SIMP_TAC[DVR];
    USE_THEN "jmono" (SUBST1_TAC o SYM o
      MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:R` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`O:R ring`; `Ap:P ring`; `ring_kernel (O:R ring,k:K ring) pl`;
      `p:num`; `hAp:R->P`; `c:R`]
     DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN ASM_REWRITE_TAC[];
      USE_THEN "res" (SUBST1_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [residue_map]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM];
      USE_THEN "pp" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ)];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    MP_TAC(ISPECL
     [`O:R ring`; `Ap:P ring`; `Fr:F ring`; `hAp:R->P`; `jf:P->F`]
     RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF]]);;

let MLCM_NONTRIVIAL_ELEMENT = prove
 (`!G:A group.
        ~(group_carrier G = {group_id G})
        ==> ?mm. mm IN group_carrier G /\ ~(mm = group_id G)`,
  GEN_TAC THEN MP_TAC(ISPEC `G:A group` GROUP_ID) THEN SET_TAC[]);;

(* ========================================================================= *)
(* Section 2. THE SETTING. The three statements whose terms are fixed (the   *)
(* rank clauses, the rank inequality of the rung, the multiplicity at a      *)
(* point) are written out; their hypotheses come in blocks:                  *)
(*   FIN      FINITE sp, FINITE (ring_carrier k)                     (2)     *)
(*   ANT0     the level, O, pl, theta, thetabar, l0, p               (18)    *)
(*   LEVEL    (L1) the primes whose square divides N, (L2) the diamonds,     *)
(*            (L3) the primes that divide N exactly once             (3)     *)
(*   CORNER   the corner realization eT bT n es ms i0 pik e          (19)    *)
(*   PT       piT a point of Th over O                               (2)     *)
(*   POINT    (Ap,hAp,chp) a point of Th in a complete discrete              *)
(*            valuation ring                                         (9)     *)
(*   FOF      field_of_fractions (Ap,Fr) jf                          (1)     *)
(* ========================================================================= *)

(* Texts of subterms, for terms that are read in the context of a goal.      *)

let mlcm_s_top = "(group_carrier(unit_group(integer_mod_ring N)))";;
let mlcm_s_th =
  "(hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta)"
and mlcm_s_ht =
  "(hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta)"
and mlcm_s_pj =
  "(hecke_local_projection O (gamma0_hecke_algebra N sp) k pl theta)"
and mlcm_s_mo =
  "(FST (cohcarrier_ml_at O N " ^ mlcm_s_top ^ " sp k pl thetabar))"
and mlcm_s_h1 a =
  "(cohcarrier_h1 N " ^ mlcm_s_top ^ " (ring_module " ^ a ^ "))"
and mlcm_s_opf a =
  "(cohcarrier_op_family N " ^ mlcm_s_top ^ " (ring_module " ^ a ^ "))"
and mlcm_s_tl = "(heckerest N (hecke l 2))"
and mlcm_s_gens = "(cohcarrier_gens N sp)";;
let mlcm_s_cor =
  "(IMAGE (es i0) (group_carrier (FST " ^ mlcm_s_h1 "O" ^ ")))";;

(* The statement ML_T1_CORNER_RANK. *)

let mlcm_b_tm =
 `
 !N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
  (theta:((complex->complex)->complex->complex)->K)
  (thetabar:num+int->K) l0 p eT bT n es ms i0 pik e piT.
  FINITE sp /\ FINITE(ring_carrier k) /\
  ~(N = 0) /\ (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\
  DVR O /\ ring_char O = 0 /\ residue_map (O,k) pl /\
  adically_complete O (ring_kernel (O,k) pl) /\
  ring_homomorphism ((gamma0_hecke_algebra N sp),k) theta /\
  (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
  (!l. prime l /\ ~(l IN sp)
       ==> theta(heckerest N (hecke l 2)) = thetabar(INL l)) /\
  prime l0 /\ ~(l0 IN sp) /\
  (!t. (t * t) divides N ==> (l0 == 1) (mod t)) /\
  ~(thetabar(INL l0) = ring_of_num k (l0 + 1)) /\
  ia_modular_level O N sp k pl thetabar /\
  prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
  (!t. prime t /\ t EXP 2 divides N
       ==> ~(t EXP 3 divides N) /\ ~(t = p) /\ thetabar (INL t) = ring_0 k) /\
  (!d. d IN (group_carrier(unit_group(integer_mod_ring N))) ==> thetabar (INR
    d) = ring_1 k) /\
  (!t (Ap:(((((R # ((complex->complex)->complex->complex) -> int) -> bool) #
    ((R # ((complex->complex)->complex->complex) -> int) -> bool) -> bool) ->
    bool) # ((((R # ((complex->complex)->complex->complex) -> int) -> bool) #
    ((R # ((complex->complex)->complex->complex) -> int) -> bool) -> bool) ->
    bool) -> bool) ring) hAp chp M0 f0 e0.
      prime t /\ t divides N /\ ~(t EXP 2 divides N) /\
      DVR Ap /\
      (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
            FINITE(ring_carrier(quotient_ring Ap mp))) /\
      ring_char Ap = 0 /\
      ring_homomorphism (O,Ap) hAp /\ finite_algebra (O,Ap) hAp /\
      (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
      ring_homomorphism ((hecke_local_algebra O (gamma0_hecke_algebra N sp) k
        pl theta),Ap) chp /\
      (!c. c IN ring_carrier O ==> chp ((hecke_local_structure O
        (gamma0_hecke_algebra N sp) k pl theta) c) = hAp c) /\
      (!x. x IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp)
        k pl theta) /\ ring_unit Ap (chp x) ==> ring_unit (hecke_local_algebra
        O (gamma0_hecke_algebra N sp) k pl theta) x) /\
      M0 divides N /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
      gamma0_normalized_eigenform M0 2 f0 /\
      ring_monomorphism
       (subring_generated complex_ring
         {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides M0) /\
          ~(l IN sp)},Ap)
           e0 /\
      (!l. prime l /\ ~(l IN sp) ==> e0 (qcoefficient (&1) f0 l) = chp
        ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl theta)
        (heckerest N (hecke l 2))))
      ==> t divides M0 /\
          (qcoefficient (&1) f0 t = Cx(&1) ==> thetabar (INL t) = ring_1 k) /\
          (qcoefficient (&1) f0 t = --Cx(&1)
           ==> thetabar (INL t) = ring_neg k (ring_1 k))) /\
  module (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta) (FST
    (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
    pl thetabar),eT) /\
  (?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
    (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) x)) s)
    /\
  (!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> eT ((hecke_local_structure O (gamma0_hecke_algebra N sp) k pl
           theta) c) x = SND (cohcarrier_ml_at O N
           (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
           ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_const O c)) x)
           /\
  (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
           theta) (heckerest N (hecke l 2))) x =
             SND (cohcarrier_ml_at O N
               (group_carrier(unit_group(integer_mod_ring N))) sp k pl
               thetabar) ((cohcarrier_ml_at_frac O N sp k pl thetabar)
               (poly_var O (INL l))) x) /\
  ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es ms
    /\
  i0 < n /\
  ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
    i0),k) pik /\
  (!c. c IN ring_carrier O
       ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
         (cohcarrier_gens N sp) (cohcarrier_op_family N
         (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
         i0)
                 (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                   O)))) (SND (cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                   O)) c))) = pl c) /\
  (!gn. gn IN cohcarrier_gens N sp
        ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
          N (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
          (cohcarrier_gens N sp) (cohcarrier_op_family N
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
          i0)
                  (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module O)))) ((cohcarrier_op_family N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module O)) gn))) = thetabar gn) /\
  IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) SUBSET
    (period_parabolic_homs (cohcarrier_gamma_h N
    (group_carrier(unit_group(integer_mod_ring N)))) (ring_module O)) /\
  module_isomorphism O
   ((FST (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N)))
     sp k pl thetabar),(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra
     N sp) k pl theta c) x)),
    (subgroup_generated (FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (IMAGE
      (es i0) (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))),SND
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module O)))) e /\
  (!gn x. gn IN cohcarrier_gens N sp /\ x IN (group_carrier(FST
    (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
    pl thetabar)))
          ==> e (SND (cohcarrier_ml_at O N
            (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
            ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O gn)) x) =
            (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring
            N))) (ring_module O)) gn (e x)) /\
  (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> e (eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
           theta) (heckerest N (hecke l 2))) x) =
             cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
               N))) l (ring_module O) (e x)) /\
  (!x y. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
    (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT x y = cusp_form_bfam0 O N (e x) (e y)) /\
  (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
         x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
         c) x)),ring_module O) (bT x)) /\
  (!y. y IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
         x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
         c) x)),ring_module O) (\x. bT x y)) /\
  (!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp)
    k pl theta) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
    (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
           ==> bT (eT a x) y = bT x (eT a y)) /\
  (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ (!y.
    y IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==> bT
    x y = ring_0 O)
       ==> x = group_id (FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
  (!h. module_homomorphism O ((FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
    (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c)
    x)),ring_module O) h
       ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
         !y. y IN (group_carrier(FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT x y = h y) /\
  ring_homomorphism ((hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
    theta),O) piT /\
  (!c. c IN ring_carrier O ==> piT ((hecke_local_structure O
    (gamma0_hecke_algebra N sp) k pl theta) c) = c)
  ==> ~({x | x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ (!a.
    a IN ring_kernel ((hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
    theta),O) piT ==> eT a x = group_id (FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))} =
        {group_id (FST (cohcarrier_ml_at O N
          (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))})
          /\
      module_dimension O (FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
        x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
        c) x)) =
      module_dimension O (subgroup_generated (FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)) {x |
        x IN (group_carrier(FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
        (!a. a IN ring_kernel ((hecke_local_algebra O (gamma0_hecke_algebra N
        sp) k pl theta),O) piT ==> eT a x = group_id (FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl
        thetabar)))},(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra N
        sp) k pl theta c) x)) *
      module_dimension O (ring_additive_group (hecke_local_algebra O
        (gamma0_hecke_algebra N sp) k pl theta),(\c t. ring_mul
        (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta)
        (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) t))
        /\
      module_dimension O (subgroup_generated (FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)) {x |
        x IN (group_carrier(FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
        (!a. a IN ring_kernel ((hecke_local_algebra O (gamma0_hecke_algebra N
        sp) k pl theta),O) piT ==> eT a x = group_id (FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl
        thetabar)))},(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra N
        sp) k pl theta c) x)) = 2
`;;

(* The statement ML_T1_RUNG_RANK_LE. *)

let mlcm_c_tm =
 `
 !N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
  (theta:((complex->complex)->complex->complex)->K)
  (thetabar:num+int->K) l0 p q
  (theta':((complex->complex)->complex->complex)->K)
  (thetabar':num+int->K) eT bT n es ms i0 pik e
  eT' bT' n' es' ms' i0' pik' e' piT piT'.
  FINITE sp /\ FINITE(ring_carrier k) /\
  ~(N = 0) /\ (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\
  DVR O /\ ring_char O = 0 /\ residue_map (O,k) pl /\
  adically_complete O (ring_kernel (O,k) pl) /\
  ring_homomorphism ((gamma0_hecke_algebra N sp),k) theta /\
  (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
  (!l. prime l /\ ~(l IN sp)
       ==> theta(heckerest N (hecke l 2)) = thetabar(INL l)) /\
  prime l0 /\ ~(l0 IN sp) /\
  (!t. (t * t) divides N ==> (l0 == 1) (mod t)) /\
  ~(thetabar(INL l0) = ring_of_num k (l0 + 1)) /\
  ia_modular_level O N sp k pl thetabar /\
  prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
  prime q /\ ~(q divides N) /\ q IN sp /\ ~(q = p) /\
  (!i. i IN cohcarrier_gens (N * q EXP 2) sp
       ==> thetabar' i IN ring_carrier k) /\
  (!l. prime l /\ ~(l IN sp) ==> thetabar'(INL l) = thetabar(INL l)) /\
  (!l. prime l /\ l divides N ==> thetabar'(INL l) = thetabar(INL l)) /\
  thetabar'(INL q) = ring_0 k /\
  (!d. d IN (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) ==>
    thetabar'(INR d) = ring_1 k) /\
  (!t. (t * t) divides N * q EXP 2 ==> (l0 == 1) (mod t)) /\
  ring_homomorphism ((gamma0_hecke_algebra (N * q EXP 2) sp),k) theta' /\
  (!l. prime l /\ ~(l IN sp)
       ==> theta'(heckerest (N * q EXP 2) (hecke l 2)) = thetabar'(INL l)) /\
  (!t. prime t /\ t EXP 2 divides N
       ==> ~(t EXP 3 divides N) /\ ~(t = p) /\ thetabar (INL t) = ring_0 k) /\
  (!d. d IN (group_carrier(unit_group(integer_mod_ring N))) ==> thetabar (INR
    d) = ring_1 k) /\
  (!t (Ap:(((((R # ((complex->complex)->complex->complex) -> int) -> bool) #
    ((R # ((complex->complex)->complex->complex) -> int) -> bool) -> bool) ->
    bool) # ((((R # ((complex->complex)->complex->complex) -> int) -> bool) #
    ((R # ((complex->complex)->complex->complex) -> int) -> bool) -> bool) ->
    bool) -> bool) ring) hAp chp M0 f0 e0.
      prime t /\ t divides N /\ ~(t EXP 2 divides N) /\
      DVR Ap /\
      (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
            FINITE(ring_carrier(quotient_ring Ap mp))) /\
      ring_char Ap = 0 /\
      ring_homomorphism (O,Ap) hAp /\ finite_algebra (O,Ap) hAp /\
      (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
      ring_homomorphism ((hecke_local_algebra O (gamma0_hecke_algebra N sp) k
        pl theta),Ap) chp /\
      (!c. c IN ring_carrier O ==> chp ((hecke_local_structure O
        (gamma0_hecke_algebra N sp) k pl theta) c) = hAp c) /\
      (!x. x IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp)
        k pl theta) /\ ring_unit Ap (chp x) ==> ring_unit (hecke_local_algebra
        O (gamma0_hecke_algebra N sp) k pl theta) x) /\
      M0 divides N /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
      gamma0_normalized_eigenform M0 2 f0 /\
      ring_monomorphism
       (subring_generated complex_ring
         {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides M0) /\
          ~(l IN sp)},Ap)
           e0 /\
      (!l. prime l /\ ~(l IN sp) ==> e0 (qcoefficient (&1) f0 l) = chp
        ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl theta)
        (heckerest N (hecke l 2))))
      ==> t divides M0 /\
          (qcoefficient (&1) f0 t = Cx(&1) ==> thetabar (INL t) = ring_1 k) /\
          (qcoefficient (&1) f0 t = --Cx(&1)
           ==> thetabar (INL t) = ring_neg k (ring_1 k))) /\
  (!t. prime t /\ t EXP 2 divides (N * q EXP 2)
       ==> ~(t EXP 3 divides (N * q EXP 2)) /\ ~(t = p) /\ thetabar' (INL t) =
         ring_0 k) /\
  (!d. d IN (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) ==>
    thetabar' (INR d) = ring_1 k) /\
  (!t (Ap:(((((R # ((complex->complex)->complex->complex) -> int) -> bool) #
    ((R # ((complex->complex)->complex->complex) -> int) -> bool) -> bool) ->
    bool) # ((((R # ((complex->complex)->complex->complex) -> int) -> bool) #
    ((R # ((complex->complex)->complex->complex) -> int) -> bool) -> bool) ->
    bool) -> bool) ring) hAp chp M0 f0 e0.
      prime t /\ t divides (N * q EXP 2) /\ ~(t EXP 2 divides (N * q EXP 2)) /\
      DVR Ap /\
      (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
            FINITE(ring_carrier(quotient_ring Ap mp))) /\
      ring_char Ap = 0 /\
      ring_homomorphism (O,Ap) hAp /\ finite_algebra (O,Ap) hAp /\
      (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
      ring_homomorphism ((hecke_local_algebra O (gamma0_hecke_algebra (N * q
        EXP 2) sp) k pl theta'),Ap) chp /\
      (!c. c IN ring_carrier O ==> chp ((hecke_local_structure O
        (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta') c) = hAp c) /\
      (!x. x IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra (N *
        q EXP 2) sp) k pl theta') /\ ring_unit Ap (chp x) ==> ring_unit
        (hecke_local_algebra O (gamma0_hecke_algebra (N * q EXP 2) sp) k pl
        theta') x) /\
      M0 divides (N * q EXP 2) /\ newform M0 2 f0 /\
          qcoefficient (&1) f0 1 = Cx(&1)
        /\
      gamma0_normalized_eigenform M0 2 f0 /\
      ring_monomorphism
       (subring_generated complex_ring
         {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides M0) /\
          ~(l IN sp)},Ap)
           e0 /\
      (!l. prime l /\ ~(l IN sp) ==> e0 (qcoefficient (&1) f0 l) = chp
        ((hecke_local_projection O (gamma0_hecke_algebra (N * q EXP 2) sp) k pl
        theta') (heckerest (N * q EXP 2) (hecke l 2))))
      ==> t divides M0 /\
          (qcoefficient (&1) f0 t = Cx(&1) ==> thetabar' (INL t) = ring_1 k) /\
          (qcoefficient (&1) f0 t = --Cx(&1)
           ==> thetabar' (INL t) = ring_neg k (ring_1 k))) /\
  module (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta) (FST
    (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
    pl thetabar),eT) /\
  (?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
    (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) x)) s)
    /\
  (!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> eT ((hecke_local_structure O (gamma0_hecke_algebra N sp) k pl
           theta) c) x = SND (cohcarrier_ml_at O N
           (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
           ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_const O c)) x)
           /\
  (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
           theta) (heckerest N (hecke l 2))) x =
             SND (cohcarrier_ml_at O N
               (group_carrier(unit_group(integer_mod_ring N))) sp k pl
               thetabar) ((cohcarrier_ml_at_frac O N sp k pl thetabar)
               (poly_var O (INL l))) x) /\
  ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es ms
    /\
  i0 < n /\
  ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
    i0),k) pik /\
  (!c. c IN ring_carrier O
       ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
         (cohcarrier_gens N sp) (cohcarrier_op_family N
         (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
         i0)
                 (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                   O)))) (SND (cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                   O)) c))) = pl c) /\
  (!gn. gn IN cohcarrier_gens N sp
        ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
          N (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
          (cohcarrier_gens N sp) (cohcarrier_op_family N
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
          i0)
                  (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module O)))) ((cohcarrier_op_family N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module O)) gn))) = thetabar gn) /\
  IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) SUBSET
    (period_parabolic_homs (cohcarrier_gamma_h N
    (group_carrier(unit_group(integer_mod_ring N)))) (ring_module O)) /\
  module_isomorphism O
   ((FST (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N)))
     sp k pl thetabar),(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra
     N sp) k pl theta c) x)),
    (subgroup_generated (FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (IMAGE
      (es i0) (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))),SND
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module O)))) e /\
  (!gn x. gn IN cohcarrier_gens N sp /\ x IN (group_carrier(FST
    (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
    pl thetabar)))
          ==> e (SND (cohcarrier_ml_at O N
            (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
            ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O gn)) x) =
            (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring
            N))) (ring_module O)) gn (e x)) /\
  (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> e (eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
           theta) (heckerest N (hecke l 2))) x) =
             cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
               N))) l (ring_module O) (e x)) /\
  (!x y. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
    (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT x y = cusp_form_bfam0 O N (e x) (e y)) /\
  (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
         x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
         c) x)),ring_module O) (bT x)) /\
  (!y. y IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
         x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
         c) x)),ring_module O) (\x. bT x y)) /\
  (!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp)
    k pl theta) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
    (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
           ==> bT (eT a x) y = bT x (eT a y)) /\
  (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ (!y.
    y IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==> bT
    x y = ring_0 O)
       ==> x = group_id (FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
  (!h. module_homomorphism O ((FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
    (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c)
    x)),ring_module O) h
       ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
         !y. y IN (group_carrier(FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT x y = h y) /\
  module (hecke_local_algebra O (gamma0_hecke_algebra (N * q EXP 2) sp) k pl
    theta') (FST (cohcarrier_ml_at O (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar'),eT') /\
  (?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
    EXP 2) sp) k pl theta' c) x)) s) /\
  (!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N
    * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
    pl thetabar')))
         ==> eT' ((hecke_local_structure O (gamma0_hecke_algebra (N * q EXP 2)
           sp) k pl theta') c) x = SND (cohcarrier_ml_at O (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
           thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl
           thetabar') (poly_const O c)) x) /\
  (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O
    (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
    sp k pl thetabar')))
         ==> eT' ((hecke_local_projection O (gamma0_hecke_algebra (N * q EXP 2)
           sp) k pl theta') (heckerest (N * q EXP 2) (hecke l 2))) x =
             SND (cohcarrier_ml_at O (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
               pl thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl
               thetabar') (poly_var O (INL l))) x) /\
  ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
    (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N
    * q EXP 2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
    (cohcarrier_op_family (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O))) n' es' ms' /\
  i0' < n' /\
  ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
    (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N
    * q EXP 2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
    (cohcarrier_op_family (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O))) (es' i0'),k) pik' /\
  (!c. c IN ring_carrier O
       ==> pik' (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
         (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
         2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
         (cohcarrier_op_family (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         (ring_module O))) (es' i0')
                 (RESTRICTION (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                   (ring_module O)))) (SND (cohcarrier_h1 (N * q EXP 2)
                   (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                   (ring_module O)) c))) = pl c) /\
  (!gn. gn IN cohcarrier_gens (N * q EXP 2) sp
        ==> pik' (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
          (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
          2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
          (cohcarrier_op_family (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (ring_module O))) (es' i0')
                  (RESTRICTION (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                    (ring_module O)))) ((cohcarrier_op_family (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                    (ring_module O)) gn))) = thetabar' gn) /\
  IMAGE (es' i0') (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O)))) SUBSET (period_parabolic_homs (cohcarrier_gamma_h (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))) (ring_module
    O)) /\
  module_isomorphism O
   ((FST (cohcarrier_ml_at O (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
     thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N *
     q EXP 2) sp) k pl theta' c) x)),
    (subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
      O))) (IMAGE (es' i0') (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
      O))))),SND (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
      O)))) e' /\
  (!gn x. gn IN cohcarrier_gens (N * q EXP 2) sp /\ x IN (group_carrier(FST
    (cohcarrier_ml_at O (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar')))
          ==> e' (SND (cohcarrier_ml_at O (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
            thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl
            thetabar') (poly_var O gn)) x) = (cohcarrier_op_family (N * q EXP
            2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
            (ring_module O)) gn (e' x)) /\
  (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O
    (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
    sp k pl thetabar')))
         ==> e' (eT' ((hecke_local_projection O (gamma0_hecke_algebra (N * q
           EXP 2) sp) k pl theta') (heckerest (N * q EXP 2) (hecke l 2))) x) =
             cohcarrier_hecke_t (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) l
               (ring_module O) (e' x)) /\
  (!x y. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar'))) /\ y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar')))
         ==> bT' x y = cusp_form_bfam0 O (N * q EXP 2) (e' x) (e' y)) /\
  (!x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar')))
       ==> module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
         thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra
         (N * q EXP 2) sp) k pl theta' c) x)),ring_module O) (bT' x)) /\
  (!y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar')))
       ==> module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
         thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra
         (N * q EXP 2) sp) k pl theta' c) x)),ring_module O) (\x. bT' x y)) /\
  (!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra (N *
    q EXP 2) sp) k pl theta') /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N
    * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
    pl thetabar'))) /\ y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP
    2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar')))
           ==> bT' (eT' a x) y = bT' x (eT' a y)) /\
  (!x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar'))) /\ (!y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP
    2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar'))) ==> bT' x y = ring_0 O)
       ==> x = group_id (FST (cohcarrier_ml_at O (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
         thetabar'))) /\
  (!h. module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
    EXP 2) sp) k pl theta' c) x)),ring_module O) h
       ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
         thetabar'))) /\ !y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q
         EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp
         k pl thetabar'))) ==> bT' x y = h y) /\
  ring_homomorphism ((hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
    theta),O) piT /\
  ring_homomorphism ((hecke_local_algebra O (gamma0_hecke_algebra (N * q EXP 2)
    sp) k pl theta'),O) piT' /\
  (!c. c IN ring_carrier O ==> piT ((hecke_local_structure O
    (gamma0_hecke_algebra N sp) k pl theta) c) = c) /\
  (!c. c IN ring_carrier O ==> piT' ((hecke_local_structure O
    (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta') c) = c) /\
  (!l. prime l /\ ~(l IN sp)
       ==> piT' ((hecke_local_projection O (gamma0_hecke_algebra (N * q EXP 2)
         sp) k pl theta') (heckerest (N * q EXP 2) (hecke l 2))) = piT
         ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl theta)
         (heckerest N (hecke l 2))))
  ==> module_dimension O (subgroup_generated (FST (cohcarrier_ml_at O (N * q
    EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar')) {x | x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar'))) /\ (!a. a IN ring_kernel ((hecke_local_algebra O
    (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta'),O) piT' ==> eT' a x =
    group_id (FST (cohcarrier_ml_at O (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
    thetabar')))},(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N
    * q EXP 2) sp) k pl theta' c) x)) <=
      module_dimension O (subgroup_generated (FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)) {x |
        x IN (group_carrier(FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
        (!a. a IN ring_kernel ((hecke_local_algebra O (gamma0_hecke_algebra N
        sp) k pl theta),O) piT ==> eT a x = group_id (FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl
        thetabar)))},(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra N
        sp) k pl theta c) x))
`;;

(* The statement ML_T1_CORNER_MULT. *)

let mlcm_m_tm =
 `
 !N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
  (theta:((complex->complex)->complex->complex)->K)
  (thetabar:num+int->K) l0 p eT bT n es ms i0 pik e
  (Ap:(((((R # ((complex->complex)->complex->complex) -> int) -> bool) # ((R #
    ((complex->complex)->complex->complex) -> int) -> bool) -> bool) -> bool) #
    ((((R # ((complex->complex)->complex->complex) -> int) -> bool) # ((R #
    ((complex->complex)->complex->complex) -> int) -> bool) -> bool) -> bool)
    -> bool) ring) hAp chp (Fr:F ring) jf.
  FINITE sp /\ FINITE(ring_carrier k) /\
  ~(N = 0) /\ (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\
  DVR O /\ ring_char O = 0 /\ residue_map (O,k) pl /\
  adically_complete O (ring_kernel (O,k) pl) /\
  ring_homomorphism ((gamma0_hecke_algebra N sp),k) theta /\
  (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
  (!l. prime l /\ ~(l IN sp)
       ==> theta(heckerest N (hecke l 2)) = thetabar(INL l)) /\
  prime l0 /\ ~(l0 IN sp) /\
  (!t. (t * t) divides N ==> (l0 == 1) (mod t)) /\
  ~(thetabar(INL l0) = ring_of_num k (l0 + 1)) /\
  ia_modular_level O N sp k pl thetabar /\
  prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
  (!t. prime t /\ t EXP 2 divides N
       ==> ~(t EXP 3 divides N) /\ ~(t = p) /\ thetabar (INL t) = ring_0 k) /\
  (!d. d IN (group_carrier(unit_group(integer_mod_ring N))) ==> thetabar (INR
    d) = ring_1 k) /\
  (!t (Ap:(((((R # ((complex->complex)->complex->complex) -> int) -> bool) #
    ((R # ((complex->complex)->complex->complex) -> int) -> bool) -> bool) ->
    bool) # ((((R # ((complex->complex)->complex->complex) -> int) -> bool) #
    ((R # ((complex->complex)->complex->complex) -> int) -> bool) -> bool) ->
    bool) -> bool) ring) hAp chp M0 f0 e0.
      prime t /\ t divides N /\ ~(t EXP 2 divides N) /\
      DVR Ap /\
      (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
            FINITE(ring_carrier(quotient_ring Ap mp))) /\
      ring_char Ap = 0 /\
      ring_homomorphism (O,Ap) hAp /\ finite_algebra (O,Ap) hAp /\
      (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
      ring_homomorphism ((hecke_local_algebra O (gamma0_hecke_algebra N sp) k
        pl theta),Ap) chp /\
      (!c. c IN ring_carrier O ==> chp ((hecke_local_structure O
        (gamma0_hecke_algebra N sp) k pl theta) c) = hAp c) /\
      (!x. x IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp)
        k pl theta) /\ ring_unit Ap (chp x) ==> ring_unit (hecke_local_algebra
        O (gamma0_hecke_algebra N sp) k pl theta) x) /\
      M0 divides N /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
      gamma0_normalized_eigenform M0 2 f0 /\
      ring_monomorphism
       (subring_generated complex_ring
         {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides M0) /\
          ~(l IN sp)},Ap)
           e0 /\
      (!l. prime l /\ ~(l IN sp) ==> e0 (qcoefficient (&1) f0 l) = chp
        ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl theta)
        (heckerest N (hecke l 2))))
      ==> t divides M0 /\
          (qcoefficient (&1) f0 t = Cx(&1) ==> thetabar (INL t) = ring_1 k) /\
          (qcoefficient (&1) f0 t = --Cx(&1)
           ==> thetabar (INL t) = ring_neg k (ring_1 k))) /\
  module (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta) (FST
    (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
    pl thetabar),eT) /\
  (?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
    (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) x)) s)
    /\
  (!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> eT ((hecke_local_structure O (gamma0_hecke_algebra N sp) k pl
           theta) c) x = SND (cohcarrier_ml_at O N
           (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
           ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_const O c)) x)
           /\
  (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
           theta) (heckerest N (hecke l 2))) x =
             SND (cohcarrier_ml_at O N
               (group_carrier(unit_group(integer_mod_ring N))) sp k pl
               thetabar) ((cohcarrier_ml_at_frac O N sp k pl thetabar)
               (poly_var O (INL l))) x) /\
  ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es ms
    /\
  i0 < n /\
  ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
    i0),k) pik /\
  (!c. c IN ring_carrier O
       ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
         (cohcarrier_gens N sp) (cohcarrier_op_family N
         (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
         i0)
                 (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                   O)))) (SND (cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                   O)) c))) = pl c) /\
  (!gn. gn IN cohcarrier_gens N sp
        ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
          N (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
          (cohcarrier_gens N sp) (cohcarrier_op_family N
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
          i0)
                  (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module O)))) ((cohcarrier_op_family N
                    (group_carrier(unit_group(integer_mod_ring N)))
                    (ring_module O)) gn))) = thetabar gn) /\
  IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) SUBSET
    (period_parabolic_homs (cohcarrier_gamma_h N
    (group_carrier(unit_group(integer_mod_ring N)))) (ring_module O)) /\
  module_isomorphism O
   ((FST (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N)))
     sp k pl thetabar),(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra
     N sp) k pl theta c) x)),
    (subgroup_generated (FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (IMAGE
      (es i0) (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))),SND
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module O)))) e /\
  (!gn x. gn IN cohcarrier_gens N sp /\ x IN (group_carrier(FST
    (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
    pl thetabar)))
          ==> e (SND (cohcarrier_ml_at O N
            (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
            ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O gn)) x) =
            (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring
            N))) (ring_module O)) gn (e x)) /\
  (!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> e (eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
           theta) (heckerest N (hecke l 2))) x) =
             cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
               N))) l (ring_module O) (e x)) /\
  (!x y. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
    (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT x y = cusp_form_bfam0 O N (e x) (e y)) /\
  (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
         x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
         c) x)),ring_module O) (bT x)) /\
  (!y. y IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
         x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
         c) x)),ring_module O) (\x. bT x y)) /\
  (!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp)
    k pl theta) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
    (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
           ==> bT (eT a x) y = bT x (eT a y)) /\
  (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ (!y.
    y IN (group_carrier(FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==> bT
    x y = ring_0 O)
       ==> x = group_id (FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
  (!h. module_homomorphism O ((FST (cohcarrier_ml_at O N
    (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
    (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c)
    x)),ring_module O) h
       ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
         !y. y IN (group_carrier(FST (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT x y = h y) /\
  DVR Ap /\
  (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
        FINITE(ring_carrier(quotient_ring Ap mp))) /\
  ring_char Ap = 0 /\
  ring_homomorphism (O,Ap) hAp /\ finite_algebra (O,Ap) hAp /\
  (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
  ring_homomorphism ((hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
    theta),Ap) chp /\
  (!c. c IN ring_carrier O ==> chp ((hecke_local_structure O
    (gamma0_hecke_algebra N sp) k pl theta) c) = hAp c) /\
  (!x. x IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp) k
    pl theta) /\ ring_unit Ap (chp x) ==> ring_unit (hecke_local_algebra O
    (gamma0_hecke_algebra N sp) k pl theta) x) /\
  field_of_fractions (Ap,Fr) jf
  ==> ?bf. module_basis Fr
            (subgroup_generated (FST (cohcarrier_h1 N
              (group_carrier(unit_group(integer_mod_ring N))) (ring_module
              Fr)))
              {z | z IN module_span Fr (cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                Fr))
                         (IMAGE (\y. RESTRICTION (cohcarrier_gamma_h N
                           (group_carrier(unit_group(integer_mod_ring N))))
                                      (\x. jf (hAp (y x))))
                                (IMAGE (es i0) (group_carrier(FST
                                  (cohcarrier_h1 N
                                  (group_carrier(unit_group(integer_mod_ring
                                  N))) (ring_module O)))))) /\
                   (!l. prime l /\ ~(l IN sp)
                        ==> cohcarrier_hecke_t N
                          (group_carrier(unit_group(integer_mod_ring N))) l
                          (ring_module Fr) z =
                            SND (cohcarrier_h1 N
                              (group_carrier(unit_group(integer_mod_ring N)))
                              (ring_module Fr)) (jf (chp
                              ((hecke_local_projection O (gamma0_hecke_algebra
                              N sp) k pl theta) (heckerest N (hecke l 2)))))
                              z)},
             SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
               N))) (ring_module Fr))) bf /\
           bf HAS_SIZE 2
`;;

(* ------------------------------------------------------------------------- *)
(* The blocks of the statements, the labels of their hypotheses, and the     *)
(* fourth statement (the faithful action): FIN, ANT0, LEVEL, CORNER ==> an   *)
(* element of Th that kills Mo is 0.                                         *)
(* ------------------------------------------------------------------------- *)

let mlcm_b_vs,mlcm_b_ant,mlcm_b_cn =
  let vs,bod = strip_forall mlcm_b_tm in
  let a,c = dest_imp bod in vs,conjuncts a,c;;
let mlcm_m_vs,mlcm_m_ant,mlcm_m_cn =
  let vs,bod = strip_forall mlcm_m_tm in
  let a,c = dest_imp bod in vs,conjuncts a,c;;
if not(length mlcm_b_vs = 18 && length mlcm_b_ant = 43 &&
       length mlcm_m_vs = 22 && length mlcm_m_ant = 51)
then failwith "mlcm: the shape of the statements" else ();;

let mlcm_fin_labs = ["fS"; "fk"]
and mlcm_ant0_labs =
  ["n0"; "prS"; "dvr"; "ch0"; "res"; "cpl"; "thom"; "tbc"; "tT";
   "l0p"; "l0s"; "l0c"; "neis"; "iam"; "pp"; "p2"; "pnu"]
and mlcm_level_labs = ["L1"; "L2"; "L3"]
and mlcm_corner_labs =
  ["cmod"; "cbas"; "csc"; "cTl"; "split"; "i0n"; "pikh"; "piks"; "pikg";
   "cpar"; "eiso"; "eop"; "eTl"; "bT1"; "bT2"; "bT3"; "bT4"; "bT5"; "bT6"]
and mlcm_pt_labs = ["pthom"; "ptstr"]
and mlcm_point_labs =
  ["adv"; "amax"; "ach0"; "ahom"; "afin"; "aun"; "chom"; "cstr"; "cun"];;
let mlcm_core_labs =
  mlcm_fin_labs @ mlcm_ant0_labs @ mlcm_level_labs @ mlcm_corner_labs;;

let mlcm_v17 = butlast mlcm_b_vs;;
let mlcm_core_hyps = map (fun i -> el i mlcm_b_ant) (0--40);;
let mlcm_f_tm =
  let cn = mlcm_parse_ctx mlcm_v17
   ("!a. a IN ring_carrier " ^ mlcm_s_th ^ " /\\ " ^
    "(!x. x IN group_carrier " ^ mlcm_s_mo ^ " " ^
    "==> eT a x = group_id " ^ mlcm_s_mo ^ ") " ^
    "==> a = ring_0 " ^ mlcm_s_th) in
  list_mk_forall(mlcm_v17,mk_imp(list_mk_conj mlcm_core_hyps,cn));;

(* The hypotheses of a statement as labelled assumptions.                    *)

let MLCM_INTRO_TAC (labs:string list) : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(MLCM_LABELS labs);;

(* ------------------------------------------------------------------------- *)
(* The Hecke data of level N (MLT1_HECKEDATA) and the structure of their     *)
(* operator subalgebra (COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE) with   *)
(* H^1 as it occurs in a corner realization. Conjuncts: 0 H^1 is a module;   *)
(* 1 the operators of the generators are endomorphisms; 2 they commute; 3 to *)
(* 7 the ring operations; 8 the elements are endomorphisms; 9 they map H^1   *)
(* into itself; 10 the scalars and 11 the operators are elements.            *)
(* ------------------------------------------------------------------------- *)

let MLCM_TT_STRUCTURE =
  let th0 = ISPECL
   [`O:R ring`;
    `FST(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (ring_module (O:R ring)))`;
    `SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (ring_module (O:R ring)))`;
    `cohcarrier_gens N sp`;
    `cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module (O:R ring))`]
   COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE in
  let hdt = UNDISCH(ISPECL [`N:num`; `sp:num->bool`; `O:R ring`]
                     MLT1_HECKEDATA) in
  GENL [`N:num`; `sp:num->bool`; `O:R ring`]
   (DISCH `~(N = 0)` (REWRITE_RULE[PAIR] (CONJ hdt (MP th0 hdt))));;

(* The corner of an idempotent of a splitting is a submodule of H^1, and the *)
(* carrier of the group that it generates.                                   *)

let MLCM_CORNER_FACTS = prove
 (`!N (sp:num->bool) (O:R ring) n es ms i0.
        ~(N = 0) /\
        ihara_idempotent_splitting
         (cohcarrier_heckedata_op_subalgebra O
           (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (ring_module O))
           (cohcarrier_gens N sp)
           (cohcarrier_op_family N
             (group_carrier(unit_group(integer_mod_ring N)))
             (ring_module O))) n es ms /\
        i0 < n
        ==> submodule O
             (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
               (ring_module O))
             (IMAGE (es i0)
               (group_carrier(FST(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N)))
                 (ring_module O))))) /\
            group_carrier
             (subgroup_generated
               (FST(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N)))
                 (ring_module O)))
               (IMAGE (es i0)
                 (group_carrier(FST(cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N)))
                   (ring_module O)))))) =
            IMAGE (es i0)
             (group_carrier(FST(cohcarrier_h1 N
               (group_carrier(unit_group(integer_mod_ring N)))
               (ring_module O))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "n0 split i0n" THEN
  MLCM_USE ["n0"; "split"; "i0n"] (fun ths ->
    let cs = CONJUNCTS(MP (ISPECL [`N:num`; `sp:num->bool`; `O:R ring`]
                MLCM_TT_STRUCTURE) (el 0 ths)) in
    let esin = CONJUNCT1(MATCH_MP (CONJUNCT1(GEN_REWRITE_RULE I
                 [ihara_idempotent_splitting] (el 1 ths))) (el 2 ths)) in
    ASSUME_TAC(REWRITE_RULE[group_image]
     (MATCH_MP SUBMODULE_GROUP_IMAGE_GEN
       (CONJ (el 0 cs) (CONJ (el 0 cs) (MATCH_MP (el 8 cs) esin)))))) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MLRC_SUBMODULE_SUBGROUP)]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the setting that the three proofs share, as labelled         *)
(* assumptions (after MLCM_INTRO_TAC with the labels of FIN, ANT0, LEVEL,    *)
(* CORNER): the group of all units as a subgroup; O and k; the local algebra *)
(* Th with its residue map, structure map and projection (ML_T1_RING); H^1   *)
(* and the operators of the generators; the corner C; the isomorphism e of   *)
(* Mo onto C elementwise (MLRSQ_ISO_FACTS).                                  *)
(* ------------------------------------------------------------------------- *)

let MLCM_SETUP_TAC : tactic =
  LABEL_TAC "tsub"
   (ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF) THEN
  MLCM_USE ["dvr"; "res"] (fun ths ->
    MLCM_LABELS
     ["opid"; "odom"; "oloc"; "onoe"; "o10"; "kfld"; "plepi"; "plhom";
      "plsur"; "omax"]
     (MATCH_MP MLCM_RING_FACTS (end_itlist CONJ ths))) THEN
  MLCM_USE
   ["n0"; "prS"; "dvr"; "ch0"; "res"; "cpl"; "thom"; "tbc"; "tT"; "l0p";
    "l0s"; "l0c"; "neis"; "iam"] (fun ths ->
    MLCM_LABELS
     ["tres"; "hthom"; "htres"; "tnoe"; "tcpl"; "tbas"; "pjhom"; "pjres";
      "mone"; "texe"]
     (MATCH_MP ML_T1_RING (end_itlist CONJ ths))) THEN
  MLCM_USE ["n0"] (fun ths ->
    let cs = CONJUNCTS(MP (ISPECL [`N:num`; `sp:num->bool`; `O:R ring`]
                MLCM_TT_STRUCTURE) (el 0 ths)) in
    LABEL_TAC "h1mO" (el 0 cs) THEN LABEL_TAC "oph" (el 1 cs) THEN
    LABEL_TAC "opc" (el 2 cs)) THEN
  MLCM_USE ["n0"; "dvr"; "res"; "cpl"] (fun ths ->
    LABEL_TAC "h1fg"
     (CONJUNCT1(MATCH_MP MLT1_H1_BASIS (end_itlist CONJ ths)))) THEN
  MLCM_USE ["n0"; "split"; "i0n"] (fun ths ->
    MLCM_LABELS ["csub"; "ccar"]
     (MATCH_MP MLCM_CORNER_FACTS (end_itlist CONJ ths))) THEN
  MLCM_USE ["eiso"; "ccar"] (fun ths ->
    MLCM_LABELS ["ein"; "einj"; "esur"; "elin"; "eid"; "ediv"]
     (BETA_RULE(MATCH_MP MLRSQ_ISO_FACTS (end_itlist CONJ ths))));;

(* ========================================================================= *)
(* Section 3. THE MULTIPLICITY AT A POINT (ML_T1_CORNER_MULT).               *)
(* The point (Ap,hAp,chp) is the system of a newform f0 of a level M0        *)
(* dividing N (MLPT_POINT_NEWFORM); over Fr the part of the system on which  *)
(* the U_q with q^2 | N vanish has a basis of 2 (MLCM_PART_BASIS; (L3) gives *)
(* the count); it is the set of the statement: a class of the set is         *)
(* parabolic (MLCM_SPAN_PARABOLIC) and killed by those U_q (ML_T1_CORNER_UQ_ *)
(* AT_POINT); a class of the part is an eigenclass of every generator at     *)
(* values that reduce to thetabar, so it lies in the span of the corner      *)
(* (MLCRP_EIGENCLASS_IN_SPAN, MLCRE_EIGENSPACE_IN_CORNER).                   *)
(* ========================================================================= *)

(* The hypotheses, the setting, the facts of the point, the statement on the *)
(* U_t at the point.                                                         *)

let mlcm_m_tac_1 : tactic =
  MLCM_INTRO_TAC (mlcm_core_labs @ mlcm_point_labs @ ["fof"]) THEN
  MLCM_SETUP_TAC THEN
  MLCM_USE ["dvr"; "res"; "pp"; "pnu"; "adv"; "ach0"; "ahom"; "fof"]
   (fun ths ->
     MLCM_LABELS
      ["apid"; "adom"; "ffld"; "fch0"; "jmono"; "jhom"; "hinj"; "jhg"]
      (MATCH_MP MLCM_POINT_FACTS (end_itlist CONJ ths))) THEN
  MP_TAC(SPECL mlcm_m_vs ML_T1_CORNER_UQ_AT_POINT) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "t3" o CONJUNCT1);;

(* The newform (M0,f0,e0) of the point; what (L3) says about it; the system  *)
(* over Fr: e = jf o e0, c l = jf (chp (T_l)).                               *)

let mlcm_m_tac_2 : tactic =
  MLCM_USE ["pjhom"; "chom"] (fun ths ->
    LABEL_TAC "chj"
     (MATCH_MP RING_HOMOMORPHISM_COMPOSE (end_itlist CONJ ths))) THEN
  MLCM_USE ["n0"; "prS"; "adom"; "ach0"; "chj"] (fun ths ->
    MP_TAC(MATCH_MP MLPT_POINT_NEWFORM (end_itlist CONJ ths))) THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `f0:complex->complex`
   (fun th ->
      let v = fst(dest_exists(concl th)) in
      X_CHOOSE_THEN (mk_var("e0",type_of v))
       (MLCM_LABELS ["m0"; "nf"; "q1"; "ne"; "emono"; "eeval"]) th))) THEN
  SUBGOAL_THEN
   `!t. prime t /\ t divides N /\ ~(t EXP 2 divides N)
        ==> t divides M0 /\
            (qcoefficient (&1) f0 t = Cx(&1)
             ==> (thetabar:num+int->K) (INL t) = ring_1 k) /\
            (qcoefficient (&1) f0 t = --Cx(&1)
             ==> thetabar (INL t) = ring_neg k (ring_1 k))`
  (LABEL_TAC "lev") THENL
   [X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    MLCM_CTX_TAC ["Ap"; "hAp"; "chp"; "e0"] (fun vs ->
      USE_THEN "L3" (MP_TAC o SPECL
       [`t:num`; el 0 vs; el 1 vs; el 2 vs; `M0:num`;
        `f0:complex->complex`; el 3 vs])) THEN
    ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ q EXP 2 divides N ==> ~(q EXP 3 divides N)`
  (LABEL_TAC "cube") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "L1" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ q divides N /\ ~(q EXP 2 divides N) ==> q divides M0`
  (LABEL_TAC "levd") THENL
   [GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "lev" (fun lv ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP lv th))));
    ALL_TAC] THEN
  MLCM_USE ["emono"; "jmono"] (fun ths ->
    LABEL_TAC "monoF"
     (MATCH_MP RING_MONOMORPHISM_COMPOSE (end_itlist CONJ ths))) THEN
  MLCM_CTX_TAC
   ["!l. prime l /\\ ~(l IN sp) ==> jf (e0 (qcoefficient (&1) f0 l)) = " ^
    "jf (chp (" ^ mlcm_s_pj ^ " " ^ mlcm_s_tl ^ "))"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "evalF") THENL
     [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
      USE_THEN "eeval" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC]);;

(* The basis of the part of the system killed by the U_q with q^2 | N        *)
(* (MLCM_PART_BASIS), and the reduction of the statement to the equality of  *)
(* that part with the set of the statement, elementwise.                     *)

let mlcm_m_tac_3 : tactic =
  MLCM_CTX_TAC
   ["Fr"; "\\l. jf (chp (" ^ mlcm_s_pj ^ " " ^ mlcm_s_tl ^ "))"; "jf o e0"]
   (fun ts ->
     MP_TAC(REWRITE_RULE[o_THM] (ISPECL
      [`N:num`; `sp:num->bool`; el 0 ts; el 1 ts; `M0:num`;
       `f0:complex->complex`; el 2 ts] MLCM_PART_BASIS))) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:int^2^2->F` THEN
  REWRITE_TAC[IN_ELIM_THM];;

(* A class of the set of the statement lies in the part: it is parabolic     *)
(* (the corner consists of parabolic classes), and the U_q with q^2 | N kill *)
(* it (ML_T1_CORNER_UQ_AT_POINT).                                            *)

let mlcm_m_in_tac : tactic =
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zs") (LABEL_TAC "zl")) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MLCM_CTX_TAC ["\\v. jf (hAp v)"] (fun ts ->
      let castE = CONV_RULE(LAND_CONV(DEPTH_CONV BETA_CONV)) (ISPECL
        [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; hd ts]
        MLCM_CAST) in
      MLCM_USE ["tsub"; "jhg"; "cpar"] (fun ths ->
        MP_TAC(REWRITE_RULE[GSYM castE]
         (MATCH_MP MLCM_SPAN_PARABOLIC (end_itlist CONJ ths))))) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "zs" ACCEPT_TAC;
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "t3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]];;

(* A class of the part, first steps: z as a class over Fr, H^1 over Fr as a  *)
(* module, lifts cf g in O of the residues thetabar g, a nonzero class x0 of *)
(* the corner (Mo is not 0).                                                 *)

let mlcm_m_out_tac_1 : tactic =
  DISCH_THEN(MLCM_LABELS ["zp"; "zl"; "zk"]) THEN ASM_REWRITE_TAC[] THEN
  MLCM_USE ["zp"] (fun ths ->
    LABEL_TAC "zc" (MATCH_MP MLT1_PARABOLIC_IN_H1 (hd ths))) THEN
  SUBGOAL_THEN
   `module (Fr:F ring)
     (FST(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module Fr)),
      SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module Fr)))`
  (LABEL_TAC "h1mF") THENL
   [REWRITE_TAC[PAIR] THEN MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?cf:num+int->R.
        !gn. gn IN cohcarrier_gens N sp
             ==> cf gn IN ring_carrier O /\ (pl:R->K) (cf gn) = thetabar gn`
  (X_CHOOSE_THEN `cf:num+int->R` (LABEL_TAC "cf")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `gn:num+int` THEN DISCH_TAC THEN
    USE_THEN "tbc" (MP_TAC o SPEC `gn:num+int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "plsur" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MLCM_USE ["mone"] (fun ths ->
    MP_TAC(MATCH_MP MLCM_NONTRIVIAL_ELEMENT (hd ths))) THEN
  DISCH_THEN(CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "mmin") (LABEL_TAC "mmnz"))) THEN
  MLCM_CTX_TAC
   ["?x0. x0 IN " ^ mlcm_s_cor ^ " /\\ " ^
    "~(x0 = group_id (FST " ^ mlcm_s_h1 "O" ^ "))"; "e mm"] (fun ts ->
    SUBGOAL_THEN (el 0 ts)
     (X_CHOOSE_THEN `x0:int^2^2->R`
       (CONJUNCTS_THEN2 (LABEL_TAC "x0c") (LABEL_TAC "x0n"))) THENL
     [EXISTS_TAC (el 1 ts) THEN CONJ_TAC THENL
       [USE_THEN "ein" MATCH_MP_TAC THEN USE_THEN "mmin" ACCEPT_TAC;
        MLCM_USE ["einj"; "eid"; "mmin"; "mmnz"] (fun ths ->
          MESON_TAC(ths @ [GROUP_ID]))];
      ALL_TAC]);;

(* The value of a generator at a class z of the part, in Ap: an x of Ap with *)
(* x - hAp (cf gn) not a unit and op gn z = jf x z.                          *)
(* At a generator whose value is a scalar c0 of O (0, 1 or -1): x = hAp c0;  *)
(* the two parts that depend on the case are the residue of c0 (req_tac)     *)
(* and the equation of the operator (eig_tac). gs is the text of the         *)
(* generator. Assumptions used: "cfc" cf gn IN ring_carrier O.               *)

let mlcm_scalar_tac (c0:string) (gs:string) (req_tac:tactic)
                    (eig_tac:tactic) : tactic =
  MLCM_CTX_TAC
   [c0 ^ " IN ring_carrier O";
    "pl (" ^ c0 ^ ") = pl (cf " ^ gs ^ ")";
    "hAp (" ^ c0 ^ ")"] (fun ts ->
    SUBGOAL_THEN (el 0 ts) (LABEL_TAC "c0c") THENL
     [SIMP_TAC[RING_0; RING_1; RING_NEG]; ALL_TAC] THEN
    SUBGOAL_THEN (el 1 ts) (LABEL_TAC "req") THENL
     [req_tac; ALL_TAC] THEN
    EXISTS_TAC (el 2 ts) THEN REPEAT CONJ_TAC THENL
     [MLCM_USE ["ahom"; "c0c"] (fun ths ->
        ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
         (end_itlist CONJ ths)));
      MLCM_USE ["res"; "ahom"; "aun"; "c0c"; "cfc"; "req"] (fun ths ->
        ACCEPT_TAC(MATCH_MP MLCM_RESIDUE_NONUNIT (end_itlist CONJ ths)));
      eig_tac]);;

(* The images in Fr of the scalars 0, 1, -1 of O.                            *)

let mlcm_scalar_image_tac : tactic =
  MLCM_USE ["ahom"; "jhom"] (fun ths ->
    SIMP_TAC(RING_1::flat(map (fun th ->
      [MATCH_MP RING_HOMOMORPHISM_0 th; MATCH_MP RING_HOMOMORPHISM_1 th;
       MATCH_MP RING_HOMOMORPHISM_NEG th]) ths)));;

(* The case of T_l, l a prime outside sp (it does not divide N): x = chp     *)
(* (T_l); the difference is chp of an element of Th with residue 0.          *)

let mlcm_m_eig_t_tac : tactic =
  SUBGOAL_THEN
   `heckerest N (hecke l 2) IN ring_carrier (gamma0_hecke_algebra N sp)`
  (LABEL_TAC "tin") THENL
   [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MLCM_USE ["pjhom"; "tin"] (fun ths -> LABEL_TAC "pin"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
  MLCM_USE ["hthom"; "cfc"] (fun ths -> LABEL_TAC "hin"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
  MLCM_CTX_TAC
   ["hecke_local_residue O (gamma0_hecke_algebra N sp) k pl theta (" ^
    mlcm_s_pj ^ " " ^ mlcm_s_tl ^ ") = " ^
    "hecke_local_residue O (gamma0_hecke_algebra N sp) k pl theta (" ^
    mlcm_s_ht ^ " (cf (INL l)))";
    "chp (" ^ mlcm_s_pj ^ " " ^ mlcm_s_tl ^ ")"] (fun ts ->
    SUBGOAL_THEN (el 0 ts) (LABEL_TAC "req") THENL
     [MLCM_USE ["pjres"; "tin"] (fun ths ->
        SUBST1_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
      MLCM_USE ["htres"; "cfc"] (fun ths ->
        SUBST1_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
      USE_THEN "cfr" SUBST1_TAC THEN
      USE_THEN "tT" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC (el 1 ts)) THEN
  REPEAT CONJ_TAC THENL
   [MLCM_USE ["chom"; "pin"] (fun ths ->
      ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
       (end_itlist CONJ ths)));
    MLCM_USE ["cstr"; "cfc"] (fun ths ->
      SUBST1_TAC(SYM(MATCH_MP (el 0 ths) (el 1 ths)))) THEN
    MLCM_USE ["tres"; "chom"; "cun"; "pin"; "hin"; "req"] (fun ths ->
      ACCEPT_TAC(MATCH_MP MLCM_RESIDUE_NONUNIT (end_itlist CONJ ths)));
    REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    USE_THEN "zl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];;

(* The case of U_l, l a prime dividing N. If l^2 | N: x = 0 (U_l z = 0, and  *)
(* thetabar (INL l) = 0 by (L1)). If l || N: l divides M0 by (L3), U_l is    *)
(* the sign u of the newform on the part (ML_DSCALAR), and thetabar (INL l)  *)
(* is that sign by (L3): x = 1 or -1.                                        *)

let mlcm_m_eig_u_tac : tactic =
  let res_tac lab =
    USE_THEN "cfr" SUBST1_TAC THEN
    USE_THEN "plhom" (fun th -> SIMP_TAC
     [MATCH_MP RING_HOMOMORPHISM_0 th; MATCH_MP RING_HOMOMORPHISM_1 th;
      MATCH_MP RING_HOMOMORPHISM_NEG th; RING_1]) THEN
    CONV_TAC SYM_CONV THEN USE_THEN lab MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC
  and sign_tac =
    REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN mlcm_scalar_image_tac THEN
    USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] in
  ASM_CASES_TAC `l EXP 2 divides N` THENL
   [mlcm_scalar_tac "ring_0 O" "(INL l)"
     (USE_THEN "cfr" SUBST1_TAC THEN
      USE_THEN "plhom" (SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "L1" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]])
     (REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN mlcm_scalar_image_tac THEN
      USE_THEN "zk" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "h1mF" (fun th ->
        MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL th)) THEN
      USE_THEN "zc" ACCEPT_TAC);
    USE_THEN "lev" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MLCM_LABELS ["lm0"; "ls1"; "ls2"]) THEN
    MLCM_CTX_TAC
     ["Fr"; "\\l. jf (chp (" ^ mlcm_s_pj ^ " " ^ mlcm_s_tl ^ "))";
      "jf o e0"] (fun ts ->
       MP_TAC(REWRITE_RULE[o_THM] (ISPECL
        [`N:num`; `sp:num->bool`; el 0 ts; el 1 ts; `M0:num`;
         `f0:complex->complex`; el 2 ts; `l:num`] ML_DSCALAR))) THEN
    ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:F`
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "sc"))) THEN
    DISCH_THEN(DISJ_CASES_THEN
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [mlcm_scalar_tac "ring_1 O" "(INL l)" (res_tac "ls1") sign_tac;
      mlcm_scalar_tac "ring_neg O (ring_1 O)" "(INL l)" (res_tac "ls2")
       sign_tac]];;

(* The case of a diamond operator: the identity on the level (N, all units), *)
(* and thetabar (INR d) = 1 by (L2): x = 1.                                  *)

let mlcm_m_eig_d_tac : tactic =
  mlcm_scalar_tac "ring_1 O" "(INR d)"
   (USE_THEN "cfr" SUBST1_TAC THEN
    USE_THEN "plhom" (SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    CONV_TAC SYM_CONV THEN USE_THEN "L2" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC)
   (REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN mlcm_scalar_image_tac THEN
    MP_TAC(REWRITE_RULE[GSYM ring_module] (ISPECL
     [`Fr:F ring`; `N:num`; `ring_additive_group (Fr:F ring)`;
      `ring_mul (Fr:F ring)`; `d:int`; `z:int^2^2->F`]
     COHCARRIER_DIAMOND_TOP)) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "h1mF" (fun th ->
      MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL th)) THEN
    USE_THEN "zc" ACCEPT_TAC);;

(* The values av gn for all generators, by the three cases of a generator.   *)

let mlcm_m_out_tac_2 : tactic =
  MLCM_CTX_TAC
   ["?av. !gn. gn IN " ^ mlcm_s_gens ^ " ==> " ^
    "av gn IN ring_carrier Ap /\\ " ^
    "~ring_unit Ap (ring_sub Ap (av gn) (hAp (cf gn))) /\\ " ^
    mlcm_s_opf "Fr" ^ " gn z = SND " ^ mlcm_s_h1 "Fr" ^
    " (jf (av gn)) z"] (fun ts ->
    SUBGOAL_THEN (hd ts) (fun th ->
      let v = fst(dest_exists(concl th)) in
      X_CHOOSE_THEN (mk_var("av",type_of v)) (LABEL_TAC "aeig") th) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `gn:num+int` THEN DISCH_THEN(LABEL_TAC "gin") THEN
      USE_THEN "cf" (MP_TAC o SPEC `gn:num+int`) THEN
      ANTS_TAC THENL [USE_THEN "gin" ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cfc") (LABEL_TAC "cfr")) THEN
      USE_THEN "gin" (MP_TAC o
        REWRITE_RULE[cohcarrier_gens; IN_UNION; IN_ELIM_THM]) THEN
      DISCH_THEN(DISJ_CASES_THEN2
       (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THENL
       [mlcm_m_eig_t_tac; mlcm_m_eig_u_tac; mlcm_m_eig_d_tac];
      ALL_TAC]);;

(* The class z lies in the span of the corner: MLCRP_EIGENCLASS_IN_SPAN at   *)
(* all generators, the lifts cf, the values av and cs = the corner, which    *)
(* contains every class at which the operators minus the lifts are           *)
(* topologically nilpotent (MLCRE_EIGENSPACE_IN_CORNER).                     *)

let mlcm_m_out_tac_3 : tactic =
  let gv = `gn:num+int` and xv = `x:int^2^2->R` in
  let at_gn lab =
    USE_THEN lab (MP_TAC o SPEC gv) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  MLCM_CTX_TAC
   ["O"; "k"; "pl"; "Ap"; "hAp"; "Fr"; "jf"; "N"; mlcm_s_top; "sp";
    mlcm_s_gens; "cf"; mlcm_s_cor; "av"; "z";
    "ring_kernel (O,k) pl"; "FST " ^ mlcm_s_h1 "O"; "SND " ^ mlcm_s_h1 "O";
    mlcm_s_opf "O"; "n"; "es"; "ms"; "i0"; "pik"; "x0"; "\\v. jf (hAp v)"]
   (fun ts ->
    let inst = ISPECL (map (fun i -> el i ts) (0--14))
                 MLCRP_EIGENCLASS_IN_SPAN in
    let cs = conjuncts(lhand(concl inst)) in
    let cre = REWRITE_RULE[PAIR; ihara_corner_submodule; I_THM] (ISPECL
      [el 0 ts; el 15 ts; el 1 ts; el 2 ts; el 16 ts; el 17 ts; el 10 ts;
       el 18 ts; el 19 ts; el 20 ts; el 21 ts; el 22 ts; el 23 ts;
       el 11 ts; el 24 ts; xv] MLCRE_EIGENSPACE_IN_CORNER) in
    let ccs = conjuncts(lhand(concl cre)) in
    let castE = CONV_RULE(LAND_CONV(DEPTH_CONV BETA_CONV)) (ISPECL
      [el 7 ts; el 8 ts; el 25 ts] MLCM_CAST) in
    SUBGOAL_THEN (el 10 cs) ASSUME_TAC THENL
     [X_GEN_TAC gv THEN DISCH_TAC THEN at_gn "cf" THEN at_gn "aeig" THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 13 cs) ASSUME_TAC THENL
     [X_GEN_TAC gv THEN DISCH_TAC THEN at_gn "aeig" THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 9 cs) ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN (el 11 cs) ASSUME_TAC THENL
     [X_GEN_TAC xv THEN STRIP_TAC THEN
      SUBGOAL_THEN (el 13 ccs) ASSUME_TAC THENL
       [X_GEN_TAC gv THEN DISCH_TAC THEN at_gn "cf" THEN at_gn "pikg" THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC cre THEN ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC inst THEN ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[GSYM castE]));;

(* ------------------------------------------------------------------------- *)
(* (M) The multiplicity 2 at every point.                                    *)
(* ------------------------------------------------------------------------- *)

let ML_T1_CORNER_MULT = MLCM_PROVE
 (mlcm_m_tm,
  mlcm_m_tac_1 THEN mlcm_m_tac_2 THEN mlcm_m_tac_3 THEN EQ_TAC THENL
   [mlcm_m_out_tac_1 THEN mlcm_m_out_tac_2 THEN mlcm_m_out_tac_3;
    mlcm_m_in_tac]);;

(* ========================================================================= *)
(* Section 4. THE RANK CLAUSES AND THE FAITHFUL ACTION (ML_T1_CORNER_RANK,   *)
(* ML_T1_CORNER_FAITHFUL). Th acts on the corner C through e: ac a y =       *)
(* e (eT a (ei y)), ei the inverse of e. MLCM_RANK_H1 at sm = C, this        *)
(* action, the T_l (l outside sp), the points of Th (GAMMA0_HECKE_LOCAL_     *)
(* ALGEBRA_POINTS) with their fraction rings and dm = 2 (the multiplicity    *)
(* ML_T1_CORNER_MULT at every point) gives: rank C = 2 rank Th, the part of  *)
(* C killed by the kernel of an O-point has rank 2, and Th acts faithfully   *)
(* on C. Everything is carried back to Mo along e.                           *)
(* ========================================================================= *)

(* A set lemma for the generators of Th.                                     *)

let MLCM_IMAGE_COMPOSE_GSPEC = prove
 (`!(f:B->C) (h:A->B) P.
        IMAGE (\l. f (h l)) {l | P l} = IMAGE f {h l | l | P l}`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

(* The points of Th; Th is finite and without torsion over O; the inverse ei *)
(* of e; the action of Th on the corner; Mo and the corner as modules over   *)
(* O; the corner is finite free of the dimension of Mo.                      *)

let mlcm_bf_tac_1 : tactic =
  MLCM_USE ["dvr"; "res"; "cpl"; "fk"; "ch0"; "n0"; "prS"; "thom"]
   (fun ths ->
     let hy = end_itlist CONJ ths in
     let cl = CONJUNCTS
       (MATCH_MP GAMMA0_HECKE_LOCAL_ALGEBRA_REDUCED_FINITE hy) in
     LABEL_TAC "tfa" (el 3 cl) THEN LABEL_TAC "ttf" (el 4 cl) THEN
     MP_TAC(MATCH_MP GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS hy)) THEN
  DISCH_THEN(fun th ->
    let vs = fst(strip_exists(concl th)) in
    let nv = map2 (fun s v -> mk_var(s,type_of v))
                  ["np"; "pa"; "ha"; "chi"] vs in
    EVERY_TCL (map X_CHOOSE_THEN nv)
              (MLCM_LABELS ["pts"; "pinj"; "pcond"]) th) THEN
  MLCM_USE ["eiso"] (fun ths ->
    MP_TAC(REWRITE_RULE[group_isomorphism]
     (CONJUNCT2(REWRITE_RULE[module_isomorphism] (hd ths))))) THEN
  DISCH_THEN(fun th ->
    let v = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN (mk_var("ei",type_of v)) (LABEL_TAC "gis") th) THEN
  MLCM_USE ["gis"; "ccar"] (fun ths ->
    let cl = CONJUNCTS(REWRITE_RULE[el 1 ths]
      (REWRITE_RULE[group_isomorphisms; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] (el 0 ths))) in
    LABEL_TAC "eiin" (el 4 cl) THEN LABEL_TAC "eie" (el 8 cl) THEN
    LABEL_TAC "eei" (el 9 cl)) THEN
  MLCM_USE ["cmod"; "gis"] (fun ths ->
    LABEL_TAC "acmod"
     (MATCH_MP MLCM_MODULE_TRANSPORT (end_itlist CONJ ths))) THEN
  MLCM_CTX_TAC
   ["module O (" ^ mlcm_s_mo ^ ",(\\c x. eT (" ^ mlcm_s_ht ^ " c) x))";
    "module O (subgroup_generated (FST " ^ mlcm_s_h1 "O" ^ ") " ^
    mlcm_s_cor ^ ",SND " ^ mlcm_s_h1 "O" ^ ")"] (fun ts ->
    SUBGOAL_THEN (el 0 ts) (LABEL_TAC "momod") THENL
     [REWRITE_TAC[ETA_AX] THEN MLCM_USE ["hthom"; "cmod"] (fun ths ->
        ACCEPT_TAC(MATCH_MP MODULE_RESTRICT_SCALARS (end_itlist CONJ ths)));
      ALL_TAC] THEN
    SUBGOAL_THEN (el 1 ts) (LABEL_TAC "cgmod") THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN REWRITE_TAC[PAIR] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  MLCM_USE ["o10"; "momod"; "cgmod"; "cbas"; "eiso"] (fun ths ->
    let ff = REWRITE_RULE[GSYM finite_free_module] (el 3 ths)
    and iso = MATCH_MP ISOMORPHIC_MODULE_ISOMORPHISM (el 4 ths) in
    MLCM_LABELS ["ffC"; "dimC"]
     (MATCH_MP MODULE_DIMENSION_ISOMORPHIC_FINITE_FREE
       (end_itlist CONJ [el 0 ths; el 1 ths; el 2 ths; ff; iso])));;

(* The instance of MLCM_RANK_H1 (in beta normal form, the set of the primes  *)
(* outside sp unfolded) and the conjuncts of its antecedent: 0 the group;    *)
(* 1-11 O and the points; 12 the corner a submodule; 13 its finite basis;    *)
(* 14 the action; 15 the scalars; 16 the T_l in Th; 17 they generate Th      *)
(* with the scalars; 18 the hypothesis at every point.                       *)

let mlcm_bf_args =
  ["O"; "k"; "pl"; mlcm_s_th; mlcm_s_ht; "N"; mlcm_s_top; mlcm_s_cor;
   "\\a y. e (eT a (ei y))"; "{l | prime l /\\ ~(l IN sp)}";
   "\\l. " ^ mlcm_s_pj ^ " " ^ mlcm_s_tl; "2"; "np"; "pa"; "ha"; "chi";
   "\\i. fraction_ring (pa i)";
   "\\i. ring_fractionate (pa i) {a | ring_regular (pa i) a}";
   "\\i l. cohcarrier_hecke_t N " ^ mlcm_s_top ^
   " l (ring_module (fraction_ring (pa i)))"];;

let mlcm_bf_inst_tac (ttac:thm -> term list -> tactic) : tactic =
  MLCM_CTX_TAC mlcm_bf_args (fun ts ->
    let inst = REWRITE_RULE[IN_ELIM_THM]
                (BETA_RULE(ISPECL ts MLCM_RANK_H1)) in
    ttac inst (conjuncts(lhand(concl inst))));;

(* The conjuncts 13, 15, 16, 17.                                             *)

let mlcm_bf_tac_2 : tactic =
  mlcm_bf_inst_tac (fun inst cs ->
    SUBGOAL_THEN (el 13 cs) ASSUME_TAC THENL
     [USE_THEN "ffC" (ACCEPT_TAC o REWRITE_RULE[finite_free_module]);
      ALL_TAC] THEN
    SUBGOAL_THEN (el 15 cs) ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`c:R`; `y:int^2^2->R`] THEN STRIP_TAC THEN
      MLCM_CTX_TAC ["ei (y:int^2^2->R)"] (fun us ->
        USE_THEN "elin" (MP_TAC o SPECL [`c:R`; hd us])) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "eiin" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN USE_THEN "eei" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (el 16 cs) (LABEL_TAC "tlc") THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `gamma0_hecke_algebra N sp` THEN
      CONJ_TAC THENL [USE_THEN "pjhom" ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN UNDISCH_TAC `~((l:num) IN sp)` THEN REWRITE_TAC[] THEN
      USE_THEN "prS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 17 cs) ASSUME_TAC THENL
     [MLCM_CTX_TAC
       [mlcm_s_pj; "\\l:num. heckerest N (hecke l 2)";
        "\\l:num. prime l /\\ ~(l IN sp)"] (fun us ->
         SUBST1_TAC(BETA_RULE(ISPECL us MLCM_IMAGE_COMPOSE_GSPEC))) THEN
      MLCM_USE ["n0"; "prS"; "dvr"; "res"; "cpl"; "thom"] (fun ths ->
        ACCEPT_TAC(CONJUNCT2(CONJUNCT2
         (MATCH_MP MLRSQ_HECKE_LOCAL_FACTS (end_itlist CONJ ths)))));
      ALL_TAC]);;

(* The conjunct 18: at the point i, with Fri = fraction_ring (pa i): the     *)
(* field of fractions; T_l on a class of the corner over Fri is the class of *)
(* ac (T_l) y (MLLIFT_COEFF_MAP_HECKE_T and the corner clause on T_l); T_l   *)
(* is an endomorphism of H^1 over Fri; the multiplicity 2.                   *)

let mlcm_bf_point_tac : tactic =
  let s_fr = "(fraction_ring (pa i))"
  and s_jf = "(ring_fractionate (pa i) {a | ring_regular (pa i) a})" in
  let nz_tac = MATCH_MP_TAC PRIME_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC in
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "pts" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MLCM_LABELS
   ["i_dvr"; "i_max"; "i_ch0"; "i_hom"; "i_fin"; "i_un"; "i_chom";
    "i_cstr"; "i_cun"]) THEN
  MLCM_CTX_TAC ["field_of_fractions (pa i," ^ s_fr ^ ") " ^ s_jf]
   (fun ts ->
     SUBGOAL_THEN (hd ts) (LABEL_TAC "frac") THENL
      [REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
       USE_THEN "i_dvr" MP_TAC THEN REWRITE_TAC[DVR] THEN
       MESON_TAC[PID_IMP_INTEGRAL_DOMAIN];
       ALL_TAC]) THEN
  MLCM_USE
   ["dvr"; "res"; "pp"; "pnu"; "i_dvr"; "i_ch0"; "i_hom"; "frac"]
   (fun ths ->
     LABEL_TAC "i_jhg"
      (el 7 (CONJUNCTS(MATCH_MP MLCM_POINT_FACTS (end_itlist CONJ ths))))) THEN
  CONJ_TAC THENL [USE_THEN "frac" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `y:int^2^2->R`] THEN STRIP_TAC THEN
    MLCM_USE ["csub"] (fun ths ->
      MP_TAC(SPEC `y:int^2^2->R` (REWRITE_RULE[SUBSET]
        (MATCH_MP MLRC_SUBMODULE_SUBSET (hd ths))))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "yc")] THEN
    MLCM_CTX_TAC ["ei (y:int^2^2->R)"] (fun us ->
      USE_THEN "eTl" (MP_TAC o SPECL [`l:num`; hd us])) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "eiin" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "eei" (MP_TAC o SPEC `y:int^2^2->R`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MLCM_CTX_TAC
     [s_fr; "ring_module " ^ s_fr; "\\v. " ^ s_jf ^ " (ha i v)"] (fun us ->
      MP_TAC(REWRITE_RULE[cohcarrier_coeff_map; o_DEF] (ISPECL
       [`O:R ring`; el 0 us; `N:num`;
        `group_carrier(unit_group(integer_mod_ring N))`; `l:num`;
        `ring_module (O:R ring)`; el 1 us; el 2 us; `y:int^2^2->R`]
       MLLIFT_COEFF_MAP_HECKE_T))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND] THEN nz_tac;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MLCM_CTX_TAC
     [s_fr; "ring_additive_group " ^ s_fr; "ring_mul " ^ s_fr] (fun us ->
      MP_TAC(REWRITE_RULE[GSYM ring_module] (ISPECL
       [el 0 us; `N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
        `l:num`; el 1 us; el 2 us] COHCARRIER_HECKE_T_HOMOMORPHISM))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN nz_tac;
      DISCH_THEN ACCEPT_TAC];
    MLCM_CTX_TAC ["pa (i:num)"; "ha (i:num)"; "chi (i:num)"; s_fr; s_jf]
     (fun us ->
       let fty = hd(snd(dest_type(type_of(el 3 us)))) in
       MP_TAC(SPECL (mlcm_v17 @ us)
        (INST_TYPE [fty,`:F`] ML_T1_CORNER_MULT))) THEN
    ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN ACCEPT_TAC]];;

(* The instance applied: "c1" the rank of the corner, "c2" the rank of the   *)
(* part of an O-point, "c3" the faithful action on the corner.               *)

let mlcm_bf_tac_3 : tactic =
  mlcm_bf_inst_tac (fun inst cs ->
    SUBGOAL_THEN (el 18 cs) ASSUME_TAC THENL
     [mlcm_bf_point_tac; ALL_TAC] THEN
    MP_TAC inst THEN ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(MLCM_LABELS ["c1"; "c2"; "c3"]));;

let mlcm_bf_tac : tactic =
  MLCM_SETUP_TAC THEN mlcm_bf_tac_1 THEN mlcm_bf_tac_2 THEN mlcm_bf_tac_3;;

(* ------------------------------------------------------------------------- *)
(* (F) Th acts faithfully on Mo: an element that kills Mo kills the corner   *)
(* (through e), so it is 0.                                                  *)
(* ------------------------------------------------------------------------- *)

let ML_T1_CORNER_FAITHFUL = MLCM_PROVE
 (mlcm_f_tm,
  MLCM_INTRO_TAC mlcm_core_labs THEN mlcm_bf_tac THEN
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ain") (LABEL_TAC "akill")) THEN
  USE_THEN "c3" (fun th ->
    MATCH_MP_TAC(MP th (ARITH_RULE `~(2 = 0)`))) THEN
  CONJ_TAC THENL [USE_THEN "ain" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
  MLCM_CTX_TAC ["ei (y:int^2^2->R)"] (fun us ->
    USE_THEN "akill" (MP_TAC o SPEC (hd us))) THEN
  ANTS_TAC THENL
   [USE_THEN "eiin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "eid" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* (B) The rank clauses. First part: the rank 2 at the point piT, the part E *)
(* of Mo killed by the kernel of piT as a submodule (MLPR_KERNEL_PART_       *)
(* SUBMODULE), e as a homomorphism into H^1, and the dimension of the image  *)
(* of E (MLCM_DIMENSION_TRANSPORT).                                          *)
(* ------------------------------------------------------------------------- *)

let mlcm_b_tac_1 : tactic =
  let s_st = "(\\c x. eT (" ^ mlcm_s_ht ^ " c) x)" in
  MLCM_CTX_TAC ["piT"] (fun ts ->
    USE_THEN "c2" (MP_TAC o SPEC (hd ts))) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "c2p")] THEN
  MLCM_CTX_TAC
   ["O"; mlcm_s_th; mlcm_s_ht; mlcm_s_mo; s_st; "eT";
    "ring_kernel (" ^ mlcm_s_th ^ ",O) piT"] (fun ts ->
    MP_TAC(ISPECL ts MLPR_KERNEL_PART_SUBMODULE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hthom" ACCEPT_TAC; USE_THEN "momod" ACCEPT_TAC;
      USE_THEN "cmod" ACCEPT_TAC; REWRITE_TAC[];
      REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "esubm")] THEN
  MLCM_CTX_TAC
   ["module_homomorphism O ((" ^ mlcm_s_mo ^ "," ^ s_st ^ "),FST " ^
    mlcm_s_h1 "O" ^ ",SND " ^ mlcm_s_h1 "O" ^ ") e";
    "module O (FST " ^ mlcm_s_h1 "O" ^ ",SND " ^ mlcm_s_h1 "O" ^ ")"]
   (fun ts ->
    SUBGOAL_THEN (el 0 ts) (LABEL_TAC "ehomH") THENL
     [MLCM_USE ["eiso"] (fun ths ->
        MP_TAC(CONJUNCT1(REWRITE_RULE[module_isomorphism] (hd ths)))) THEN
      REWRITE_TAC[module_homomorphism;
                  GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 1 ts) (LABEL_TAC "h1mOp") THENL
     [REWRITE_TAC[PAIR] THEN USE_THEN "h1mO" ACCEPT_TAC; ALL_TAC]);;

(* Second part: the dimension of E is that of its image under e ("dimE");    *)
(* the image is the part of the corner killed by the kernel of piT ("imE").  *)

let mlcm_b_tac_2 : tactic =
  let s_st = "(\\c x. eT (" ^ mlcm_s_ht ^ " c) x)" and yv = `y:int^2^2->R` in
  MLCM_CTX_TAC
   ["O"; mlcm_s_mo; s_st; "FST " ^ mlcm_s_h1 "O"; "SND " ^ mlcm_s_h1 "O";
    "e"] (fun ts ->
    USE_THEN "esubm" (fun es ->
      MP_TAC(ISPECL (ts @ [rand(concl es)]) MLCM_DIMENSION_TRANSPORT))) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "dimE")] THEN
  MLCM_CTX_TAC ["e"] (fun ts ->
    USE_THEN "esubm" (fun es -> USE_THEN "c2p" (fun c2 ->
      let k_tm = rand(lhand(rand(lhand(concl c2)))) in
      let im = mk_icomb(mk_icomb(`IMAGE:(A->B)->(A->bool)->B->bool`,hd ts),
                        rand(concl es)) in
      SUBGOAL_THEN (mk_eq(im,k_tm)) (LABEL_TAC "imE")))) THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC yv THEN
    GEN_REWRITE_TAC LAND_CONV [IN_IMAGE] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(fun th ->
        let v = fst(dest_exists(concl th)) in
        X_CHOOSE_THEN (mk_var("xm",type_of v))
         (CONJUNCTS_THEN2 SUBST1_TAC
           (CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xk"))) th) THEN
      CONJ_TAC THENL
       [USE_THEN "ein" MATCH_MP_TAC THEN USE_THEN "xin" ACCEPT_TAC;
        ALL_TAC] THEN
      MLCM_USE ["eie"; "xin"] (fun ths ->
        REWRITE_TAC[MATCH_MP (el 0 ths) (el 1 ths)]) THEN
      GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "xk" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
      USE_THEN "eid" ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "yk")) THEN
      MLCM_CTX_TAC ["ei (y:int^2^2->R)"] (fun us -> EXISTS_TAC (hd us)) THEN
      REPEAT CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "eei" MATCH_MP_TAC THEN
        USE_THEN "yin" ACCEPT_TAC;
        USE_THEN "eiin" MATCH_MP_TAC THEN USE_THEN "yin" ACCEPT_TAC;
        GEN_TAC THEN DISCH_THEN(LABEL_TAC "tk") THEN
        USE_THEN "einj" MATCH_MP_TAC THEN REWRITE_TAC[GROUP_ID] THEN
        CONJ_TAC THENL
         [USE_THEN "cmod" (fun th ->
            MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
          CONJ_TAC THENL
           [USE_THEN "tk" (MP_TAC o
              REWRITE_RULE[ring_kernel; IN_ELIM_THM]) THEN
            SIMP_TAC[];
            USE_THEN "eiin" MATCH_MP_TAC THEN USE_THEN "yin" ACCEPT_TAC];
          USE_THEN "eid" SUBST1_TAC THEN USE_THEN "yk" MATCH_MP_TAC THEN
          USE_THEN "tk" ACCEPT_TAC]]];
    ALL_TAC];;

(* Third part: the rank of E is 2; E is not 0 (the zero submodule has        *)
(* dimension 0: MLCRP_TRIVIAL_MODULE_DIMENSION); rank Mo = rank C = 2 * rank *)
(* Th.                                                                       *)

let mlcm_b_tac_3 : tactic =
  (fun (asl,w) ->
     SUBGOAL_THEN (last(conjuncts w)) (LABEL_TAC "r2") (asl,w)) THENL
   [USE_THEN "dimE" (SUBST1_TAC o SYM) THEN
    USE_THEN "imE" SUBST1_TAC THEN USE_THEN "c2p" ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN(fun eq -> USE_THEN "r2" (MP_TAC o REWRITE_RULE[eq])) THEN
    MLCM_USE ["o10"; "momod"] (fun ths ->
      REWRITE_TAC[MATCH_MP MLCRP_TRIVIAL_MODULE_DIMENSION
                   (end_itlist CONJ ths)]) THEN
    ARITH_TAC;
    USE_THEN "r2" SUBST1_TAC THEN
    USE_THEN "dimC" (SUBST1_TAC o SYM) THEN
    USE_THEN "c1" SUBST1_TAC THEN
    REWRITE_TAC[algebra_module];
    USE_THEN "r2" ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* (B) The eigenspace of a point of Th over O in Mo is not 0, has rank 2,    *)
(* and rank Mo = 2 * rank Th.                                                *)
(* ------------------------------------------------------------------------- *)

let ML_T1_CORNER_RANK = MLCM_PROVE
 (mlcm_b_tm,
  MLCM_INTRO_TAC (mlcm_core_labs @ mlcm_pt_labs) THEN mlcm_bf_tac THEN
  mlcm_b_tac_1 THEN mlcm_b_tac_2 THEN mlcm_b_tac_3);;

(* ========================================================================= *)
(* Section 5. THE RANK INEQUALITY OF THE RUNG (ML_T1_RUNG_RANK_LE): the two  *)
(* eigenspaces, at the level N and at the level N q^2, have rank 2 by the    *)
(* rank clauses at both levels; the hypotheses of the level N q^2 that are   *)
(* not among those of the statement are three facts of arithmetic and the    *)
(* modular level N q^2 (MLRSQ_MODULAR_LEVEL_SQ).                             *)
(* ========================================================================= *)

let MLCM_LEM_NZ = prove
 (`!N q. ~(N = 0) /\ prime q ==> ~(N * q EXP 2 = 0)`,
  REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN MESON_TAC[PRIME_0]);;

let MLCM_LEM_PRIMES = prove
 (`!N q (sp:num->bool).
     (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\ prime q /\ q IN sp
     ==> (!r1. prime r1 /\ r1 divides N * q EXP 2 ==> r1 IN sp)`,
  SMT_TAC[PRIME_DIVPROD; PRIME_DIVEXP; DIVIDES_PRIME_PRIME]);;

let MLCM_LEM_NONEIS = prove
 (`!(sp:num->bool) (tb:num+int->K) (tb':num+int->K) l0 (c:K).
     (!l. prime l /\ ~(l IN sp) ==> tb' (INL l) = tb (INL l)) /\
     prime l0 /\ ~(l0 IN sp) /\ ~(tb (INL l0) = c)
     ==> ~(tb' (INL l0) = c)`,
  MESON_TAC[]);;

(* (C) Indices in the 80 antecedents of the statement: 2 ~(N = 0), 3 the     *)
(* primes of N in sp, 11 prime l0, 12 ~(l0 IN sp), 14 not Eisenstein,        *)
(* 19 prime q, 21 q IN sp, 24 thetabar' = thetabar outside sp.               *)

let ML_T1_RUNG_RANK_LE =
  let bth = ML_T1_CORNER_RANK and sth = MLRSQ_MODULAR_LEVEL_SQ in
  let vs,bod = strip_forall mlcm_c_tm in
  let ant,cn = dest_imp bod in
  let cs = conjuncts ant in
  let hy = CONJUNCTS(ASSUME ant) in
  let v s = find (fun x -> fst(dest_var x) = s) vs in
  let nq = mlcm_parse_ctx [v "N"; v "q"] "N * q EXP 2" in
  let b1 = ISPECL (map v ["N"; "sp"; "O"; "k"; "pl"; "theta"; "thetabar";
                          "l0"; "p"; "eT"; "bT"; "n"; "es"; "ms"; "i0";
                          "pik"; "e"; "piT"]) bth in
  let c1 = MP b1 (mlcm_prove_conj hy (lhand(concl b1))) in
  let f_nz = MATCH_MP MLCM_LEM_NZ
               (mlcm_prove_conj hy (mk_conj(el 2 cs,el 19 cs))) in
  let f_pr = MATCH_MP MLCM_LEM_PRIMES
               (mlcm_prove_conj hy
                 (list_mk_conj [el 3 cs; el 19 cs; el 21 cs])) in
  let f_ne = MATCH_MP MLCM_LEM_NONEIS
               (mlcm_prove_conj hy
                 (list_mk_conj [el 24 cs; el 11 cs; el 12 cs; el 14 cs])) in
  let s1 = ISPECL (map (fun x -> v (fst(dest_var x)))
                       (fst(strip_forall(concl sth)))) sth in
  let f_ml = MP s1 (mlcm_prove_conj hy (lhand(concl s1))) in
  let b2 = ISPECL ([nq] @ map v ["sp"; "O"; "k"; "pl"; "theta'";
                     "thetabar'"; "l0"; "p"; "eT'"; "bT'"; "n'"; "es'";
                     "ms'"; "i0'"; "pik'"; "e'"; "piT'"]) bth in
  let c2 = MP b2 (mlcm_prove_conj (hy @ [f_nz; f_pr; f_ne; f_ml])
                                  (lhand(concl b2))) in
  let e1 = CONJUNCT2(CONJUNCT2 c1) and e2 = CONJUNCT2(CONJUNCT2 c2) in
  let eqth = MK_COMB(AP_TERM `(<=):num->num->bool` e2,e1) in
  let th = EQ_MP (SYM eqth) (ARITH_RULE `(2:num) <= 2`) in
  if not(aconv (concl th) cn) then failwith "ML_T1_RUNG_RANK_LE" else
  GENL vs (DISCH ant th);;

(* ------------------------------------------------------------------------- *)
(* The statements against their terms (alpha-equality).                      *)
(* ------------------------------------------------------------------------- *)

if not(aconv (concl ML_T1_CORNER_MULT) mlcm_m_tm &&
       aconv (concl ML_T1_CORNER_RANK) mlcm_b_tm &&
       aconv (concl ML_T1_RUNG_RANK_LE) mlcm_c_tm &&
       aconv (concl ML_T1_CORNER_FAITHFUL) mlcm_f_tm)
then failwith "ml_aut_cornermult: a statement differs from its term"
else ();;

the_interface := ml_aut_cornermult_saved_interface;;
type_invention_error := ml_aut_cornermult_saved_tie;;
