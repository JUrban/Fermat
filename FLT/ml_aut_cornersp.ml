(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE CORNER OF ONE LEVEL AT TWO  *)
(* SETS OF PRIMES. The localized cohomology of Gamma_0(N) at a system of     *)
(* Hecke eigenvalues does not depend on the set of primes at which the Hecke *)
(* operators are left out, as long as the Galois representation of the       *)
(* system gives the eigenvalue at each prime that is put back.               *)
(*                                                                           *)
(* Setting (the notions of FLT/ml_aut_t1.ml): N the level, sp a finite       *)
(* set of primes that contains the primes of N and p, l a complete discrete  *)
(* valuation ring of characteristic 0 with residue map pl onto k, thetabar a *)
(* system of eigenvalues in k, Mo = cohcarrier_ml_at l N top sp k pl         *)
(* thetabar the localized cohomology (top = the units of Z/N), a corner      *)
(* realization (eT, bT, n, es, ms, i0, pik, e) of it: an action eT of the    *)
(* local Hecke algebra Th away from sp and an l-linear isomorphism e of Mo   *)
(* onto the corner es i0 (H^1(Gamma_0(N), l)), and a representation rT of    *)
(* the Galois group over Th with the traces T_q at the Frobenius elements    *)
(* outside sp that reduces to r. Let sm be a subset of sp that contains the  *)
(* primes of N and p, such that the trace of r at the Frobenius elements at  *)
(* q is thetabar (INL q) for the primes q of sp outside sm.                  *)
(*                                                                           *)
(* ML_T1_CORNER_SP: then there is an l-linear isomorphism psi of the         *)
(* localized cohomology M0 at the set sm (with the constants acting) onto Mo *)
(* (with l acting through Th) such that the trace of rT at a Frobenius       *)
(* element at a prime lp outside sp acts on psi x as psi (T_lp x).           *)
(* MLJP_CORNER_SP is the same theorem under the four clauses of the          *)
(* representation that the proof uses (rT is adic, reduces to r, has the     *)
(* traces T_q at the Frobenius elements outside sp, is unramified outside    *)
(* N p), for the families of levels whose representations have other         *)
(* clauses at p; ML_T1_CORNER_SP has the eight clauses of ML_T1_RHO.         *)
(*                                                                           *)
(* How the proof goes. Let C1 = es i0 (H^1) be the corner at sp. (1) At a    *)
(* prime q of sp outside sm (it does not divide N and is not p) the operator *)
(* T_q acts on C1 as an element tq of Th: the trace of rT at a Frobenius     *)
(* element at q (ML_T1_HECKE_AT_Q); its residue is the trace of r, which is  *)
(* thetabar (INL q); so T_q - c, c a lift of thetabar (INL q), is            *)
(* topologically nilpotent on C1 (MLJP_LOCAL_ALGEBRA_NILPOTENT: Th is local  *)
(* and finite over l). The operators of the generators at sp are so on C1 by *)
(* the character of the corner ring (MLCR_SPLITTING_CHARACTER_NILPOTENT).    *)
(* (2) A nonzero class at which all the operators of a family of Hecke data  *)
(* are topologically nilpotent after subtraction of lifts of the residues is *)
(* killed by no polynomial outside the maximal ideal of the residues: the    *)
(* localized module is not zero (MLJP_HECKEDATA_ML_NONTRIVIAL; the maximal   *)
(* ideal of the operator algebra at the class by MLRC_COMMUTING_FAMILY_      *)
(* CORNER, the value of a polynomial modulo it by induction on polynomials,  *)
(* MLJP_POLY_VALUE_MOD_IDEAL). So the level N is modular at sm and has a     *)
(* corner realization there (ML_T1_CORNER), with corner C0. (3) C0 = C1: a   *)
(* class at which the operators of all generators are topologically          *)
(* nilpotent lies in the corner (MLCRE_EIGENSPACE_IN_CORNER), and they are   *)
(* so on the other corner (MLJP_CORNER_SUBSET, both ways). (4) psi is the    *)
(* isomorphism at sm followed by the inverse of e (MLJP_ISOMORPHISM_COMMON_  *)
(* TARGET); both isomorphisms carry the variable of T_lp to the operator     *)
(* T_lp.                                                                     *)
(*                                                                           *)
(* Section 1 holds the general lemmas (no level, no Hecke algebra): MLJP_    *)
(* MODULE_RESTRICT_SCALARS, MLJP_MODULE_ISOMORPHISM_ACTION_EQ, MLJP_         *)
(* ISOMORPHISM_COMMON_TARGET, MLJP_LOCAL_ALGEBRA_NILPOTENT, MLJP_POLY_VALUE_ *)
(* MOD_IDEAL, MLJP_HECKEDATA_ML_NONTRIVIAL, MLJP_CORNER_SUBSET. No new       *)
(* constant. It pins the numeral priorities after its needs lines and        *)
(* restores the interface at its end.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

let ml_aut_cornersp_saved_tie = !type_invention_error;;

(* The needs lines. Every line is used; names that need it (the last line    *)
(* names the file of the theorem on which ML_T1_HECKE_AT_Q rests):           *)
(*   ml_aut_rungrank_q.ml    ML_T1_HECKE_AT_Q; in its closure ML_T1_RING,    *)
(*                           MLT1_HECKEDATA, MLT1_H1_BASIS, MLT1_MO_BASIS,   *)
(*                           MLT1_TTL, MLT1_TTL_CARRIER, ML_T1_RHO (FLT/     *)
(*                           FLT/ml_aut_t1.ml), MLRF_FROBENIUS_IN_GALOIS_    *)
(*                           GROUP (ml_p_refine_trace.ml),                   *)
(*                           MLLIFT_MODULE_LOCALIZATION_NONTRIVIAL           *)
(*                           (ml_aut_lift.ml), QBAR_SETTING_FROBENIUS_AT_    *)
(*                           PRIME_EXISTS, COHCARRIER_HECKEDATA_OP_ALG_HOM_  *)
(*                           FACTS, QHL_OP_SUBALGEBRA_FINITE, FINITE_        *)
(*                           ALGEBRA_LOCAL_SMUL_TOPOLOGICALLY_NILPOTENT      *)
(*   ml_aut_t1c_q1a.ml       ML_T1_CORNER                                    *)
(*   ml_aut_cornerr_build.ml MLCR_SPLITTING_CHARACTER_NILPOTENT, MLCR_       *)
(*                           CORNER_NONZERO; in its closure MLRC_COMMUTING_  *)
(*                           FAMILY_CORNER, MLRC_NILPOTENT_TRANSPORT, MLRC_  *)
(*                           CORNER_ACTION (ml_p_refine_coh.ml), MLCR_ITER_  *)
(*                           RESTRICTION (ml_aut_cornerr.ml)                 *)
(*   ml_aut_cornerr_ringlemmas.ml  MLCRE_EIGENSPACE_IN_CORNER, MLCRE_RING_   *)
(*                           FACTS, MLCRE_CORNER_ISO_FACTS                   *)
(* The line of iharacornergen.ml adds no file: it is an order line. Without  *)
(* it that file would be read, inside the fourth line, under numeral         *)
(* priorities that no fresh load of it gives; here it is read under those of *)
(* its own fresh load (num, real, int, with complex last).                   *)

type_invention_error := false;;
needs "FLT/ml_aut_rungrank_q.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_t1c.ml";;
(* order line: priorities num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/iharacornergen.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_cornerr_build.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_cornerr_ringlemmas.ml";;
needs "FLT/cohlevelprime.ml";;
(* MG_ES0_OF_G1_LEVEL: the Galois representations at the points of the Hecke *)
(* algebras.                                                                 *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;

let ml_aut_cornersp_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Hidden assumptions: a universally quantified assumption is kept in the    *)
(* form I p, which no rewriting touches, and is taken out by name.           *)
(* ------------------------------------------------------------------------- *)

let mljp_hide th = EQ_MP (SYM(ISPEC (concl th) I_THM)) th;;
let mljp_show th = EQ_MP (ISPEC (rand(concl th)) I_THM) th;;
let mljp_open th =
  let c = concl th in
  if is_comb c && is_const(rator c) && fst(dest_const(rator c)) = "I"
  then mljp_show th else th;;
let MLJP_HIDE_TAC s th = LABEL_TAC s (mljp_hide th);;
let MLJP_USE s ttac = USE_THEN s (ttac o mljp_open);;
let MLJP_REMOVE s ttac = REMOVE_THEN s (ttac o mljp_open);;
(* a clause is labelled; hidden when it is quantified or an implication *)
let MLJP_CLAUSE_TAC s th =
  let c = concl th in
  if is_forall c || is_exists c || is_imp c then MLJP_HIDE_TAC s th
  else LABEL_TAC s th;;

(* ------------------------------------------------------------------------- *)
(* Tools for the long statements. A term given as a string is read with the  *)
(* types of the free variables of the goal and of its assumptions; a         *)
(* variable is chosen or generalized under a given name with the type of the *)
(* bound variable; a cited theorem is instantiated and its antecedent is     *)
(* proved from the assumptions, conjunct by conjunct, up to alpha            *)
(* equivalence (a conjunct that rewrites to T by beta reduction is proved    *)
(* so).                                                                      *)
(* ------------------------------------------------------------------------- *)

let mljp_parse_ctx (fvs:term list) (s:string) =
  let ptm,l = (parse_preterm o lex o explode) s in
  if l <> [] then failwith "mljp_parse_ctx: unparsed input" else
  let env = map (fun v -> let n,ty = dest_var v in n,pretype_of_type ty)
                fvs in
  term_of_preterm(retypecheck env ptm);;

let MLJP_CTX_TAC (ss:string list) (ttac:term list -> tactic) : tactic =
  fun (asl,w) ->
    let fvs = freesl (w::map (concl o snd) asl) in
    ttac (map (mljp_parse_ctx fvs) ss) (asl,w);;

let MLJP_X_CHOOSE_THEN (nm:string) (ttac:thm_tactic) : thm_tactic =
  fun th ->
    let v = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN (mk_var(nm,type_of v)) ttac th;;

let MLJP_X_GEN_TAC (nm:string) : tactic =
  fun (asl,w) ->
    let v = fst(dest_forall w) in
    X_GEN_TAC (mk_var(nm,type_of v)) (asl,w);;

let mljp_conj_of (pool:thm list) (tm:term) =
  let rec go t =
    try find (fun th -> aconv (concl th) t) pool
    with Failure _ ->
      if is_conj t then let a,b = dest_conj t in CONJ (go a) (go b) else
      try EQT_ELIM (REWRITE_CONV[] t)
      with Failure _ ->
        let s = string_of_term t in
        failwith ("mljp_conj_of: no theorem for: " ^
                  String.sub s 0 (min 400 (String.length s))) in
  go tm;;

(* th at the terms args, its instance changed by rule (I, or a rewriting to  *)
(* fold pairs and to beta-reduce), the antecedent proved from pool           *)
let mljp_cite (rule:thm->thm) (pool:thm list) (th:thm) (args:term list) =
  let i = rule (ISPECL args th) in
  MP i (mljp_conj_of pool (lhand(concl i)));;

(* mk gets: the parser in the context of the goal, the assumption of a       *)
(* label (shown when hidden), and all the assumptions (shown); the theorem   *)
(* it returns is added under the label lab (hidden when it is quantified or  *)
(* an implication)                                                           *)
let MLJP_FWD_TAC (lab:string)
      (mk:(string->term)->(string->thm)->thm list->thm) : tactic =
  fun (asl,w) ->
    let fvs = freesl (w::map (concl o snd) asl) in
    let get s = mljp_open (assoc s asl) in
    let pool = map (mljp_open o snd) asl in
    MLJP_CLAUSE_TAC lab (mk (mljp_parse_ctx fvs) get pool) (asl,w);;

(* the conjuncts nums of the assumption lab, under the given labels: plain   *)
(* (false) or hidden (true); the assumption itself is removed                *)
let MLJP_SPLIT_TAC (lab:string) (nums:(string * int * bool) list) : tactic =
  MLJP_REMOVE lab (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,n,hid) ->
      (if hid then MLJP_HIDE_TAC else LABEL_TAC) s (el n cs)) nums);;

(* the goal as a conjunction of assumptions (shown), up to alpha equivalence *)
let MLJP_POOL_TAC : tactic =
  fun (asl,w) ->
    ACCEPT_TAC (mljp_conj_of (map (mljp_open o snd) asl) w) (asl,w);;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Restriction of scalars along a ring homomorphism, with the action written *)
(* \a x. e (h a) x (MODULE_RESTRICT_SCALARS has \a. e (h a)); a module       *)
(* isomorphism stays one when the action of the source is changed to one     *)
(* that agrees with it on the carriers.                                      *)
(* ------------------------------------------------------------------------- *)

let MLJP_MODULE_RESTRICT_SCALARS = prove
 (`!(r:A ring) (r':C ring) (h:A->C) (G:B group) (e:C->B->B).
        ring_homomorphism(r,r') h /\ module r' (G,e)
        ==> module r (G,\a x. e (h a) x)`,
  REWRITE_TAC[ring_homomorphism; module_def; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

let MLJP_MODULE_ISOMORPHISM_ACTION_EQ = prove
 (`!(r:R ring) (G:A group) (s:R->A->A) s' (N:B group#(R->B->B)) f.
        module_isomorphism r ((G,s),N) f /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> s a x = s' a x)
        ==> module_isomorphism r ((G,s'),N) f`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_isomorphism; module_homomorphism] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two modules that are isomorphic to one module N are isomorphic, by a map  *)
(* psi with h o psi = f on the first.                                        *)
(* ------------------------------------------------------------------------- *)

let MLJP_ISOMORPHISM_COMMON_TARGET = prove
 (`!(r:R ring) (M1:A group#(R->A->A)) (M2:B group#(R->B->B))
    (N:C group#(R->C->C)) f h.
        module r M1 /\ module r M2 /\
        module_isomorphism r (M1,N) f /\ module_isomorphism r (M2,N) h
        ==> ?psi. module_isomorphism r (M1,M2) psi /\
                  (!x. x IN group_carrier(FST M1)
                       ==> psi x IN group_carrier(FST M2) /\
                           h (psi x) = f x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:R ring`; `G1:A group`; `s1:R->A->A`; `G2:B group`; `s2:R->B->B`;
    `G3:C group`; `s3:R->C->C`; `f:A->C`; `h:B->C`] THEN
  REWRITE_TAC[module_isomorphism; module_homomorphism;
              GROUP_ISOMORPHISM_SUBSET; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,n) -> MLJP_CLAUSE_TAC s (el n cs))
     ["m1",0; "m2",1; "fc",2; "fm",3; "fl",4; "fs",7; "fi",8; "hc",9;
      "hm",10; "hl",11; "hs",14; "hi",15]) THEN
  SUBGOAL_THEN
   `(!a x. a IN ring_carrier r /\ x IN group_carrier G1
           ==> (s1:R->A->A) a x IN group_carrier G1) /\
    (!a y. a IN ring_carrier r /\ y IN group_carrier G2
           ==> (s2:R->B->B) a y IN group_carrier G2)`
  (CONJUNCTS_THEN2 (MLJP_HIDE_TAC "c1") (MLJP_HIDE_TAC "c2")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_SMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?psi:A->B. !x. x IN group_carrier G1
                   ==> psi x IN group_carrier G2 /\ (h:B->C) (psi x) = f x`
  (X_CHOOSE_THEN `psi:A->B` (MLJP_HIDE_TAC "k")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MLJP_USE "hs" (MP_TAC o SPEC `(f:A->C) x`) THEN
    ANTS_TAC THENL
     [MLJP_USE "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `psi:A->B` THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G1 ==> (psi:A->B) x IN group_carrier G2`
  (MLJP_HIDE_TAC "pc") THENL
   [GEN_TAC THEN DISCH_TAC THEN MLJP_USE "k" (MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G1 /\ y IN group_carrier G1
          ==> (psi:A->B) (group_mul G1 x y) = group_mul G2 (psi x) (psi y)`
  (MLJP_HIDE_TAC "pm") THENL
   [REPEAT STRIP_TAC THEN MLJP_USE "hi" MATCH_MP_TAC THEN
    SUBGOAL_THEN `group_mul G1 (x:A) y IN group_carrier G1` ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MLJP_USE "k" (fun th ->
      MP_TAC(SPEC `group_mul G1 (x:A) y` th) THEN MP_TAC(SPEC `y:A` th) THEN
      MP_TAC(SPEC `x:A` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      MLJP_USE "hm" (MP_TAC o SPECL [`(psi:A->B) x`; `(psi:A->B) y`]) THEN
      MLJP_USE "fm" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier r /\ x IN group_carrier G1
          ==> (psi:A->B) ((s1:R->A->A) a x) = (s2:R->B->B) a (psi x)`
  (MLJP_HIDE_TAC "pl") THENL
   [REPEAT STRIP_TAC THEN MLJP_USE "hi" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(s1:R->A->A) a x IN group_carrier G1` ASSUME_TAC THENL
     [MLJP_USE "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MLJP_USE "k" (fun th ->
      MP_TAC(SPEC `(s1:R->A->A) a x` th) THEN MP_TAC(SPEC `x:A` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      MLJP_USE "c2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MLJP_USE "hl" (MP_TAC o SPECL [`a:R`; `(psi:A->B) x`]) THEN
      MLJP_USE "fl" (MP_TAC o SPECL [`a:R`; `x:A`]) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G2
        ==> ?x. x IN group_carrier G1 /\ (psi:A->B) x = z`
  (MLJP_HIDE_TAC "ps") THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MLJP_USE "fs" (MP_TAC o SPEC `(h:B->C) z`) THEN
    ANTS_TAC THENL
     [MLJP_USE "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MLJP_USE "hi" MATCH_MP_TAC THEN
    MLJP_USE "k" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G1 /\ y IN group_carrier G1 /\
          (psi:A->B) x = psi y ==> x = y`
  (MLJP_HIDE_TAC "pj") THENL
   [REPEAT STRIP_TAC THEN MLJP_USE "fi" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MLJP_USE "k" (fun th ->
      MP_TAC(SPEC `y:A` th) THEN MP_TAC(SPEC `x:A` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MLJP_POOL_TAC);;

(* ------------------------------------------------------------------------- *)
(* A local ring s that is a finite algebra over r (with maximal ideal mo)    *)
(* acts on a module G; e is an r-linear map of G into a module W; an element *)
(* t of s is congruent to the scalar c modulo the maximal ideal of s and     *)
(* acts on G as the operator op on W (e (t z) = op (e z)). Then op - c is    *)
(* topologically nilpotent at every e z: the non-unit t - c acts so on G     *)
(* (FINITE_ALGEBRA_LOCAL_SMUL_TOPOLOGICALLY_NILPOTENT), and the nilpotence   *)
(* is carried along e (MLRC_NILPOTENT_TRANSPORT).                            *)
(* ------------------------------------------------------------------------- *)

let MLJP_LOCAL_ALGEBRA_NILPOTENT = prove
 (`!(r:R ring) mo (s:T ring) hs ms (G:X group) (sr:T->X->X) so
    (W:M group#(R->M->M)) (e:X->M) (op:M->M) t c.
        finite_algebra (r,s) hs /\ maximal_ideal r mo /\
        local_ring s /\ maximal_ideal s ms /\
        module s (G,sr) /\ module r (G,so) /\
        (!a z. a IN ring_carrier r /\ z IN group_carrier G
               ==> sr (hs a) z = so a z) /\
        module r W /\ module_homomorphism r ((G,so),W) e /\
        t IN ring_carrier s /\ c IN ring_carrier r /\
        ring_sub s t (hs c) IN ms /\
        (!z. z IN group_carrier G ==> e (sr t z) = op (e z))
        ==> !z j. z IN group_carrier G
                  ==> ?d. ITER d (\y. group_div (FST W) (op y) (SND W c y))
                                 (e z) IN
                          module_ideal_pow r W mo j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,c) -> MLJP_CLAUSE_TAC s c)
     (zip ["fa"; "mx"; "lo"; "mxs"; "ms"; "mr"; "cp"; "mw"; "eh"; "tc";
           "cc"; "xm"; "it"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `ring_homomorphism (r:R ring,s:T ring) hs`
  (LABEL_TAC "hh") THENL
   [USE_THEN "fa" MP_TAC THEN SIMP_TAC[finite_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `(hs:R->T) c IN ring_carrier s` (LABEL_TAC "hc") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub s (t:T) ((hs:R->T) c) IN ring_carrier s`
  (LABEL_TAC "uc") THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "eh" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[FST; SND]
               (GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th)) in
    LABEL_TAC "eg" (el 0 cs) THEN MLJP_HIDE_TAC "el" (el 1 cs)) THEN
  USE_THEN "ms" (MLJP_HIDE_TAC "sm" o MATCH_MP MODULE_SMUL) THEN
  MAP_EVERY X_GEN_TAC [`z:X`; `j:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC MLRC_NILPOTENT_TRANSPORT THEN
  MAP_EVERY EXISTS_TAC
   [`(G:X group,so:R->X->X)`; `(sr:T->X->X) (ring_sub s t ((hs:R->T) c))`;
    `group_carrier (G:X group)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "mx" (ACCEPT_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL);
    X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(sr:T->X->X) t y IN group_carrier G /\
      sr ((hs:R->T) c) y IN group_carrier G /\
      sr (ring_sub s t (hs c)) y IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MLJP_USE "sm" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ms" (MP_TAC o SPECL [`t:T`; `(hs:R->T) c`; `y:X`] o
      MATCH_MP MODULE_SUB_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "eg" (MP_TAC o
      SPECL [`(sr:T->X->X) t y`; `(sr:T->X->X) ((hs:R->T) c) y`] o
      MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MLJP_USE "it" (MP_TAC o SPEC `y:X`) THEN
    MLJP_USE "cp" (MP_TAC o SPECL [`c:R`; `y:X`]) THEN
    MLJP_USE "el" (MP_TAC o SPECL [`c:R`; `y:X`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    MP_TAC(ISPECL
     [`r:R ring`; `s:T ring`; `hs:R->T`; `mo:R->bool`; `ms:T->bool`;
      `G:X group`; `sr:T->X->X`; `so:R->X->X`;
      `ring_sub s (t:T) ((hs:R->T) c)`]
     FINITE_ALGEBRA_LOCAL_SMUL_TOPOLOGICALLY_NILPOTENT) THEN
    ANTS_TAC THENL [MLJP_POOL_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `d:num` THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The value of a polynomial modulo an ideal. Let hp be a ring homomorphism  *)
(* of a polynomial ring over r into tb that is hb on the constants, mm an    *)
(* ideal of tb and c i scalars with hp (X_i) - hb (c i) in mm. Then hp p -   *)
(* hb (p (c)) lies in mm for every polynomial p, p (c) being the value of p  *)
(* at the c i (induction on polynomials).                                    *)
(* ------------------------------------------------------------------------- *)

let MLJP_POLY_VALUE_MOD_IDEAL =
  let add_lemma = RING_RULE
   `!(r:A ring) x y a b.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r (ring_add r x y) (ring_add r a b) =
            ring_add r (ring_sub r x a) (ring_sub r y b)`
  and mul_lemma = RING_RULE
   `!(r:A ring) x y a b.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r (ring_mul r x y) (ring_mul r a b) =
            ring_add r (ring_mul r (ring_sub r x a) y)
                       (ring_mul r a (ring_sub r y b))` in
  prove
 (`!(r:R ring) (tb:T ring) (gens:G->bool) hp hb mm (c:G->R).
        ring_homomorphism (poly_ring r gens,tb) hp /\
        ring_homomorphism (r,tb) hb /\ ring_ideal tb mm /\
        (!a. a IN ring_carrier r ==> hp (poly_const r a) = hb a) /\
        (!i. i IN gens
             ==> c i IN ring_carrier r /\
                 ring_sub tb (hp (poly_var r i)) (hb (c i)) IN mm)
        ==> !p. p IN ring_carrier(poly_ring r gens)
                ==> ring_sub tb (hp p) (hb (poly_extend (r,r) I c p)) IN mm`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,c) -> MLJP_CLAUSE_TAC s c)
     (zip ["hph"; "hbh"; "id"; "hc"; "hv"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (r:R ring) (gens:G->bool),r)
      (poly_extend (r,r) I (c:G->R))`
  (LABEL_TAC "pe") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I] THEN GEN_TAC THEN DISCH_TAC THEN
    MLJP_USE "hv" (MP_TAC o SPEC `i:G`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (r:R ring) (gens:G->bool))
        ==> (hp:((G->num)->R)->T) p IN ring_carrier tb /\
            (hb:R->T) (poly_extend (r,r) I (c:G->R) p) IN ring_carrier tb`
  (MLJP_HIDE_TAC "car") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `poly_ring (r:R ring) (gens:G->bool)`;
      EXISTS_TAC `r:R ring`] THEN
    ASM_REWRITE_TAC[POLY_EXTEND];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:R` THEN DISCH_TAC THEN
    MLJP_USE "hc" (MP_TAC o SPEC `a:R`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_I; I_THM] THEN
    SUBGOAL_THEN `(hb:R->T) a IN ring_carrier tb` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; IN_RING_IDEAL_0];
    X_GEN_TAC `i:G` THEN DISCH_TAC THEN
    MLJP_USE "hv" (MP_TAC o SPEC `i:G`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_I];
    ALL_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:(G->num)->R`; `y:(G->num)->R`] THEN STRIP_TAC THEN
  MLJP_USE "car" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
      `(x:(G->num)->R) IN ring_carrier(poly_ring r gens)`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
      `(y:(G->num)->R) IN ring_carrier(poly_ring r gens)`))) THEN
  USE_THEN "hbh" (fun th ->
    MP_TAC(SPECL [`poly_extend (r,r) I (c:G->R) x`;
                  `poly_extend (r,r) I (c:G->R) y`]
            (MATCH_MP RING_HOMOMORPHISM_ADD th)) THEN
    MP_TAC(SPECL [`poly_extend (r,r) I (c:G->R) x`;
                  `poly_extend (r,r) I (c:G->R) y`]
            (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  USE_THEN "pe" (fun th ->
    MP_TAC(SPECL [`x:(G->num)->R`; `y:(G->num)->R`]
            (MATCH_MP RING_HOMOMORPHISM_ADD th)) THEN
    MP_TAC(SPECL [`x:(G->num)->R`; `y:(G->num)->R`]
            (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  USE_THEN "hph" (fun th ->
    MP_TAC(SPECL [`x:(G->num)->R`; `y:(G->num)->R`]
            (MATCH_MP RING_HOMOMORPHISM_ADD th)) THEN
    MP_TAC(SPECL [`x:(G->num)->R`; `y:(G->num)->R`]
            (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  ASM_REWRITE_TAC[POLY_EXTEND] THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THENL
   [MP_TAC(ISPECL
     [`tb:T ring`; `(hp:((G->num)->R)->T) x`; `(hp:((G->num)->R)->T) y`;
      `(hb:R->T) (poly_extend (r,r) I (c:G->R) x)`;
      `(hb:R->T) (poly_extend (r,r) I (c:G->R) y)`] add_lemma) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`tb:T ring`; `(hp:((G->num)->R)->T) x`; `(hp:((G->num)->R)->T) y`;
      `(hb:R->T) (poly_extend (r,r) I (c:G->R) x)`;
      `(hb:R->T) (poly_extend (r,r) I (c:G->R) y)`] mul_lemma) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Hecke data (gens, op) on a finitely generated module W over a complete    *)
(* noetherian local ring r with residue map rs onto k, a system th of        *)
(* residues with lifts c, and ONE nonzero class v0 at which every op i - c i *)
(* is topologically nilpotent: the localization of W at the kernel of the    *)
(* evaluation at th is not zero. (The class lies in the corner of the        *)
(* idempotent of a maximal ideal mm of the operator algebra that contains    *)
(* every op i - c i and the maximal ideal of r, MLRC_COMMUTING_FAMILY_       *)
(* CORNER; a polynomial p is congruent modulo mm to its value at c, MLJP_    *)
(* POLY_VALUE_MOD_IDEAL; if the value of p at th is not zero that value is   *)
(* a unit, p acts outside mm, hence invertibly on the corner.)               *)
(* ------------------------------------------------------------------------- *)

let MLJP_HECKEDATA_ML_NONTRIVIAL =
  let sub_lemma = RING_RULE
   `!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r x (ring_sub r x y) = y` in
  prove
 (`!(r:R ring) (k:K ring) rs (W:M group) so (gens:G->bool) (op:G->M->M)
    (th:G->K) (c:G->R) v0.
        noetherian_ring r /\ residue_map (r,k) rs /\
        adically_complete r (ring_kernel (r,k) rs) /\
        module r (W,so) /\ finitely_generated_module r (W,so) /\
        (!i. i IN gens ==> module_homomorphism r ((W,so),(W,so)) (op i)) /\
        (!i i' x. i IN gens /\ i' IN gens /\ x IN group_carrier W
                  ==> op i (op i' x) = op i' (op i x)) /\
        (!i. i IN gens ==> c i IN ring_carrier r /\ rs (c i) = th i) /\
        v0 IN group_carrier W /\ ~(v0 = group_id W) /\
        (!i j. i IN gens
               ==> ?d. ITER d (\y. group_div W (op i y) (so (c i) y)) v0 IN
                       module_ideal_pow r (W,so) (ring_kernel (r,k) rs) j)
        ==> ~(group_carrier
               (FST(cohcarrier_heckedata_ml r (W,so) gens op k rs th)) =
              {group_id
               (FST(cohcarrier_heckedata_ml r (W,so) gens op k rs th))})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun t ->
    MAP_EVERY (fun (s,c) -> MLJP_CLAUSE_TAC s c)
     (zip ["nr"; "rm"; "ac"; "mr"; "fg"; "oph"; "opc"; "lift"; "v0c";
           "v0n"; "nil"] (CONJUNCTS t))) THEN
  USE_THEN "rm" (fun t ->
    LABEL_TAC "lo" (MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING t) THEN
    LABEL_TAC "fk" (MATCH_MP RESIDUE_MAP_FIELD t) THEN
    LABEL_TAC "mx" (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL t) THEN
    LABEL_TAC "ep" (CONJUNCT1(REWRITE_RULE[residue_map] t))) THEN
  USE_THEN "ep" (LABEL_TAC "rh" o CONJUNCT1 o REWRITE_RULE[ring_epimorphism])
  THEN
  USE_THEN "mr" (MLJP_HIDE_TAC "soW" o MATCH_MP MODULE_SMUL) THEN
  SUBGOAL_THEN
   `(!i y. i IN gens /\ y IN group_carrier W
           ==> (op:G->M->M) i y IN group_carrier W) /\
    (!i. i IN gens ==> (c:G->R) i IN ring_carrier r) /\
    (!i. i IN gens ==> (th:G->K) i IN ring_carrier k)`
  (CONJUNCTS_THEN2 (MLJP_HIDE_TAC "opW")
    (CONJUNCTS_THEN2 (MLJP_HIDE_TAC "cR") (MLJP_HIDE_TAC "thk"))) THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MLJP_USE "oph" (MP_TAC o SPEC `i:G`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `y:M` o REWRITE_RULE[FST] o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      MLJP_USE "lift" (MP_TAC o SPEC `i:G`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      MLJP_USE "lift" (MP_TAC o SPEC `i:G`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MLJP_FWD_TAC "fct" (fun tm get pool ->
    mljp_cite I pool COHCARRIER_HECKEDATA_OP_ALG_HOM_FACTS
     [`r:R ring`; `W:M group`; `so:R->M->M`; `gens:G->bool`;
      `op:G->M->M`]) THEN
  MLJP_FWD_TAC "fin" (fun tm get pool ->
    mljp_cite I pool QHL_OP_SUBALGEBRA_FINITE
     [`r:R ring`; `W:M group`; `so:R->M->M`; `gens:G->bool`;
      `op:G->M->M`]) THEN
  MLJP_SPLIT_TAC "fct"
   ["hbh",0,false; "hph",1,false; "pv",3,true; "pc",4,true;
    "mod",5,false] THEN
  ABBREV_TAC
   `tb = cohcarrier_heckedata_op_subalgebra (r:R ring)
           (W:M group,so:R->M->M) (gens:G->bool) (op:G->M->M)` THEN
  ABBREV_TAC
   `hp = cohcarrier_heckedata_op_alg_hom (r:R ring)
           (W:M group,so:R->M->M) (gens:G->bool) (op:G->M->M)` THEN
  ABBREV_TAC `mo = ring_kernel (r:R ring,k:K ring) rs` THEN
  ABBREV_TAC
   `Pf = IMAGE (\i:G. RESTRICTION (group_carrier (W:M group))
                       ((op:G->M->M) i),(c:G->R) i) gens` THEN
  ABBREV_TAC
   `Xf = IMAGE (\i:G. RESTRICTION (group_carrier (W:M group))
                       ((op:G->M->M) i)) gens` THEN
  SUBGOAL_THEN
   `(!a y. a IN ring_carrier r /\ y IN group_carrier W
           ==> RESTRICTION (group_carrier (W:M group)) ((so:R->M->M) a) y =
               so a y) /\
    (!f a. (f,a) IN (Pf:(M->M)#R->bool)
           ==> f IN ring_carrier (tb:(M->M)ring) /\ a IN ring_carrier r) /\
    (!f. f IN (Xf:(M->M)->bool) <=> ?a:R. (f,a) IN Pf) /\
    ring_carrier(subring_generated (tb:(M->M)ring)
      (Xf UNION IMAGE (\a:R. RESTRICTION (group_carrier (W:M group))
                               ((so:R->M->M) a)) (ring_carrier r))) =
    ring_carrier tb /\
    (!f a j. (f,a) IN (Pf:(M->M)#R->bool)
             ==> ?d. ITER d (\y. group_div W (f y) ((so:R->M->M) a y)) v0 IN
                     module_ideal_pow r (W,so) mo j)`
  (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,n) -> MLJP_CLAUSE_TAC s (el n cs))
     ["rsc",0; "pin",1; "xch",2; "gen",3; "nilp",4]) THENL
   [REPEAT CONJ_TAC THENL
     [SIMP_TAC[RESTRICTION];
      EXPAND_TAC "Pf" THEN REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`f:M->M`; `a:R`] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:G` (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) ASSUME_TAC)) THEN
      MLJP_USE "pv" (MP_TAC o SPEC `i:G`) THEN
      MLJP_USE "cR" (MP_TAC o SPEC `i:G`) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      EXPAND_TAC "Xf" THEN EXPAND_TAC "Pf" THEN
      REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN MESON_TAC[];
      EXPAND_TAC "Xf" THEN EXPAND_TAC "tb" THEN
      REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN REWRITE_TAC[SUBSET_REFL];
      EXPAND_TAC "Pf" THEN REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`f:M->M`; `a:R`; `j:num`] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:G` (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) ASSUME_TAC)) THEN
      MLJP_USE "nil" (MP_TAC o SPECL [`i:G`; `j:num`]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `d:num` THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MLCR_ITER_RESTRICTION THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:M` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MLJP_USE "opW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MLJP_USE "soW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MLJP_USE "cR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MLJP_FWD_TAC "cor" (fun tm get pool ->
    mljp_cite (REWRITE_RULE[]) pool MLRC_COMMUTING_FAMILY_CORNER
     [`r:R ring`; `mo:R->bool`; `tb:(M->M)ring`;
      `\a:R. RESTRICTION (group_carrier (W:M group)) ((so:R->M->M) a)`;
      `W:M group`; `so:R->M->M`; `Pf:(M->M)#R->bool`; `Xf:(M->M)->bool`;
      `v0:M`]) THEN
  MLJP_REMOVE "cor" (X_CHOOSE_THEN `mm:(M->M)->bool`
   (X_CHOOSE_THEN `ex:M->M` (fun th ->
      MAP_EVERY (fun (s,c) -> MLJP_CLAUSE_TAC s c)
       (zip ["mxm"; "res"; "mom"; "exc"; "exi"; "exn"; "exo"; "chr"]
            (CONJUNCTS th))))) THEN
  USE_THEN "mxm" (LABEL_TAC "idm" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  (* the class v0 lies in the corner of ex, and ex fixes it *)
  SUBGOAL_THEN `(ex:M->M) v0 = v0` (LABEL_TAC "exv") THENL
   [MP_TAC(ISPECL [`tb:(M->M)ring`; `W:M group`; `ex:M->M`; `ex:M->M`;
                   `v0:M`] MLRC_CORNER_ACTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MLJP_USE "chr" (fun th -> REWRITE_TAC[th]) THEN
      MLJP_POOL_TAC;
      DISCH_THEN(ACCEPT_TAC o el 2 o CONJUNCTS)];
    ALL_TAC] THEN
  (* a polynomial is congruent to its value at c modulo mm *)
  SUBGOAL_THEN
   `!i. i IN gens
        ==> (c:G->R) i IN ring_carrier r /\
            ring_sub tb ((hp:((G->num)->R)->M->M) (poly_var r i))
                        (RESTRICTION (group_carrier (W:M group))
                           ((so:R->M->M) (c i))) IN (mm:(M->M)->bool)`
  (MLJP_HIDE_TAC "hvm") THENL
   [X_GEN_TAC `i:G` THEN DISCH_TAC THEN
    MLJP_USE "cR" (MP_TAC o SPEC `i:G`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN MLJP_USE "pv" (MP_TAC o SPEC `i:G`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN MLJP_USE "res" MATCH_MP_TAC THEN
    EXPAND_TAC "Pf" THEN REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN
    EXISTS_TAC `i:G` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MLJP_FWD_TAC "kp" (fun tm get pool ->
    mljp_cite (REWRITE_RULE[]) pool MLJP_POLY_VALUE_MOD_IDEAL
     [`r:R ring`; `tb:(M->M)ring`; `gens:G->bool`;
      `hp:((G->num)->R)->M->M`;
      `\a:R. RESTRICTION (group_carrier (W:M group)) ((so:R->M->M) a)`;
      `mm:(M->M)->bool`; `c:G->R`]) THEN
  (* the localized module *)
  REWRITE_TAC[cohcarrier_heckedata_ml] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:R ring) (gens:G->bool)`;
    `ring_carrier(poly_ring (r:R ring) (gens:G->bool)) DIFF
     cohcarrier_heckedata_mtheta r gens (k:K ring) rs th`;
    `cohcarrier_heckedata_module (r:R ring) (W:M group,so:R->M->M)
       (gens:G->bool) op`]
   MLLIFT_MODULE_LOCALIZATION_NONTRIVIAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN
      ASM_REWRITE_TAC[] THEN MLJP_USE "thk" ACCEPT_TAC;
      MATCH_MP_TAC MODULE_COHCARRIER_HECKEDATA_MODULE THEN MLJP_POOL_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[cohcarrier_heckedata_module; FST; SND] THEN
  EXISTS_TAC `v0:M` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:(G->num)->R` THEN
  REWRITE_TAC[IN_DIFF; cohcarrier_heckedata_mtheta; ring_kernel;
              IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "v0n" MP_TAC THEN REWRITE_TAC[] THEN
  ABBREV_TAC `a = poly_extend (r:R ring,r) I (c:G->R) p` THEN
  SUBGOAL_THEN `(a:R) IN ring_carrier r` (LABEL_TAC "ar") THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
  SUBGOAL_THEN `(rs:R->K) a = poly_extend (r,k) rs (th:G->K) p`
  (LABEL_TAC "rsa") THENL
   [EXPAND_TAC "a" THEN
    MP_TAC(ISPECL
     [`r:R ring`; `r:R ring`; `k:K ring`; `I:R->R`; `gens:G->bool`;
      `c:G->R`; `rs:R->K`; `p:(G->num)->R`]
     POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; SUBSET; FORALL_IN_IMAGE] THEN
    ANTS_TAC THENL [MLJP_USE "cR" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `gens:G->bool` THEN
    ASM_REWRITE_TAC[o_THM; I_THM] THEN CONJ_TAC THEN
    X_GEN_TAC `i:G` THEN DISCH_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[] THEN
      MLJP_USE "cR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MLJP_USE "lift" (MP_TAC o SPEC `i:G`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (a:R)` (LABEL_TAC "ua") THENL
   [MP_TAC(ISPECL [`r:R ring`; `k:K ring`; `rs:R->K`; `a:R`]
      RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MLJP_USE "kp" (MP_TAC o SPEC `p:(G->num)->R`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "kpp") THEN
  ABBREV_TAC
   `hba = RESTRICTION (group_carrier (W:M group)) ((so:R->M->M) a)` THEN
  ABBREV_TAC `hpp = (hp:((G->num)->R)->M->M) p` THEN
  SUBGOAL_THEN
   `(hba:M->M) IN ring_carrier tb /\ ring_unit tb hba /\
    (hpp:M->M) IN ring_carrier tb`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:R ring`; `tb:(M->M)ring`;
        `\a:R. RESTRICTION (group_carrier (W:M group)) ((so:R->M->M) a)`;
        `a:R`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`r:R ring`; `tb:(M->M)ring`;
        `\a:R. RESTRICTION (group_carrier (W:M group)) ((so:R->M->M) a)`;
        `a:R`] RING_UNIT_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`poly_ring (r:R ring) (gens:G->bool)`; `tb:(M->M)ring`;
        `hp:((G->num)->R)->M->M`; `p:(G->num)->R`]
       RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((hpp:M->M) IN (mm:(M->M)->bool))` (LABEL_TAC "hpn") THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`tb:(M->M)ring`; `mm:(M->M)->bool`; `hpp:M->M`;
                   `ring_sub tb (hpp:M->M) hba`] IN_RING_IDEAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`tb:(M->M)ring`; `hpp:M->M`; `hba:M->M`] sub_lemma) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    USE_THEN "mxm" (MP_TAC o MATCH_MP PROPER_IDEAL_SUBSET_NONUNITS o
      MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `hba:M->M`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MLJP_FWD_TAC "inv" (fun tm get pool ->
    mljp_cite I pool IHARA_EXISTS_MUL_MUL_EQ_OF_NOT_IN
     [`tb:(M->M)ring`; `ex:M->M`; `mm:(M->M)->bool`; `hpp:M->M`]) THEN
  MLJP_REMOVE "inv" (X_CHOOSE_THEN `t:M->M`
    (CONJUNCTS_THEN2 (LABEL_TAC "tc") (LABEL_TAC "tq"))) THEN
  SUBGOAL_THEN `ring_mul tb (t:M->M) hpp IN ring_carrier tb` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "mod" (fun th ->
    MP_TAC(SPECL [`ring_mul tb (t:M->M) hpp`; `ex:M->M`; `v0:M`]
            (MATCH_MP MODULE_MUL_SMUL th)) THEN
    MP_TAC(SPECL [`t:M->M`; `hpp:M->M`; `v0:M`]
            (MATCH_MP MODULE_MUL_SMUL th)) THEN
    MP_TAC(SPEC `t:M->M` (MATCH_MP MODULE_SMUL_ID th))) THEN
  ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two families of Hecke data on one module (the operators op i for i in     *)
(* gens1 and for i in gens2), each with an idempotent splitting of its       *)
(* operator algebra and a character of a corner ring that has the residues   *)
(* rs (c i) at the operators. If the operators of gens2 that are not in      *)
(* gens1 are topologically nilpotent, after subtraction of c i, on the       *)
(* corner of the first family, then that corner lies in the corner of the    *)
(* second: on it the operators of gens1 are so by the character (MLCR_       *)
(* SPLITTING_CHARACTER_NILPOTENT), and a class at which all operators of     *)
(* gens2 are so lies in the second corner (MLCRE_EIGENSPACE_IN_CORNER).      *)
(* ------------------------------------------------------------------------- *)

let MLJP_CORNER_SUBSET = prove
 (`!(r:R ring) mo (k:K ring) rs (W:M group) so (gens1:G->bool)
    (gens2:G->bool) (op:G->M->M) n1 es1 ms1 j1 pk1 n2 es2 ms2 j2 pk2
    (c:G->R) x0.
        local_ring r /\ noetherian_ring r /\ maximal_ideal r mo /\ field k /\
        ring_epimorphism (r,k) rs /\
        module r (W,so) /\ finitely_generated_module r (W,so) /\
        (!i. i IN gens1 ==> module_homomorphism r ((W,so),(W,so)) (op i)) /\
        (!i i' x. i IN gens1 /\ i' IN gens1 /\ x IN group_carrier W
                  ==> op i (op i' x) = op i' (op i x)) /\
        (!i. i IN gens2 ==> module_homomorphism r ((W,so),(W,so)) (op i)) /\
        (!i i' x. i IN gens2 /\ i' IN gens2 /\ x IN group_carrier W
                  ==> op i (op i' x) = op i' (op i x)) /\
        ihara_idempotent_splitting
          (cohcarrier_heckedata_op_subalgebra r (W,so) gens1 op) n1 es1 ms1 /\
        j1 < n1 /\
        ring_homomorphism
          (ihara_corner_ring
             (cohcarrier_heckedata_op_subalgebra r (W,so) gens1 op) (es1 j1),
           k) pk1 /\
        (!a. a IN ring_carrier r
             ==> pk1 (ring_mul
                       (cohcarrier_heckedata_op_subalgebra r (W,so) gens1 op)
                       (es1 j1) (RESTRICTION (group_carrier W) (so a))) =
                 rs a) /\
        (!i. i IN gens1
             ==> c i IN ring_carrier r /\
                 pk1 (ring_mul
                       (cohcarrier_heckedata_op_subalgebra r (W,so) gens1 op)
                       (es1 j1) (RESTRICTION (group_carrier W) (op i))) =
                 rs (c i)) /\
        ihara_idempotent_splitting
          (cohcarrier_heckedata_op_subalgebra r (W,so) gens2 op) n2 es2 ms2 /\
        j2 < n2 /\
        ring_homomorphism
          (ihara_corner_ring
             (cohcarrier_heckedata_op_subalgebra r (W,so) gens2 op) (es2 j2),
           k) pk2 /\
        (!a. a IN ring_carrier r
             ==> pk2 (ring_mul
                       (cohcarrier_heckedata_op_subalgebra r (W,so) gens2 op)
                       (es2 j2) (RESTRICTION (group_carrier W) (so a))) =
                 rs a) /\
        (!i. i IN gens2
             ==> c i IN ring_carrier r /\
                 pk2 (ring_mul
                       (cohcarrier_heckedata_op_subalgebra r (W,so) gens2 op)
                       (es2 j2) (RESTRICTION (group_carrier W) (op i))) =
                 rs (c i)) /\
        x0 IN ihara_corner_submodule (W,I) (es2 j2) /\ ~(x0 = group_id W) /\
        (!i x j. i IN gens2 /\ ~(i IN gens1) /\
                 x IN ihara_corner_submodule (W,I) (es1 j1)
                 ==> ?d. ITER d (\y. group_div W (op i y) (so (c i) y)) x IN
                         module_ideal_pow r (W,so) mo j)
        ==> ihara_corner_submodule (W,I) (es1 j1) SUBSET
            ihara_corner_submodule (W,I) (es2 j2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,c) -> MLJP_CLAUSE_TAC s c)
     (zip ["lo"; "nr"; "mx"; "fk"; "ep"; "mr"; "fg"; "oh1"; "oc1"; "oh2";
           "oc2"; "sp1"; "jn1"; "ph1"; "ps1"; "l1"; "sp2"; "jn2"; "ph2";
           "ps2"; "l2"; "x0c"; "x0n"; "nil"] (CONJUNCTS th))) THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:M` THEN DISCH_TAC THEN
  (* x lies in W: the idempotent maps W into W *)
  MLJP_FWD_TAC "f1" (fun tm get pool ->
    el 5 (CONJUNCTS (mljp_cite I pool COHCARRIER_HECKEDATA_OP_ALG_HOM_FACTS
     [`r:R ring`; `W:M group`; `so:R->M->M`; `gens1:G->bool`;
      `op:G->M->M`]))) THEN
  USE_THEN "sp1" (MP_TAC o SPEC `j1:num` o CONJUNCT1 o
    GEN_REWRITE_RULE I [ihara_idempotent_splitting]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:M) IN group_carrier W` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`cohcarrier_heckedata_op_subalgebra (r:R ring) (W:M group,so:R->M->M)
         (gens1:G->bool) op`;
      `W:M group`; `(es1:num->M->M) j1`; `(es1:num->M->M) j1`; `x:M`]
     MLRC_CORNER_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* every operator of gens2 is topologically nilpotent at x *)
  SUBGOAL_THEN
   `!i j. i IN gens2
          ==> ?d. ITER d (\y. group_div W ((op:G->M->M) i y)
                                ((so:R->M->M) ((c:G->R) i) y)) (x:M) IN
                  module_ideal_pow r (W,so) mo j`
  (MLJP_HIDE_TAC "nl2") THENL
   [MAP_EVERY X_GEN_TAC [`i:G`; `j:num`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(i:G) IN gens1` THENL
     [MLJP_USE "l1" (MP_TAC o SPEC `i:G`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`r:R ring`; `mo:R->bool`; `k:K ring`; `rs:R->K`; `W:M group`;
        `so:R->M->M`; `gens1:G->bool`; `op:G->M->M`; `n1:num`;
        `es1:num->M->M`; `ms1:num->(M->M)->bool`; `j1:num`;
        `pk1:(M->M)->K`; `i:G`; `(c:G->R) i`; `x:M`; `j:num`]
       MLCR_SPLITTING_CHARACTER_NILPOTENT) THEN
      ANTS_TAC THENL [MLJP_POOL_TAC; DISCH_THEN ACCEPT_TAC];
      MLJP_USE "nil" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `mo:R->bool`; `k:K ring`; `rs:R->K`; `W:M group`;
    `so:R->M->M`; `gens2:G->bool`; `op:G->M->M`; `n2:num`;
    `es2:num->M->M`; `ms2:num->(M->M)->bool`; `j2:num`; `pk2:(M->M)->K`;
    `c:G->R`; `x0:M`; `x:M`] MLCRE_EIGENSPACE_IN_CORNER) THEN
  ANTS_TAC THENL [MLJP_POOL_TAC; DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 2. The corner of one level at two sets of primes.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The statements, computed from the theorems they rest on: the data of the  *)
(* level N at the set sp are the hypotheses of ML_T1_HECKE_AT_Q (the frame   *)
(* of four clauses, the eighteen antecedents of the corner realization, its  *)
(* nineteen clauses) and clauses of the conclusion of ML_T1_RHO at k := qb,  *)
(* O := l, kf := k, rbar := r, lam := p (those with the numbers ridx, from   *)
(* 0: all eight in ML_T1_CORNER_SP; the first four in MLJP_CORNER_SP: rT is  *)
(* adic, reduces to r, has the traces T_q at the Frobenius elements outside  *)
(* sp and is unramified outside N p); then the eight clauses on the smaller  *)
(* set sm with the character thm.                                            *)
(* ------------------------------------------------------------------------- *)

let mljp_s_un = "(group_carrier(unit_group(integer_mod_ring N)))";;
let mljp_s_hm = "(cohcarrier_h1 N " ^ mljp_s_un ^ " (ring_module l))";;
let mljp_s_op = "(cohcarrier_op_family N " ^ mljp_s_un ^ " (ring_module l))";;
let mljp_s_th =
  "(hecke_local_algebra l (gamma0_hecke_algebra N sp) k pl theta)";;
let mljp_s_ht =
  "(hecke_local_structure l (gamma0_hecke_algebra N sp) k pl theta)";;
let mljp_s_pt =
  "(hecke_local_residue l (gamma0_hecke_algebra N sp) k pl theta)";;
let mljp_s_mp = "(cohcarrier_ml_at l N " ^ mljp_s_un ^ " sp k pl thetabar)";;
let mljp_s_mm = "(cohcarrier_ml_at l N " ^ mljp_s_un ^ " sm k pl thetabar)";;
let mljp_s_frm = "(cohcarrier_ml_at_frac l N sm k pl thetabar)";;
let mljp_s_so = "(\\c x. eT (" ^ mljp_s_ht ^ " c) x)";;
let mljp_s_a0 =
  "(\\c. SND " ^ mljp_s_mm ^ " (" ^ mljp_s_frm ^ " (poly_const l c)))";;
let mljp_s_cp = "(IMAGE (es i0) (group_carrier(FST " ^ mljp_s_hm ^ ")))";;
let mljp_s_mo = "(ring_kernel (l,k) pl)";;

let mljp_corner_sp_stm (ridx:int list) =
  let vsA,bA =
    strip_forall(inst [`:A`,`:Q`; `:L`,`:R`] (concl ML_T1_HECKE_AT_Q)) in
  let hA = conjuncts(lhand bA) in
  let va s = find (fun x -> fst(dest_var x) = s) vsA in
  let lv = mk_var("l",type_of(va "O")) in
  let sl a b = map (fun i -> vsubst [lv,va "O"] (el i hA)) (a--b) in
  let vsR,bR =
    strip_forall(inst [`:A`,`:Q`; `:L`,`:B`] (concl ML_T1_RHO)) in
  let vr s = find (fun x -> fst(dest_var x) = s) vsR in
  let rv = mk_var("r",type_of(vr "rbar")) in
  let rTr,cb = dest_exists(rand bR) in
  let rho =
    let all =
      map (vsubst [va "qb",vr "k"; lv,vr "O"; va "k",vr "kf"; rv,vr "rbar";
                   va "p",vr "lam"; va "rT",rTr]) (conjuncts cb) in
    if length all <> 8 then failwith "mljp_corner_sp_stm: ML_T1_RHO"
    else map (fun i -> el i all) ridx in
  let smv = `sm:num->bool` and thm = mk_var("thm",type_of(va "theta")) in
  let ctx0 = [lv; rv; smv; thm] @ filter (fun x -> not(x = va "O")) vsA in
  let mo = mljp_parse_ctx ctx0 ("FST " ^ mljp_s_mp) in
  let psi =
    let ty = hd(snd(dest_type(type_of mo))) in mk_var("psi",mk_fun_ty ty ty) in
  let tm = mljp_parse_ctx (psi::ctx0) in
  let smcl = map tm
   ["sm SUBSET sp";
    "!q. prime q /\\ q divides N ==> q IN sm";
    "p IN sm";
    "!q. q IN sp /\\ ~(q IN sm) ==> prime q /\\ ~(q = p)";
    "!i. i IN cohcarrier_gens N sm ==> thetabar i IN ring_carrier k";
    "ring_homomorphism (gamma0_hecke_algebra N sm,k) thm";
    "!l1. prime l1 /\\ ~(l1 IN sm) " ^
    "==> thm (heckerest N (hecke l1 2)) = thetabar (INL l1)";
    "!q v m f. q IN sp /\\ ~(q IN sm) /\\ " ^
    "valuation_lies_over qb (v,m) q /\\ " ^
    "is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f " ^
    "==> ring_matrix_trace k (r f) = thetabar (INL q)"] in
  let p2 = tm
   ("module_isomorphism l ((FST " ^ mljp_s_mm ^ "," ^ mljp_s_a0 ^ "),(FST " ^
    mljp_s_mp ^ "," ^ mljp_s_so ^ ")) psi")
  and p3 = tm
   ("!lp v m f x. prime lp /\\ ~(lp IN sp) /\\ " ^
    "valuation_lies_over qb (v,m) lp /\\ " ^
    "is_frobenius_at (subfield_generated qb {},qb) I (v,m) lp f /\\ " ^
    "x IN group_carrier (FST " ^ mljp_s_mm ^ ") " ^
    "==> eT (ring_matrix_trace " ^ mljp_s_th ^ " (rT f)) (psi x) = " ^
    "psi (SND " ^ mljp_s_mm ^ " (" ^ mljp_s_frm ^
    " (poly_var l (INL lp))) x)") in
  let vs =
    [va "qb"; va "k"; rv; va "p"; lv] @
    map va ["pl"; "N"; "sp"; "theta"; "thetabar"; "l0"; "eT"; "bT"; "n";
            "es"; "ms"; "i0"; "pik"; "e"; "rT"] @ [smv; thm] in
  list_mk_forall(vs,mk_imp(
    list_mk_conj(sl 0 3 @ sl 4 20 @ sl 25 43 @ rho @ smcl),
    mk_exists(psi,mk_conj(p2,p3))));;

let mljp_corner_sp_gen_tm = mljp_corner_sp_stm (0--3);;

let mljp_s_tb (s:string) =
  "(cohcarrier_heckedata_op_subalgebra l " ^ mljp_s_hm ^
  " (cohcarrier_gens N " ^ s ^ ") " ^ mljp_s_op ^ ")";;
(* "op t - c t is topologically nilpotent at x" (the index j is free) *)
let mljp_s_nil (t:string) (x:string) =
  "?d. ITER d (\\y. group_div (FST " ^ mljp_s_hm ^ ") (" ^ mljp_s_op ^ " " ^
  t ^ " y) (SND " ^ mljp_s_hm ^ " (c " ^ t ^ ") y)) " ^ x ^
  " IN module_ideal_pow l " ^ mljp_s_hm ^ " " ^ mljp_s_mo ^ " j";;
(* the arguments of the lemmas on the corner of a splitting of H^1 *)
let mljp_iso_args (sp:string) (rest:string list) =
  ["l"; "N"; mljp_s_un; sp; "FST(ring_module l)"; "SND(ring_module l)"] @
  rest;;

(* ------------------------------------------------------------------------- *)
(* MLJP_CORNER_SP: the theorem with the four clauses of the representation   *)
(* that the proof uses. The hypotheses are labelled: h0-h3 the frame, h5-h21 *)
(* the seventeen antecedents of the corner realization at sp, h22-h40 its    *)
(* clauses, h41-h44 the representation, h49-h56 the clauses on sm.           *)
(* ------------------------------------------------------------------------- *)

let MLJP_CORNER_SP = prove
 (mljp_corner_sp_gen_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,c) -> MLJP_CLAUSE_TAC ("h" ^ string_of_int i) c)
     (zip ((0--3) @ (5--44) @ (49--56)) (CONJUNCTS th))) THEN
  (* the coefficient ring *)
  MLJP_FWD_TAC "fk" (fun tm get pool ->
    MATCH_MP RESIDUE_MAP_FIELD (get "h9")) THEN
  MLJP_FWD_TAC "rf" (fun tm get pool ->
    mljp_cite I pool MLCRE_RING_FACTS (map tm ["l"; "k"; "pl"])) THEN
  MLJP_SPLIT_TAC "rf"
   ["lol",0,false; "nol",1,false; "epl",3,false; "hpl",4,false;
    "mxl",5,false] THEN
  (* the Hecke data of the two sets, H^1 finitely generated *)
  MLJP_FWD_TAC "sub" (fun tm get pool ->
    ISPEC (tm "unit_group(integer_mod_ring N)") CARRIER_SUBGROUP_OF) THEN
  MLJP_FWD_TAC "mrl" (fun tm get pool ->
    ISPEC (tm "l") MODULE_RING_MODULE) THEN
  MLJP_FWD_TAC "hdp" (fun tm get pool ->
    mljp_cite (REWRITE_RULE[PAIR]) pool MLT1_HECKEDATA
      (map tm ["N"; "sp"; "l"])) THEN
  MLJP_SPLIT_TAC "hdp" ["mh",0,false; "ohp",1,true; "ocp",2,true] THEN
  MLJP_FWD_TAC "hdm" (fun tm get pool ->
    mljp_cite (REWRITE_RULE[PAIR]) pool MLT1_HECKEDATA
      (map tm ["N"; "sm"; "l"])) THEN
  MLJP_SPLIT_TAC "hdm" ["ohm",1,true; "ocm",2,true] THEN
  MLJP_FWD_TAC "fgh" (fun tm get pool ->
    CONJUNCT1 (mljp_cite I pool MLT1_H1_BASIS
      (map tm ["N"; "l"; "k"; "pl"]))) THEN
  (* the local Hecke algebra at sp: local, finite over l *)
  MLJP_FWD_TAC "rg" (fun tm get pool ->
    mljp_cite I pool ML_T1_RING
      (map tm ["N"; "sp"; "l"; "k"; "pl"; "theta"; "thetabar"; "l0"])) THEN
  MLJP_SPLIT_TAC "rg"
   ["rmT",0,false; "hTh",1,false; "pTh",2,true; "bas",5,true;
    "pjh",6,false; "mon",8,false] THEN
  MLJP_USE "rmT" (fun th ->
    LABEL_TAC "loT" (MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING th) THEN
    LABEL_TAC "mxT" (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th) THEN
    LABEL_TAC "pTr" (CONJUNCT1(REWRITE_RULE[ring_epimorphism]
      (CONJUNCT1(REWRITE_RULE[residue_map] th))))) THEN
  MLJP_CTX_TAC ["finite_algebra (l," ^ mljp_s_th ^ ") " ^ mljp_s_ht]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "faT")) THENL
   [REWRITE_TAC[finite_algebra; algebra_module] THEN CONJ_TAC THENL
     [USE_THEN "hTh" ACCEPT_TAC;
      MLJP_USE "bas" MP_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MATCH_ACCEPT_TAC MODULE_BASIS_IMP_FINITELY_GENERATED];
    ALL_TAC] THEN
  MLJP_FWD_TAC "mMo" (fun tm get pool ->
    mljp_cite I pool MLJP_MODULE_RESTRICT_SCALARS
      (map tm ["l"; mljp_s_th; mljp_s_ht; "FST " ^ mljp_s_mp; "eT"])) THEN
  (* the isomorphism e elementwise; a nonzero class x0 of the corner at sp *)
  MLJP_FWD_TAC "ef" (fun tm get pool ->
    mljp_cite (REWRITE_RULE[PAIR]) pool MLCRE_CORNER_ISO_FACTS
      (map tm (mljp_iso_args "sp"
         ["n"; "es"; "ms"; "i0"; "FST " ^ mljp_s_mp; mljp_s_so; "e"]))) THEN
  MLJP_SPLIT_TAC "ef" ["eV",1,true; "eS",2,true] THEN
  MLJP_FWD_TAC "x0e" (fun tm get pool ->
    mljp_cite (REWRITE_RULE[PAIR]) pool MLCR_CORNER_NONZERO
      (map tm (mljp_iso_args "sp"
         ["n"; "es"; "ms"; "i0"; "FST " ^ mljp_s_mp; mljp_s_so; "e"]))) THEN
  MLJP_REMOVE "x0e" (X_CHOOSE_THEN `x0:int^2^2->L`
    (CONJUNCTS_THEN2 (LABEL_TAC "x0c") (LABEL_TAC "x0n"))) THEN
  MLJP_USE "h32" (fun th ->
    MLJP_HIDE_TAC "eI" (last(CONJUNCTS(REWRITE_RULE
      [module_isomorphism; GROUP_ISOMORPHISM] th)))) THEN
  MLJP_CTX_TAC
   ["module_homomorphism l ((FST " ^ mljp_s_mp ^ "," ^ mljp_s_so ^ ")," ^
    mljp_s_hm ^ ") e"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "ehm")) THENL
   [USE_THEN "h32" (MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM)
    THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND;
                GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* lifts c of the residues at the generators of sm; the two sets *)
  MLJP_CTX_TAC
   ["?c:num+int->L. !t. t IN cohcarrier_gens N sm " ^
    "==> c t IN ring_carrier l /\\ pl (c t) = thetabar t"]
   (fun tms -> SUBGOAL_THEN (hd tms)
      (X_CHOOSE_THEN `c:num+int->L` (MLJP_HIDE_TAC "lf"))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
    MLJP_USE "h53" (MP_TAC o SPEC `t:num+int`) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "epl" (MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_epimorphism]) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MLJP_CTX_TAC
   ["!t. t IN cohcarrier_gens N sp ==> t IN cohcarrier_gens N sm";
    "!t. t IN cohcarrier_gens N sm ==> t IN cohcarrier_gens N sp \\/ " ^
    "?q. t = INL q /\\ q IN sp /\\ ~(q IN sm)"]
   (fun tms -> SUBGOAL_THEN (list_mk_conj tms)
      (CONJUNCTS_THEN2 (MLJP_HIDE_TAC "gpm") (MLJP_HIDE_TAC "gms"))) THENL
   [USE_THEN "h49" MP_TAC THEN
    REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* (1) at a prime q of sp outside sm the operator T_q - c is topologically *)
  (* nilpotent on the corner at sp                                           *)
  MLJP_CTX_TAC
   ["!q x j. q IN sp /\\ ~(q IN sm) /\\ x IN " ^ mljp_s_cp ^ " ==> " ^
    mljp_s_nil "(INL q)" "x"]
   (fun tms -> SUBGOAL_THEN (hd tms) (MLJP_HIDE_TAC "nq")) THENL
   [MAP_EVERY MLJP_X_GEN_TAC ["q"; "x"; "j"] THEN STRIP_TAC THEN
    MLJP_USE "h52" (MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(q divides N)` ASSUME_TAC THENL
     [DISCH_TAC THEN MLJP_USE "h50" (MP_TAC o SPEC `q:num`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MLJP_USE "h44" (MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "unq") THEN
    (* the element tq of the local Hecke algebra *)
    MLJP_FWD_TAC "aq" (fun tm get pool ->
      let i = ISPECL (map tm
        ["qb"; "N"; "sp"; "l"; "k"; "pl"; "theta"; "thetabar"; "l0"; "p";
         "q:num"; "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e"; "rT"])
        ML_T1_HECKE_AT_Q in
      MP i (mljp_conj_of pool (lhand(concl i)))) THEN
    MLJP_REMOVE "aq" (MLJP_X_CHOOSE_THEN "tq" (fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "tqc" (el 0 cs) THEN MLJP_HIDE_TAC "tqa" (el 1 cs) THEN
      MLJP_HIDE_TAC "tqt" (el 2 cs))) THEN
    (* its residue is thetabar (INL q): a Frobenius element at q *)
    MLJP_FWD_TAC "fr" (fun tm get pool ->
      mljp_cite I pool QBAR_SETTING_FROBENIUS_AT_PRIME_EXISTS
        (map tm ["qb"; "q:num"])) THEN
    MLJP_REMOVE "fr" (MLJP_X_CHOOSE_THEN "v" (MLJP_X_CHOOSE_THEN "m"
      (MLJP_X_CHOOSE_THEN "f" (CONJUNCTS_THEN2 (LABEL_TAC "lo")
        (LABEL_TAC "fb"))))) THEN
    MLJP_FWD_TAC "ptq" (fun tm get pool ->
      let f = tm "f:A->A" in
      let gf = MATCH_MP MLRF_FROBENIUS_IN_GALOIS_GROUP (get "fb") in
      let rf = MP (SPEC f (get "h42")) gf in
      let t1 = SPECL (map tm ["q:num"; "v:A->bool"; "m:A->bool"; "f:A->A"])
                     (get "h56") in
      let tr = MP t1 (mljp_conj_of pool (lhand(concl t1))) in
      let t2 = SPECL (map tm ["v:A->bool"; "m:A->bool"; "f:A->A"])
                     (get "tqt") in
      let tq = MP t2 (mljp_conj_of pool (lhand(concl t2))) in
      let gl = CONJUNCT1(REWRITE_RULE
        [group_homomorphism; SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
         IN_ELIM_THM]
        (CONJUNCT1(REWRITE_RULE[galois_rep_adic] (get "h41")))) in
      let rm = CONJUNCT1(MP (SPEC f gl) gf) in
      let mp = MATCH_MP RING_MATRIX_TRACE_MAP (CONJ (get "pTr") rm) in
      (* pT tq = pT (trace (rT f)) = trace (map pT (rT f)) = trace (r f) *)
      TRANS (TRANS (TRANS (AP_TERM (tm mljp_s_pt) (SYM tq)) (SYM mp))
                   (AP_TERM (rator(lhand(concl tr))) rf)) tr) THEN
    (* tq - c is in the maximal ideal, c = c (INL q) *)
    MLJP_CTX_TAC ["INL q IN cohcarrier_gens N sm"]
     (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "gq")) THENL
     [REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN DISJ1_TAC THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MLJP_FWD_TAC "cq" (fun tm get pool ->
      MP (SPEC (tm "INL q:num+int") (get "lf")) (get "gq")) THEN
    MLJP_REMOVE "cq" (CONJUNCTS_THEN2 (LABEL_TAC "cqc") (LABEL_TAC "cqp"))
    THEN
    MLJP_FWD_TAC "ker" (fun tm get pool ->
      let cq = get "cqc" and pc = get "cqp" in
      let hc = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                 (CONJ (get "hTh") cq) in
      let sb = MATCH_MP RING_SUB (CONJ (get "tqc") hc) in
      let e1 = MP (SPECL [tm "tq"; rand(rator(concl hc))]
                    (MATCH_MP RING_HOMOMORPHISM_SUB (get "pTr")))
                  (CONJ (get "tqc") hc) in
      let e2 = MP (SPEC (tm "c (INL q:num+int)") (get "pTh")) cq in
      (* pT tq = thetabar (INL q) = pl c = pT (hT c) *)
      let e3 = TRANS (get "ptq") (TRANS (SYM pc) (SYM e2)) in
      let tk = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                 (CONJ (get "pTr") hc) in
      let e4 = SUBS [e3] e1 in
      let e5 = TRANS e4 (MATCH_MP RING_SUB_REFL tk) in
      let gt = tm ("ring_sub " ^ mljp_s_th ^ " tq (" ^ mljp_s_ht ^
                   " (c (INL q:num+int))) IN ring_kernel (" ^ mljp_s_th ^
                   ",k) " ^ mljp_s_pt) in
      EQ_MP (SYM (REWRITE_CONV[ring_kernel; IN_ELIM_THM] gt))
            (CONJ sb e5)) THEN
    (* nilpotence on the module, carried to the corner by e *)
    MLJP_FWD_TAC "nil" (fun tm get pool ->
      mljp_cite I pool MLJP_LOCAL_ALGEBRA_NILPOTENT
        (map tm
          ["l"; mljp_s_mo; mljp_s_th; mljp_s_ht;
           "ring_kernel (" ^ mljp_s_th ^ ",k) " ^ mljp_s_pt;
           "FST " ^ mljp_s_mp; "eT"; mljp_s_so; mljp_s_hm; "e";
           "cohcarrier_hecke_t N " ^ mljp_s_un ^ " q (ring_module l)";
           "tq"; "c (INL q:num+int)"])) THEN
    MLJP_USE "eS" (MP_TAC o SPEC `x:int^2^2->L`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MLJP_X_CHOOSE_THEN "z"
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    MLJP_USE "nil" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the operators of the generators at sp on the corner at sp *)
  MLJP_CTX_TAC
   ["!t x j. t IN cohcarrier_gens N sp /\\ x IN " ^ mljp_s_cp ^ " ==> " ^
    mljp_s_nil "t" "x"]
   (fun tms -> SUBGOAL_THEN (hd tms) (MLJP_HIDE_TAC "np")) THENL
   [MAP_EVERY MLJP_X_GEN_TAC ["t"; "x"; "j"] THEN STRIP_TAC THEN
    MLJP_FWD_TAC "r" (fun tm get pool ->
      let t = tm "t:num+int" in
      let tp = mljp_conj_of pool (tm "(t:num+int) IN cohcarrier_gens N sp") in
      let lf = MP (SPEC t (get "lf")) (MP (SPEC t (get "gpm")) tp) in
      let pk = TRANS (MP (SPEC t (get "h30")) tp) (SYM (CONJUNCT2 lf)) in
      mljp_cite (REWRITE_RULE[PAIR; ihara_corner_submodule; I_THM])
        (CONJUNCT1 lf :: pk :: pool) MLCR_SPLITTING_CHARACTER_NILPOTENT
        (map tm
          ["l"; mljp_s_mo; "k"; "pl"; "FST " ^ mljp_s_hm; "SND " ^ mljp_s_hm;
           "cohcarrier_gens N sp"; mljp_s_op; "n"; "es"; "ms"; "i0"; "pik";
           "t:num+int"; "(c:num+int->L) t"; "x:int^2^2->L"; "j:num"])) THEN
    MLJP_USE "r" ACCEPT_TAC;
    ALL_TAC] THEN
  (* (2) all operators of the generators at sm at the class x0: the level  *)
  (* is modular at sm                                                        *)
  MLJP_CTX_TAC
   ["!t j. t IN cohcarrier_gens N sm ==> " ^ mljp_s_nil "t" "x0"]
   (fun tms -> SUBGOAL_THEN (hd tms) (MLJP_HIDE_TAC "nm0")) THENL
   [MAP_EVERY MLJP_X_GEN_TAC ["t"; "j"] THEN DISCH_TAC THEN
    MLJP_USE "gms" (fun th -> FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP th))
    THENL
     [MLJP_USE "np" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(X_CHOOSE_THEN `q:num`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
      MLJP_USE "nq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MLJP_FWD_TAC "x0v" (fun tm get pool ->
    let th1 = MP (SPEC (tm "x0:int^2^2->L") (get "eS")) (get "x0c") in
    let z,bz = dest_exists(concl th1) in
    let th2 = ASSUME bz in
    let th3 = MP (SPEC z (get "eV")) (CONJUNCT1 th2) in
    CHOOSE (z,th1) (SUBS [CONJUNCT2 th2] th3)) THEN
  MLJP_CTX_TAC ["ia_modular_level l N sm k pl thetabar"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "iamm")) THENL
   [REWRITE_TAC[ia_modular_level; cohcarrier_ml_at; PAIR] THEN
    MLJP_FWD_TAC "r" (fun tm get pool ->
      mljp_cite (REWRITE_RULE[PAIR]) pool MLJP_HECKEDATA_ML_NONTRIVIAL
        (map tm
          ["l"; "k"; "pl"; "FST " ^ mljp_s_hm; "SND " ^ mljp_s_hm;
           "cohcarrier_gens N sm"; mljp_s_op; "thetabar"; "c:num+int->L";
           "x0:int^2^2->L"])) THEN
    MLJP_USE "r" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the corner realization at sm *)
  MLJP_CTX_TAC ["~(l0 IN sm)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "l0m")) THENL
   [DISCH_TAC THEN
    USE_THEN "h49" (MP_TAC o SPEC `l0:num` o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MLJP_FWD_TAC "cm" (fun tm get pool ->
    mljp_cite I pool ML_T1_CORNER
      (map tm ["N"; "sm"; "l"; "k"; "pl"; "thm"; "thetabar"; "l0"; "p"]))
  THEN
  MLJP_REMOVE "cm" (MLJP_X_CHOOSE_THEN "eT0" (MLJP_X_CHOOSE_THEN "bT0"
   (MLJP_X_CHOOSE_THEN "n0" (MLJP_X_CHOOSE_THEN "es0"
    (MLJP_X_CHOOSE_THEN "ms0" (MLJP_X_CHOOSE_THEN "j0"
     (MLJP_X_CHOOSE_THEN "pik0" (MLJP_X_CHOOSE_THEN "e0" (fun th ->
        MAP_EVERY (fun (i,c) -> MLJP_CLAUSE_TAC ("k" ^ string_of_int i) c)
         (zip (0--18) (CONJUNCTS th))))))))))) THEN
  MLJP_FWD_TAC "rgm" (fun tm get pool ->
    el 6 (CONJUNCTS (mljp_cite I pool ML_T1_RING
      (map tm ["N"; "sm"; "l"; "k"; "pl"; "thm"; "thetabar"; "l0"])))) THEN
  MLJP_FWD_TAC "y0e" (fun tm get pool ->
    mljp_cite (REWRITE_RULE[PAIR])
      (REWRITE_RULE[ia_modular_level] (get "iamm") :: pool)
      MLCR_CORNER_NONZERO
      (map tm (mljp_iso_args "sm"
         ["n0"; "es0"; "ms0"; "j0"; "FST " ^ mljp_s_mm;
          "(\\c x. eT0 (hecke_local_structure l " ^
          "(gamma0_hecke_algebra N sm) k pl thm c) x)"; "e0"]))) THEN
  MLJP_REMOVE "y0e" (X_CHOOSE_THEN `y0:int^2^2->L`
    (CONJUNCTS_THEN2 (LABEL_TAC "y0c") (LABEL_TAC "y0n"))) THEN
  (* the characters of the two corner rings at the lifts c *)
  MLJP_CTX_TAC
   ["!t. t IN cohcarrier_gens N sp ==> c t IN ring_carrier l /\\ " ^
    "pik (ring_mul " ^ mljp_s_tb "sp" ^ " (es i0) (RESTRICTION " ^
    "(group_carrier (FST " ^ mljp_s_hm ^ ")) (" ^ mljp_s_op ^
    " t))) = pl (c t)";
    "!t. t IN cohcarrier_gens N sm ==> c t IN ring_carrier l /\\ " ^
    "pik0 (ring_mul " ^ mljp_s_tb "sm" ^ " (es0 j0) (RESTRICTION " ^
    "(group_carrier (FST " ^ mljp_s_hm ^ ")) (" ^ mljp_s_op ^
    " t))) = pl (c t)"]
   (fun tms -> SUBGOAL_THEN (list_mk_conj tms)
      (CONJUNCTS_THEN2 (MLJP_HIDE_TAC "lp") (MLJP_HIDE_TAC "lm"))) THENL
   [CONJ_TAC THEN MLJP_X_GEN_TAC "t" THEN DISCH_TAC THENL
     [MLJP_FWD_TAC "r" (fun tm get pool ->
        let t = tm "t:num+int" in
        let tp = mljp_conj_of pool
                   (tm "(t:num+int) IN cohcarrier_gens N sp") in
        let lf = MP (SPEC t (get "lf")) (MP (SPEC t (get "gpm")) tp) in
        CONJ (CONJUNCT1 lf)
             (TRANS (MP (SPEC t (get "h30")) tp) (SYM (CONJUNCT2 lf))));
      MLJP_FWD_TAC "r" (fun tm get pool ->
        let t = tm "t:num+int" in
        let tp = mljp_conj_of pool
                   (tm "(t:num+int) IN cohcarrier_gens N sm") in
        let lf = MP (SPEC t (get "lf")) tp in
        CONJ (CONJUNCT1 lf)
             (TRANS (MP (SPEC t (get "k8")) tp) (SYM (CONJUNCT2 lf))))] THEN
    USE_THEN "r" ACCEPT_TAC;
    ALL_TAC] THEN
  (* (3) the two corners are equal *)
  MLJP_CTX_TAC
   ["!t x j. t IN cohcarrier_gens N sm /\\ ~(t IN cohcarrier_gens N sp) " ^
    "/\\ x IN " ^ mljp_s_cp ^ " ==> " ^ mljp_s_nil "t" "x";
    "!t x j. t IN cohcarrier_gens N sp /\\ ~(t IN cohcarrier_gens N sm) " ^
    "/\\ x IN (IMAGE (es0 j0) (group_carrier(FST " ^ mljp_s_hm ^ "))) ==> " ^
    mljp_s_nil "t" "x"]
   (fun tms -> SUBGOAL_THEN (list_mk_conj tms)
      (CONJUNCTS_THEN2 (MLJP_HIDE_TAC "nx") (MLJP_HIDE_TAC "nv"))) THENL
   [CONJ_TAC THEN MAP_EVERY MLJP_X_GEN_TAC ["t"; "x"; "j"] THEN
    STRIP_TAC THENL
     [MLJP_USE "gms" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
      MLJP_USE "nq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MLJP_USE "gpm" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MLJP_FWD_TAC "s1" (fun tm get pool ->
    mljp_cite (REWRITE_RULE[PAIR; ihara_corner_submodule; I_THM]) pool
      MLJP_CORNER_SUBSET
      (map tm
        ["l"; mljp_s_mo; "k"; "pl"; "FST " ^ mljp_s_hm; "SND " ^ mljp_s_hm;
         "cohcarrier_gens N sp"; "cohcarrier_gens N sm"; mljp_s_op;
         "n"; "es"; "ms"; "i0"; "pik"; "n0"; "es0"; "ms0"; "j0"; "pik0";
         "c:num+int->L"; "y0:int^2^2->L"])) THEN
  MLJP_FWD_TAC "s2" (fun tm get pool ->
    mljp_cite (REWRITE_RULE[PAIR; ihara_corner_submodule; I_THM]) pool
      MLJP_CORNER_SUBSET
      (map tm
        ["l"; mljp_s_mo; "k"; "pl"; "FST " ^ mljp_s_hm; "SND " ^ mljp_s_hm;
         "cohcarrier_gens N sm"; "cohcarrier_gens N sp"; mljp_s_op;
         "n0"; "es0"; "ms0"; "j0"; "pik0"; "n"; "es"; "ms"; "i0"; "pik";
         "c:num+int->L"; "x0:int^2^2->L"])) THEN
  MLJP_FWD_TAC "ceq" (fun tm get pool ->
    MATCH_MP SUBSET_ANTISYM (CONJ (get "s2") (get "s1"))) THEN
  (* (4) the two isomorphisms onto the one corner *)
  MLJP_FWD_TAC "ie0" (fun tm get pool ->
    mljp_cite (REWRITE_RULE[])
      (PURE_REWRITE_RULE[get "ceq"] (get "k10") :: pool)
      MLJP_MODULE_ISOMORPHISM_ACTION_EQ
      (map tm
        ["l"; "FST " ^ mljp_s_mm;
         "(\\c x. eT0 (hecke_local_structure l " ^
         "(gamma0_hecke_algebra N sm) k pl thm c) x)"; mljp_s_a0;
         "(subgroup_generated (FST " ^ mljp_s_hm ^ ") " ^ mljp_s_cp ^
         ",SND " ^ mljp_s_hm ^ ")"; "e0"])) THEN
  MLJP_FWD_TAC "mMm" (fun tm get pool ->
    CONJUNCT1 (mljp_cite I pool MLT1_MO_BASIS
      (map tm ["N"; "sm"; "l"; "k"; "pl"; "thetabar"]))) THEN
  MLJP_FWD_TAC "px" (fun tm get pool ->
    mljp_cite (REWRITE_RULE[FST]) pool MLJP_ISOMORPHISM_COMMON_TARGET
      (map tm
        ["l"; "(FST " ^ mljp_s_mm ^ "," ^ mljp_s_a0 ^ ")";
         "(FST " ^ mljp_s_mp ^ "," ^ mljp_s_so ^ ")";
         "(subgroup_generated (FST " ^ mljp_s_hm ^ ") " ^ mljp_s_cp ^
         ",SND " ^ mljp_s_hm ^ ")"; "e0"; "e"])) THEN
  MLJP_REMOVE "px" (MLJP_X_CHOOSE_THEN "psi"
    (CONJUNCTS_THEN2 (LABEL_TAC "p2") (MLJP_HIDE_TAC "pe"))) THEN
  MLJP_CTX_TAC ["psi"] (fun tms -> EXISTS_TAC (hd tms)) THEN
  CONJ_TAC THENL [USE_THEN "p2" ACCEPT_TAC; ALL_TAC] THEN
  (* (P3): both isomorphisms carry the variable of T_lp to the operator *)
  MAP_EVERY MLJP_X_GEN_TAC ["lp"; "v"; "m"; "f"; "x"] THEN STRIP_TAC THEN
  MLJP_FWD_TAC "tr" (fun tm get pool ->
    let i = SPECL (map tm ["lp:num"; "v:A->bool"; "m:A->bool"; "f:A->A"])
                  (get "h43") in
    let th1 = CONJUNCT1 (MP i (mljp_conj_of pool (lhand(concl i)))) in
    let th2 = MP (SPECL (map tm ["N"; "sp"; "lp:num"]) MLT1_TTL)
                 (mljp_conj_of pool (tm "prime lp /\\ ~(lp IN sp)")) in
    TRANS th1 (AP_TERM (rator(rand(concl th1))) th2)) THEN
  USE_THEN "tr" SUBST1_TAC THEN
  SUBGOAL_THEN `~(lp IN (sm:num->bool)) /\ ~(lp divides N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [USE_THEN "h49" (MP_TAC o SPEC `lp:num` o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      MLJP_USE "h6" (MP_TAC o SPEC `lp:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MLJP_CTX_TAC ["INL lp IN cohcarrier_gens N sm"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "glp")) THENL
   [REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN DISJ1_TAC THEN
    EXISTS_TAC `lp:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* z = T_lp x lies in the module at sm *)
  MLJP_FWD_TAC "zc" (fun tm get pool ->
    let lp = tm "lp:num" in
    let tl = MP (SPECL [tm "N"; tm "sm"; lp] MLT1_TTL)
                (mljp_conj_of pool (tm "prime lp /\\ ~(lp IN sm)")) in
    let tc = MP (SPECL [tm "N"; tm "sm"; lp] MLT1_TTL_CARRIER)
                (get "h50") in
    let pin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                (CONJ (get "rgm") (SUBS [tl] tc)) in
    let xm = mljp_conj_of pool
               (tm ("x IN group_carrier (FST " ^ mljp_s_mm ^ ")")) in
    let m1 = MP (SPECL [rand(rator(concl pin)); tm "x"]
                   (MATCH_MP MODULE_SMUL (get "k0"))) (CONJ pin xm) in
    let k3i = SPECL [lp; tm "x"] (get "k3") in
    SUBS [MP k3i (mljp_conj_of pool (lhand(concl k3i)))] m1) THEN
  MLJP_FWD_TAC "fin" (fun tm get pool ->
    let lp = tm "lp:num" and x = tm "x" in
    let xm = mljp_conj_of pool
               (tm ("x IN group_carrier (FST " ^ mljp_s_mm ^ ")")) in
    let pe = get "pe" in
    (* psi x and psi z, z = T_lp x *)
    let px = MP (SPEC x pe) xm in
    let zc = get "zc" in
    let z = rand(rator(concl zc)) in
    let pz = MP (SPEC z pe) zc in
    (* the element T_lp of the local Hecke algebra at sp acts on psi x *)
    let tl = MP (SPECL [tm "N"; tm "sp"; lp] MLT1_TTL)
                (mljp_conj_of pool (tm "prime lp /\\ ~(lp IN sp)")) in
    let tc = MP (SPECL [tm "N"; tm "sp"; lp] MLT1_TTL_CARRIER)
                (get "h6") in
    let pin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                (CONJ (get "pjh") (SUBS [tl] tc)) in
    let a = rand(rator(concl pin)) in
    let y = rand(rator(concl(CONJUNCT1 px))) in
    let m1 = MP (SPECL [a; y] (MATCH_MP MODULE_SMUL (get "h22")))
                (CONJ pin (CONJUNCT1 px)) in
    (* e (eT T_lp (psi x)) = T_lp (e (psi x)) = T_lp (e0 x) *)
    let h34 = SPECL [lp; y] (get "h34") in
    let q1 = MP h34 (mljp_conj_of (CONJUNCT1 px :: pool) (lhand(concl h34)))
    in
    let q1' = SUBS [CONJUNCT2 px] q1 in
    (* e (psi z) = e0 z = T_lp (e0 x) *)
    let k11 = SPECL [tm "INL lp:num+int"; x] (get "k11") in
    let q2 = MP k11 (CONJ (get "glp") xm) in
    let q2' = PURE_REWRITE_RULE[COHCARRIER_OP_FAMILY] q2 in
    let eq = TRANS q1' (SYM (TRANS (CONJUNCT2 pz) q2')) in
    (* e is injective *)
    MP (SPECL [rand(rator(concl m1)); rand(rator(concl(CONJUNCT1 pz)))]
              (get "eI"))
       (CONJ m1 (CONJ (CONJUNCT1 pz) eq))) THEN
  USE_THEN "fin" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cornersp_saved_interface;;
type_invention_error := ml_aut_cornersp_saved_tie;;
