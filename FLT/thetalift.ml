(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the theta    *)
(* lift on the pairs and on GL2 of the adeles, from the theta kernel         *)
(* datum of FLT/thetadatum.ml.                                               *)
(*                                                                           *)
(* Setting and notation as in thetadatum.ml: k inside m number fields on one *)
(* type, m of degree 2 over k, k without real embedding, chi a Hecke         *)
(* character of m of finite order, s the conjugation of m over k, mu a Haar  *)
(* measure of the ideles of m and d a fundamental domain of the principal    *)
(* ideles, (S,act,ev,eps,v0,N,s0) a theta kernel datum. A = adele_ring k,    *)
(* A_m = adele_ring m, G = GL2(A), Nm = idelic_norm (k,m) I, j = adele_      *)
(* transport (k,m) I, R(A) = theta_pairs (k,m), R(k) = theta_rational_pairs  *)
(* (k,m), H1 = the ideles of m of norm 1 over k, dg(t) = [t 0; 0 1], sc(z) = *)
(* [z 0; 0 z], FP v = theta_lift_pairs (k,m) chi s mu d (act,ev) v on R(A),  *)
(* FX = theta_lift ... v0 on G, FF = theta_level_lift ... v0 R on G, CE =    *)
(* theta_central_character (k,m) chi eps.                                    *)
(*                                                                           *)
(* The sixteen statements:                                                   *)
(*                                                                           *)
(* THETA_LIFT_PAIRS_CLASS_FUNCTION                                           *)
(*     For v in S and (g,h) in R(A), u |-> chi(h u) * theta_sum m (ev (act   *)
(*     (g,h u) v)) is a theta_class_function: continuous on H1 and invariant *)
(*     under the elements of m of norm 1.                                    *)
(* THETA_LIFT_PAIRS_RATIONAL, _NORM_ONE, _MUL, _CENTRAL (c1 to c4)           *)
(*     FP v (r p) = FP v p for r in R(k); FP v (g,h u) = FP v (g,h) for u in *)
(*     H1; FP v (p (g',h')) = sqrt |h'| * chi h' * FP (act (g',h') v) p;     *)
(*     FP v (sc z g,j z h) = CE z * FP v (g,h).                              *)
(* THETA_LIFT_PAIRS_LINEAR                                                   *)
(*     A finite linear relation between the functions ev (act p (w i)) that  *)
(*     holds for all pairs p holds for the FP (w i).                         *)
(* THETA_LIFT_EQ_PAIRS                                                       *)
(*     FX g = FP v0 (dg(a)^-1 g,h) for every a in k^x and idele h of m with  *)
(*     det g = a * Nm h (the choice in theta_lift does not matter).          *)
(* THETA_LIFT_LEFT_INVARIANT, THETA_LIFT_CENTRAL (d1, d2)                    *)
(*     FX (c g) = FX g for c in GL2(k); FX (sc z g) = CE z * FX g.           *)
(* THETA_LIFT_CONTINUOUS                                                     *)
(*     FX is continuous on G.                                                *)
(* THETA_LIFT_LEVEL_NORM_INVARIANT                                           *)
(*     FX (g kappa) = FX g for kappa in the level group adelic_level_one k N *)
(*     INTER finite_adelic_gl_subgroup k whose determinant is the norm of a  *)
(*     unit idele of m with infinite part 1.                                 *)
(* THETA_UNIT_TRANSVERSAL_EXISTS                                             *)
(*     There is a theta_unit_transversal (k,m) s0.                           *)
(* THETA_LEVEL_LIFT_INVARIANT                                                *)
(*     FF (g y) = FF g for y in the level group.                             *)
(* THETA_LEVEL_LIFT_LEFT_INVARIANT, _CENTRAL, _CONTINUOUS                    *)
(*     FF inherits d1, d2 and the continuity.                                *)
(*                                                                           *)
(* Route. The function under the class average, (p,u) |-> chi(h u) *         *)
(* theta_sum m (ev (act (g,h u) v)) for p = (g,h), is continuous on R(A) x   *)
(* H1 (THLF_PAIRS_NORM_ONE_CONTINUOUS, from THETA_SUM_CONTINUOUS of          *)
(* FLT/thetasum.ml and the continuity of chi), and invariant in u under      *)
(* the elements of m of norm 1 (K1 and K6 of the datum with the rational     *)
(* pair (1,c)): the class function. The class average depends only on the    *)
(* values on H1 (THAV_CLASS_AVERAGE_EQ of FLT/thetaaverage.ml: the band      *)
(* of the fundamental domain is measurable and y / s(y) has norm 1), so each *)
(* law on the pairs is an identity of the functions under the average on H1  *)
(* (K1, K4, K6, K9 under the sum over m, which is linear on absolutely       *)
(* summable families) followed                                               *)
(* by the translation invariance and the linearity of the average.           *)
(* For THETA_LIFT_EQ_PAIRS two choices (a,h), (a',h') differ by an element   *)
(* of k^x that is a norm of an idele, hence a norm from m (Hasse), and c1,   *)
(* c2 apply. d1, d2 and the level invariance follow from c1, c4 and K9 where *)
(* det g is in k^x Nm(J(m)); elsewhere both sides are 0, as these ideles are *)
(* a subgroup (SUBGROUP_OF_PRINCIPAL_IDELIC_NORMS). For the level lift, a    *)
(* matrix y of the level group permutes the transversal: det(y) t = t'       *)
(* Nm(e), and y dg(t) = dg(t') y' with det y' = Nm e.                        *)
(* Continuity: on the pairs by dominated convergence along sequences (the    *)
(* space of pairs is first countable:                                        *)
(* CONTINUOUS_MAP_SEQUENTIALLY_FIRST_COUNTABLE,                              *)
(* THLF_CLASS_AVERAGE_CONTINUOUS_GEN); the bound is the sup of the           *)
(* continuous function above on (the sequence with its limit) x W, W a       *)
(* compact set of ideles of norm 1 that meets every class modulo the         *)
(* elements of m of norm 1 (THLF_PAIRS_BOUND), so the majorant K7 of the     *)
(* datum is not used here. The projection of the pairs to G is open          *)
(* (THLF_PAIRS_FST_OPEN: Nm is an open map, and det : G -> J(k) is           *)
(* continuous for the idele topology, CONTINUOUS_MAP_RING_MATRIX_DET_IDELE), *)
(* and k^x Nm(J(m)) is an open, hence closed, subgroup of J(k)               *)
(* (OPEN_IN_PRINCIPAL_IDELIC_NORMS); so every g has an open neighbourhood on *)
(* which FX is 0 or is g |-> FP v0 (dg(a)^-1 g,h(g)).                        *)
(*                                                                           *)
(* Ingredients of the tree. Measures: MEASURE_DOMINATED_CONVERGENCE (FLT/    *)
(* FLT/measureconv.ml), MEASURE_INTEGRAL_COMPLEX_LMUL,                       *)
(* MEASURE_INTEGRAL_VSUM (measureintegral.ml),                               *)
(* RESTRICT_MEASURE (measurespace.ml), IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_   *)
(* POS_FINITE (idelefundomain.ml). Sums over m: USUMS_USUM (mf_analysis.ml), *)
(* FAMILY_SUMS_ADD, FAMILY_SUMS_COMPLEX_LMUL, FAMILY_SUMS_EQ (Multivariate/  *)
(* family_sums.ml). Ideles: TOPOLOGICAL_GROUP_IDELES, IDELE_NORM_MUL,        *)
(* IDELE_NORM_ADELE_MAP (ideles.ml), GROUP_                                  *)
(* HOMOMORPHISM_IDELIC_NORM, IDELIC_NORM_ADELE_MAP, IDELE_NORM_IDELIC_NORM   *)
(* (adele_basechange.ml), ADELE_BASECHANGE (first_inequality.ml: j maps      *)
(* ideles to ideles), HECKE_CHARACTER (heckechar.ml), SECOND_COUNTABLE_      *)
(* IDELE_TOPOLOGY (ideleclass_haar.ml),                                      *)
(* FINITE_UNIT_IDELES_OUTSIDE_EMPTY (unit_ideles.ml), IDELE_NORM_INTEGRAL_   *)
(* UNITS (ideles.ml). GL2: Library/matrix_groups.ml, TOPOLOGICAL_GROUP_      *)
(* GENERAL_LINEAR, CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY (gltopology.ml),      *)
(* SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY (adele_gltopology.ml),     *)
(* CONTINUOUS_MAP_RING_DET (adele_basechange.ml), the level groups and       *)
(* ADELIC_LEVEL_ONE_SUBGROUP, FINITE_ADELIC_GL_SUBGROUP, ADELICGL2_LEVEL_    *)
(* MAT2 (adelicgl2.ml). Topological groups: OPEN_IN_SUBGROUP_NEIGHBOURHOOD,  *)
(* CLOSED_IN_OPEN_SUBGROUP, TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS              *)
(* (Multivariate/profinite_groups.ml); COMPACT_IN_SEQUENCE_WITH_LIMIT        *)
(* (Multivariate/metric.ml).                                                 *)
(*                                                                           *)
(* The file uses twelve theorems of FLT/quadideles.ml (the ideles of         *)
(* the quadratic extension), FLT/thetaaverage.ml (the class average)         *)
(* and FLT/thetasum.ml (the continuity of the theta sum).                    *)
(* The first section holds general lemmas (no theta notion). Loading: the    *)
(* needs lines                                                               *)
(* below in this order (first_inequality.ml is needed for ADELE_BASECHANGE   *)
(* only); the file sets its numeral priorities and restores the interface    *)
(* at its end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 72 of the 73 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. thetasum.ml comes       *)
(* first: its chain has 100/fourier.ml, which sets no numeral priorities     *)
(* and loads only early in a chain.                                          *)
(* ------------------------------------------------------------------------- *)

let thetalift_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/measureconv.ml";;
type_invention_error := false;;
needs "FLT/first_inequality.ml";;
type_invention_error := false;;
needs "FLT/quadideles.ml";;
type_invention_error := false;;
needs "FLT/thetaaverage.ml";;
type_invention_error := thetalift_saved_tie;;

let thetalift_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The type of an adele of a field on the type A (an abbreviation for this   *)
(* file only: it is removed at the end).                                     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("thlf_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ------------------------------------------------------------------------- *)
(* Two helper tactics. THLF_CTX_TAC ttac th applies ttac to th with those of *)
(* its outer universally quantified variables that are named in thlf_ctx_    *)
(* names (the standing objects k, m, chi, s, mu, d, S, act, ev, eps, v0, N,  *)
(* s0, R) instantiated to the free variables of the same names in the goal;  *)
(* the other variables stay quantified, in their order. THLF_USE_TAC th, for *)
(* th = |- p ==> q: p is proved by rewriting with the assumptions, q is      *)
(* stripped into the assumptions.                                            *)
(* ------------------------------------------------------------------------- *)

let thlf_ctx_names =
  ["k"; "m"; "chi"; "s"; "mu"; "d"; "S"; "act"; "ev"; "eps"; "v0"; "N";
   "s0"; "R"];;

let THLF_CTX_TAC (ttac:thm_tactic) (th:thm) : tactic =
  fun (asl,w) ->
    let fvs = itlist (union o frees o concl o snd) asl (frees w) in
    let avs,_ = strip_forall(concl th) in
    let th1 = SPECL avs th in
    let pick v =
      let n = fst(dest_var v) in
      if not(mem n thlf_ctx_names) then failwith "pick" else
      let u = find (fun u -> fst(dest_var u) = n &&
                             can (type_match (type_of v) (type_of u)) [])
                   fvs in
      v,u in
    let prs = mapfilter pick avs in
    let tyin = itlist (fun (v,u) acc -> type_match (type_of v) (type_of u) acc)
                      prs [] in
    let th2 = INST_TYPE tyin th1 in
    let th3 = INST (map (fun (v,u) -> u,inst tyin v) prs) th2 in
    let rest = filter (fun v -> not(exists (fun (v',_) -> v' = v) prs)) avs in
    ttac (GENL (map (inst tyin) rest) th3) (asl,w);;

let THLF_USE_TAC (th:thm) : tactic =
  MP_TAC th THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC];;

let THLF_CTX_USE_TAC (th:thm) : tactic = THLF_CTX_TAC THLF_USE_TAC th;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Sequences in a first countable space: a sequentially continuous map is    *)
(* continuous (one direction of the equivalence of Multivariate/metric.ml).  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_SEQUENTIALLY_FIRST_COUNTABLE = prove
 (`!(top:A topology) (top':B topology) f.
        first_countable top /\
        (!x. x IN topspace top ==> f x IN topspace top') /\
        (!y a. (!n:num. y n IN topspace top) /\ limit top y a sequentially
               ==> limit top' (\n. f(y n)) (f a) sequentially)
        ==> continuous_map (top,top') f`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CONTINUOUS_MAP_SEQUENTIALLY] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Maps into the ideles: a map into a restricted product of unit groups,     *)
(* into the finite ideles and into the ideles is continuous when it and its  *)
(* pointwise inverse are continuous into the restricted product of the rings *)
(* (of the finite adeles, of the adeles). The first two are the local lemmas *)
(* lunits, lfin of CONTINUOUS_MAP_IDELE_NORM_DET                             *)
(* (FLT/adelic_height_compact.ml), the third is lemma_idele_cont of          *)
(* FLT/adele_glhaar.ml, with their proofs. Hence det : GL2 of the            *)
(* adeles -> ideles is continuous for the idele topology.                    *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNITS = prove
 (`!k (tops:K->A topology) (R:K->A ring) (s:K->A->bool) (top:B topology)
     (f:B->K->A) (g:B->K->A).
        (!i. i IN k
             ==> topspace(tops i) = ring_carrier(R i) /\
                 open_in (tops i) (s i) /\ s i subring_of R i /\
                 open_in (subtopology (tops i) {x | ring_unit (R i) x})
                         {y | ring_unit (subring_generated (R i) (s i)) y}) /\
        continuous_map (top,restricted_product_topology k tops s) f /\
        continuous_map (top,restricted_product_topology k tops s) g /\
        (!x i. x IN topspace top /\ i IN k
               ==> ring_mul (R i) (f x i) (g x i) = ring_1 (R i))
        ==> continuous_map
             (top,restricted_product_topology k
                   (\i. subtopology (tops i) {x | ring_unit (R i) x})
                   (\i. {y | ring_unit (subring_generated (R i) (s i)) y}))
             f`,
  (REPEAT GEN_TAC THEN
    REWRITE_TAC[FORALL_AND_THM;
                TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
    STRIP_TAC) THEN
    (SUBGOAL_THEN
     `!i y:A. (i:K) IN k
              ==> (ring_unit (subring_generated ((R:K->A ring) i) (s i)) y <=>
                   y IN s i /\ ?z. z IN s i /\ ring_mul (R i) y z = ring_1 (R
                     i))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_unit] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `!i:K. i IN k ==> (s:K->A->bool) i SUBSET ring_carrier(R i)`
    ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC]) THEN
    (SUBGOAL_THEN
     `!x. x IN topspace top
          ==> (f:B->K->A) x IN topspace(restricted_product_topology k tops s)
            /\
              (g:B->K->A) x IN topspace(restricted_product_topology k tops s)`
    MP_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[continuous_map]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; cartesian_product;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC) THEN
    (REWRITE_TAC[continuous_map; TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY;
                cartesian_product; IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY;
                IN_INTER] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:B) IN topspace top`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[ring_unit] THEN
        ASM_SMT_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{i | i IN k /\ ~((f:B->K->A) x i IN s i)} UNION
                    {i | i IN k /\ ~((g:B->K->A) x i IN s i)}` THEN
        ASM_REWRITE_TAC[FINITE_UNION] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN ASM_SMT_TAC[]];
      ALL_TAC]) THEN
    (X_GEN_TAC `u:(K->A)->bool` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY o
      lhand o snd) THEN
    ANTS_TAC THENL [BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
      SUBST1_TAC] THEN
    BETA_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x0:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f:B->K->A) x0`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:K->A->bool`
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[OPEN_IN_SUBTOPOLOGY;
      RIGHT_IMP_EXISTS_THM;
                                     SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `w:K->A->bool`)) THEN
    (EXISTS_TAC
     `{x | x IN topspace top /\
           (f:B->K->A) x IN
           cartesian_product k
            (\i. if v i = {y | ring_unit (subring_generated ((R:K->A ring) i)
                                            (s i)) y}
                 then s i else w i)} INTER
      {x | x IN topspace top /\
           (g:B->K->A) x IN
           cartesian_product k
            (\i. if v i = {y | ring_unit (subring_generated ((R:K->A ring) i)
                                            (s i)) y}
                 then s i else topspace((tops:K->A topology) i))}` THEN
    REPEAT CONJ_TAC) THENL
    [MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
      (MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `restricted_product_topology k (tops:K->A topology) s` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
      BETA_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[OPEN_IN_TOPSPACE];
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          FINITE_SUBSET)) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
        COND_CASES_TAC THEN ASM_SMT_TAC[]]);
     RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM]) THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; cartesian_product] THEN
      REWRITE_TAC[COND_RAND; COND_EXPAND] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[EXTENSION; IN_ELIM_THM; IN_INTER]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
      REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_RINV_UNIQUE; SUBSET;
        ring_unit];
     (REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:B) IN topspace top`)) THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        free_in `x:B` (concl th) && is_comb(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "cartesian_product"
                                 with Failure _ -> false)) (concl th)))) THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
    (RULE_ASSUM_TAC(fun th -> try MP (SPEC `i:K` th) (ASSUME `(i:K) IN k`)
                              with Failure _ -> th) THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_comb(concl th) && is_cond(rand(concl th))))) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THENL
    [FIRST_ASSUM(fun th -> if is_conj(concl th) && is_eq(rand(concl th)) &&
        lhs(rand(concl th)) = `(v:K->A->bool) i`
        then SUBST1_TAC(SYM(CONJUNCT2 th)) else failwith "no") THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `(v:K->A->bool) i`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC `(g:B->K->A) x i` THEN ASM_SIMP_TAC[];
     REWRITE_TAC[IN_INTER; IN_ELIM_THM; ring_unit] THEN REPEAT DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `(g:B->K->A) x i` THEN
        ASM_SIMP_TAC[]]]);;

let CONTINUOUS_MAP_INTO_FINITE_IDELE_TOPOLOGY = prove
 (`!(r:A ring) (top:B topology) f.
        dedekind_domain r /\
        continuous_map (top,finite_adele_topology r) f /\
        continuous_map (top,finite_adele_topology r)
                       (\x. ring_inv (finite_adele_ring r) (f x)) /\
        (!x. x IN topspace top ==> ring_unit (finite_adele_ring r) (f x))
        ==> continuous_map (top,finite_idele_topology r) f`,
  (REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})}`;
      `adic_completion_field_topology (r:A ring)`;
      `\P. fraction_ring(adic_completion_ring (r:A ring) P)`;
      `\P:A->bool. IMAGE (ring_fractionate (adic_completion_ring (r:A ring) P)
                           {a | ring_regular (adic_completion_ring r P) a})
                          (ring_carrier(adic_completion_ring r P))`;
      `top:B topology`;
      `f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `\x:B. ring_inv (finite_adele_ring (r:A ring))
              ((f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool) x)`]
     CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNITS) THEN
    BETA_TAC THEN
    REWRITE_TAC[GSYM finite_adele_topology; GSYM finite_idele_topology] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC) THENL
    [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY)
        THEN
      ASM_REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS;
                   SUBRING_ADIC_COMPLETION_INTEGERS];
     FIRST_ASSUM ACCEPT_TAC;
     FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `P:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_unit (finite_adele_ring r)
         ((f:B->(A->bool)->(num->A->bool)#(num->A->bool)->bool) x)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
      REWRITE_TAC[FINITE_ADELE_RING] THEN BETA_TAC THEN
      DISCH_THEN(MP_TAC o C AP_THM `P:A->bool`) THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM]]);;

let CONTINUOUS_MAP_INTO_IDELE_TOPOLOGY = prove
 (`!(k:A ring) (top:B topology)
    (f:B->(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))).
        number_field k /\
        continuous_map (top,adele_topology k) f /\
        continuous_map (top,adele_topology k)
                       (\x. ring_inv (adele_ring k) (f x)) /\
        (!x. x IN topspace top ==> ring_unit (adele_ring k) (f x))
        ==> continuous_map (top,idele_topology k) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN topspace top
          ==> ring_unit (infinite_adele_ring (k:A ring)) (FST(f x)) /\
              ring_unit (finite_adele_ring (ring_of_integers k)) (SND(f x)) /\
              ring_inv (finite_adele_ring (ring_of_integers k)) (SND(f x)) =
              SND(ring_inv (adele_ring k) (f x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[ADELE_RING_UNIT_FST; ADELE_RING_UNIT_SND] THEN
    MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                   `finite_adele_ring (ring_of_integers (k:A ring))`]
                  RING_HOMOMORPHISM_SND) THEN
    REWRITE_TAC[GSYM adele_ring] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRWISE] THEN CONJ_TAC THENL
   [REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST];
    MATCH_MP_TAC CONTINUOUS_MAP_INTO_FINITE_IDELE_TOPOLOGY THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `SND o (\x:B. ring_inv (adele_ring (k:A ring)) (f x))` THEN
      ASM_SIMP_TAC[o_THM] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND]]]);;

let CONTINUOUS_MAP_RING_MATRIX_DET_IDELE = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              idele_topology k)
             (ring_matrix_det (adele_ring k):thlf_adele^2^2->thlf_adele)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> continuous_map
               (general_linear_topology (adele_ring (k:A ring))
                                        (adele_topology k),
                adele_topology k)
               (\g:thlf_adele^2^2. g$i$j) /\
              continuous_map
               (general_linear_topology (adele_ring k) (adele_topology k),
                adele_topology k)
               (\g:thlf_adele^2^2. (ring_matrix_inv (adele_ring k) g)$i$j)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_IDELE_TOPOLOGY THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
    REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
      `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
       (thlf_adele^2^2)topology`;
      `\(i:num) (j:num) (g:thlf_adele^2^2). g$i$j`; `1..2`]
     CONTINUOUS_MAP_RING_DET) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\g:thlf_adele^2^2. ring_matrix_det (adele_ring (k:A ring))
                     (ring_matrix_inv (adele_ring k) g)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_GENERAL_LINEAR_GROUP;
               RING_MATRIX_DET_INV];
      REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
      MP_TAC(ISPECL
       [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
        `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
         (thlf_adele^2^2)topology`;
        `\(i:num) (j:num) (g:thlf_adele^2^2).
            (ring_matrix_inv (adele_ring (k:A ring)) g)$i$j`; `1..2`]
       CONTINUOUS_MAP_RING_DET) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]];
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Unordered sums: a constant factor, on the index set only; finite linear   *)
(* combinations.                                                             *)
(* ------------------------------------------------------------------------- *)

let USUM_COMPLEX_LMUL_EQ = prove
 (`!(s:A->bool) (f:A->complex) g c.
        family_summable s f /\ (!x. x IN s ==> g x = c * f x)
        ==> family_sum s g = c * family_sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN EXISTS_TAC `\x:A. c * (f:A->complex) x` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
  ASM_SIMP_TAC[USUMS_USUM]);;

let USUMS_VSUM_COMPLEX_LMUL = prove
 (`!(s:A->bool) (t:B->bool) (f:B->A->complex) c l.
        FINITE t /\ (!i. i IN t ==> ((f i) family_sums (l i)) s)
        ==> ((\x. vsum t (\i. c i * f i x))
             family_sums (vsum t (\i. c i * l i))) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`t:B->bool`,`t:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[family_sums; VSUM_0; DIST_REFL] THEN GEN_TAC THEN
    DISCH_TAC THEN
    EXISTS_TAC `{}:A->bool` THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_ADD THEN
    ASM_SIMP_TAC[FAMILY_SUMS_COMPLEX_LMUL; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Units of a ring; the matrices [a 0; 0 1] (corollaries of theorems of      *)
(* Library/ringtheory.ml and Library/matrix_groups.ml).                      *)
(* ------------------------------------------------------------------------- *)

let RING_MUL_LINV_LCANCEL = prove
 (`!(r:A ring) a x.
        ring_unit r a /\ x IN ring_carrier r
        ==> ring_mul r (ring_inv r a) (ring_mul r a x) = x`,
  SIMP_TAC[RING_MUL_INV_CANCEL]);;

let IN_GENERAL_LINEAR_GROUP_MAT2_DIAG = prove
 (`!(r:A ring) a.
        ring_unit r a
        ==> ring_mat2 a (ring_0 r) (ring_0 r) (ring_1 r) IN
            group_carrier(general_linear_group r) /\
            ring_matrix_det r (ring_mat2 a (ring_0 r) (ring_0 r) (ring_1 r)) =
            a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_MATRIX_DET_MAT2;
               RING_0; RING_1; RING_UNIT_1; RING_MUL_RID; RING_MUL_LZERO;
               RING_SUB_RZERO]);;

let RING_MATRIX_MUL_MAT2_DIAG = prove
 (`!(r:A ring) a b.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 a (ring_0 r) (ring_0 r) (ring_1 r))
              (ring_mat2 b (ring_0 r) (ring_0 r) (ring_1 r)) =
            ring_mat2 (ring_mul r a b) (ring_0 r) (ring_0 r) (ring_1 r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 RING_MATRIX_MUL_MAT2_DIAGONAL; RING_0; RING_1;
               RING_MUL_RZERO; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The unit ideles with infinite part 1: their idele norm is 1. The          *)
(* projections of the adele ring.                                            *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_UNIT_IDELES_OUTSIDE_EMPTY = prove
 (`!(k:A ring) e.
        number_field k /\ e IN unit_ideles_outside k {} /\
        FST e = ring_1(infinite_adele_ring k)
        ==> idele_norm k e = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [unit_ideles_outside]) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; FINITE_UNIT_IDELES_OUTSIDE_EMPTY;
               DEDEKIND_RING_OF_INTEGERS] THEN
  STRIP_TAC THEN MATCH_MP_TAC IDELE_NORM_INTEGRAL_UNITS THEN
  ASM_REWRITE_TAC[]);;

let ADELE_RING_FST_SND = prove
 (`!(k:A ring).
        ring_homomorphism (adele_ring k,infinite_adele_ring k) FST /\
        ring_homomorphism
          (adele_ring k,finite_adele_ring(ring_of_integers k)) SND /\
        FST(ring_1(adele_ring k)) = ring_1(infinite_adele_ring k) /\
        FST(ring_0(adele_ring k)) = ring_0(infinite_adele_ring k) /\
        SND(ring_1(adele_ring k)) =
        ring_1(finite_adele_ring(ring_of_integers k)) /\
        SND(ring_0(adele_ring k)) =
        ring_0(finite_adele_ring(ring_of_integers k))`,
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND;
              PROD_RING]);;

(* ------------------------------------------------------------------------- *)
(* The level group adelic_level_one k n INTER finite_adelic_gl_subgroup k:   *)
(* the determinant of its elements is a unit idele with infinite part 1; it  *)
(* contains [t 0; 0 1] for such t; it is a subgroup.                         *)
(* ------------------------------------------------------------------------- *)

(* The determinant of a matrix of the level group is a unit idele with
   infinite part 1. *)

let ADELIC_LEVEL_ONE_FINITE_DET = prove
 (`!(k:A ring) n kappa.
        number_field k /\
        kappa IN adelic_level_one k n INTER finite_adelic_gl_subgroup k
        ==> kappa IN group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_det (adele_ring k) kappa IN
            unit_ideles_outside k {} /\
            FST(ring_matrix_det (adele_ring k) kappa) =
            ring_1(infinite_adele_ring k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_INTER; adelic_level_one; finite_adelic_gl_subgroup;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_ASSUME_TAC(ISPEC `k:A ring` ADELE_RING_FST_SND) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [IN_GENERAL_LINEAR_GROUP]) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM;
                 FINITE_UNIT_IDELES_OUTSIDE_EMPTY;
                 DEDEKIND_RING_OF_INTEGERS] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`;
      `finite_adele_ring(ring_of_integers (k:A ring))`;
      `SND:thlf_adele->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `kappa:thlf_adele^2^2`] RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ring_matrix_map] THEN
    UNDISCH_TAC
     `((lambda i j. SND((kappa:thlf_adele^2^2)$i$j))
       :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) IN
      finite_level_one (ring_of_integers (k:A ring)) n` THEN
    SPEC_TAC(`((lambda i j. SND((kappa:thlf_adele^2^2)$i$j))
              :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`,
             `q:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    GEN_TAC THEN
    REWRITE_TAC[finite_level_one; finite_level_one_matrix;
                finite_level_zero_matrix; IN_ELIM_THM;
                IN_GENERAL_LINEAR_GROUP] THEN
    STRIP_TAC THEN
    REWRITE_TAC[ring_unit] THEN
    SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
             INTEGRAL_FINITE_ADELES_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_DET_IN_SUBRING THEN
      ASM_REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING; DIMINDEX_2];
      EXISTS_TAC
       `ring_matrix_det (finite_adele_ring(ring_of_integers (k:A ring)))
         (ring_matrix_inv (finite_adele_ring(ring_of_integers k))
           (q:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_DET_IN_SUBRING THEN
        ASM_REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING; DIMINDEX_2];
        ASM_SIMP_TAC[RING_MATRIX_DET_INV; RING_MUL_RINV]]];
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `infinite_adele_ring (k:A ring)`;
      `FST:thlf_adele->(A->complex)->complex`;
      `kappa:thlf_adele^2^2`] RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_matrix_map FST (kappa:thlf_adele^2^2) =
      ring_matrix_1 (infinite_adele_ring (k:A ring))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[CART_EQ; ring_matrix_map; ring_matrix_1; LAMBDA_BETA];
      REWRITE_TAC[RING_MATRIX_DET_1]]]);;

(* diag(y,1) is in the finite level group when y and its inverse are
   integral (FINITE_LEVEL_ONE_DIAG_UNIT of adeliclevelrat.ml, a file that
   is not in the needs chain of this one; the proof is the same). *)

let THLF_FINITE_LEVEL_ONE_DIAG = prove
 (`!(r:A ring) (n:A->bool) y.
        ring_unit (finite_adele_ring r) y /\
        y IN integral_finite_adeles r /\
        ring_inv (finite_adele_ring r) y IN integral_finite_adeles r
        ==> ring_mat2 y (ring_0 (finite_adele_ring r))
                      (ring_0 (finite_adele_ring r))
                      (ring_1 (finite_adele_ring r))
            IN finite_level_one r n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ring_unit]) THEN
  REWRITE_TAC[finite_level_one; IN_ELIM_THM; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DIAG] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LZERO; RING_SUB_RZERO; RING_0; RING_1;
               RING_INV; RING_SUB_REFL] THEN
  ASM_SIMP_TAC[ADELICGL2_LEVEL_MAT2; IN_SUBRING_0; IN_SUBRING_1;
               INTEGRAL_FINITE_ADELES_SUBRING; ADELICGL2_BALL_IDEAL;
               RING_SUB_REFL; RING_1]);;

(* The diagonal matrix of a unit idele with infinite part 1 is in the level
   group. *)

let ADELIC_LEVEL_ONE_FINITE_DIAG = prove
 (`!(k:A ring) n t.
        number_field k /\ t IN unit_ideles_outside k {} /\
        FST t = ring_1(infinite_adele_ring k)
        ==> ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                      (ring_1(adele_ring k)) IN
            adelic_level_one k n INTER finite_adelic_gl_subgroup k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(ISPEC `k:A ring` ADELE_RING_FST_SND) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [unit_ideles_outside]) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; FINITE_UNIT_IDELES_OUTSIDE_EMPTY;
               DEDEKIND_RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `t:thlf_adele`]
    IN_GENERAL_LINEAR_GROUP_MAT2_DIAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_INTER; adelic_level_one; finite_adelic_gl_subgroup;
                  IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ring_matrix_map; RING_MATRIX_MAP_MAT2] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC THLF_FINITE_LEVEL_ONE_DIAG THEN
    ASM_SIMP_TAC[ADELE_RING_UNIT_SND] THEN
    UNDISCH_TAC
     `ring_unit
       (subring_generated (finite_adele_ring(ring_of_integers (k:A ring)))
                          (integral_finite_adeles(ring_of_integers k)))
       (SND(t:thlf_adele))` THEN
    REWRITE_TAC[ring_unit] THEN
    SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
             INTEGRAL_FINITE_ADELES_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_RINV_UNIQUE; INTEGRAL_FINITE_ADELES_SUBRING;
                  subring_of; SUBSET];
    REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2; RING_MAT2_COMPONENT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]]);;

let ADELIC_LEVEL_ONE_FINITE_SUBGROUP = prove
 (`!(k:A ring) n.
        (adelic_level_one k n INTER finite_adelic_gl_subgroup k)
        subgroup_of general_linear_group(adele_ring k)`,
  SIMP_TAC[SUBGROUP_OF_INTER; ADELIC_LEVEL_ONE_SUBGROUP;
           FINITE_ADELIC_GL_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* Bundles of standing facts, for the proofs below (each clause is a theorem *)
(* of the tree: the norm, the principal adeles, a Hecke character, the map   *)
(* GL2(k) -> GL2 of the adeles, GL2 of a ring), identities in GL2 from       *)
(* GROUP_RULE, and the composition of continuous maps in the form used below *)
(* (its type variables have names that occur in no context of this file:     *)
(* MATCH_MP leaves the first one in place).                                  *)
(* ------------------------------------------------------------------------- *)

let THLF_IDELIC_NORM_FACTS = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I
        ==> (!x. ring_unit (adele_ring m) x
                 ==> ring_unit (adele_ring k) (idelic_norm (k,m) I x)) /\
            (!x y. ring_unit (adele_ring m) x /\ ring_unit (adele_ring m) y
                   ==> idelic_norm (k,m) I (ring_mul (adele_ring m) x y) =
                       ring_mul (adele_ring k) (idelic_norm (k,m) I x)
                                               (idelic_norm (k,m) I y)) /\
            idelic_norm (k,m) I (ring_1(adele_ring m)) =
            ring_1(adele_ring k) /\
            (!x. ring_unit (adele_ring m) x
                 ==> idelic_norm (k,m) I (ring_inv (adele_ring m) x) =
                     ring_inv (adele_ring k) (idelic_norm (k,m) I x)) /\
            (!x. ring_unit (adele_ring m) x
                 ==> idele_norm k (idelic_norm (k,m) I x) = idele_norm m x) /\
            (!c. c IN ring_carrier m
                 ==> idelic_norm (k,m) I (adele_map m c) =
                     adele_map k (algebra_norm (k,m) I c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                  IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[IDELE_NORM_IDELIC_NORM; IDELIC_NORM_ADELE_MAP]);;

let THLF_ADELE_MAP_FACTS = prove
 (`!(k:A ring).
        number_field k
        ==> (!a. ring_unit k a
                 ==> ring_unit (adele_ring k) (adele_map k a) /\
                     idele_norm k (adele_map k a) = &1 /\
                     adele_map k (ring_inv k a) =
                     ring_inv (adele_ring k) (adele_map k a)) /\
            (!a. a IN ring_carrier k
                 ==> adele_map k a IN ring_carrier(adele_ring k)) /\
            (!a b. a IN ring_carrier k /\ b IN ring_carrier k
                   ==> adele_map k (ring_mul k a b) =
                       ring_mul (adele_ring k) (adele_map k a)
                                               (adele_map k b)) /\
            adele_map k (ring_1 k) = ring_1(adele_ring k) /\
            adele_map k (ring_0 k) = ring_0(adele_ring k) /\
            idele_norm k (ring_1(adele_ring k)) = &1 /\
            ring_homomorphism (k,adele_ring k) (adele_map k)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a:A. ring_unit k a
          ==> ring_unit (adele_ring k) (adele_map k a) /\
              idele_norm k (adele_map k a) = &1 /\
              adele_map k (ring_inv k a) =
              ring_inv (adele_ring k) (adele_map k a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_ADELE_MAP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN
      ASM_MESON_TAC[FIELD_UNIT];
      ASM_MESON_TAC[RING_HOMOMORPHISM_INV]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 k:A`) THEN
  ASM_SIMP_TAC[RING_UNIT_1]);;

let THLF_HECKE_FACTS = prove
 (`!(m:A ring) chi.
        finite_order_hecke_character m chi
        ==> (!x y. ring_unit (adele_ring m) x /\ ring_unit (adele_ring m) y
                   ==> chi(ring_mul (adele_ring m) x y) = chi x * chi y) /\
            (!c. ring_unit m c ==> chi(adele_map m c) = Cx(&1)) /\
            continuous_map (idele_topology m,euclidean) chi`,
  REWRITE_TAC[finite_order_hecke_character; HECKE_CHARACTER; UNIT_GROUP;
              IN_ELIM_THM; principal_ideles] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let THLF_MATRIX_MAP_FACTS = prove
 (`!(k:A ring).
        number_field k
        ==> (!c:A^2^2.
                c IN group_carrier(general_linear_group k)
                ==> ring_matrix_map (adele_map k) c IN
                    group_carrier(general_linear_group(adele_ring k)) /\
                    ring_matrix_det (adele_ring k)
                      (ring_matrix_map (adele_map k) c) =
                    adele_map k (ring_matrix_det k c) /\
                    ring_matrix_map (adele_map k) (ring_matrix_inv k c) =
                    ring_matrix_inv (adele_ring k)
                      (ring_matrix_map (adele_map k) c)) /\
            (!c c':A^2^2.
                c IN group_carrier(general_linear_group k) /\
                c' IN group_carrier(general_linear_group k)
                ==> ring_matrix_map (adele_map k) (ring_matrix_mul k c c') =
                    ring_matrix_mul (adele_ring k)
                      (ring_matrix_map (adele_map k) c)
                      (ring_matrix_map (adele_map k) c')) /\
            ring_matrix_map (adele_map k) (ring_matrix_1 k:A^2^2) =
            ring_matrix_1 (adele_ring k)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `adele_ring (k:A ring)`;
                     `adele_map (k:A ring)`]
        (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MATRIX_DET_MAP THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP];
      MATCH_MP_TAC RING_MATRIX_MAP_INV THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
    ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP];
    MATCH_MP_TAC RING_MATRIX_MAP_1 THEN ASM_REWRITE_TAC[]]);;

let THLF_GL_FACTS = prove
 (`!(r:A ring).
        (!x:A^2^2.
            x IN group_carrier(general_linear_group r)
            ==> ring_matrix r x /\
                ring_unit r (ring_matrix_det r x) /\
                ring_matrix_det r x IN ring_carrier r /\
                ring_matrix_inv r x IN group_carrier(general_linear_group r) /\
                ring_matrix_det r (ring_matrix_inv r x) =
                ring_inv r (ring_matrix_det r x)) /\
        (!x y:A^2^2.
            x IN group_carrier(general_linear_group r) /\
            y IN group_carrier(general_linear_group r)
            ==> ring_matrix_mul r x y IN
                group_carrier(general_linear_group r) /\
                ring_matrix_det r (ring_matrix_mul r x y) =
                ring_mul r (ring_matrix_det r x) (ring_matrix_det r y))`,
  GEN_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP; RING_MATRIX_DET] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  SIMP_TAC[RING_MATRIX_INV; RING_UNIT_MATRIX_DET_INV; RING_MATRIX_DET_INV;
           RING_MATRIX_DET_MUL]);;

(* Identities in GL2 of a ring from GROUP_RULE. *)

let THLF_GL_RULE tm =
  (GEN `r:A ring` o REWRITE_RULE[CONJUNCT2 GENERAL_LINEAR_GROUP] o
   ISPEC `general_linear_group (r:A ring):(A^2^2)group` o GROUP_RULE) tm;;

let THLF_CONTINUOUS_MAP_COMPOSE = prove
 (`!(top':Z2 topology) (top'':Z3 topology) g.
        continuous_map (top',top'') g
        ==> !(f:Z1->Z2) top.
                continuous_map (top,top') f
                ==> continuous_map (top,top'') (\x. g(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:Z1 topology`; `top':Z2 topology`; `top'':Z3 topology`;
                 `f:Z1->Z2`; `g:Z2->Z3`] CONTINUOUS_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let THLF_DIAG_MAP = prove
 (`!(k:A ring) a.
        number_field k /\ ring_unit k a
        ==> ring_matrix_map (adele_map k)
              (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)) =
            ring_mat2 (adele_map k a) (ring_0(adele_ring k))
                      (ring_0(adele_ring k)) (ring_1(adele_ring k)) /\
            ring_matrix_map (adele_map k)
              (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)) =
            ring_matrix_inv (adele_ring k)
             (ring_mat2 (adele_map k a) (ring_0(adele_ring k))
                        (ring_0(adele_ring k)) (ring_1(adele_ring k))) /\
            ring_mat2 (adele_map k a) (ring_0(adele_ring k))
                      (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_det (adele_ring k)
             (ring_mat2 (adele_map k a) (ring_0(adele_ring k))
                        (ring_0(adele_ring k)) (ring_1(adele_ring k))) =
            adele_map k a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  THLF_CTX_USE_TAC THLF_ADELE_MAP_FACTS THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (adele_map k a)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; RING_MATRIX_INV_MAT2_DIAG;
               IN_GENERAL_LINEAR_GROUP_MAT2_DIAG]);;

(* ------------------------------------------------------------------------- *)
(* Ideles of m of norm 1 over k have idele norm 1. The ideles a Nm(h) of k,  *)
(* a in k^x and h an idele of m, are a subgroup of the ideles of k, and an   *)
(* open one when Nm is an open map.                                          *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_IDELIC_NORM_ONE = prove
 (`!(k:A ring) (m:A ring) u.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        ring_unit (adele_ring m) u /\
        idelic_norm (k,m) I u = ring_1(adele_ring k)
        ==> idele_norm m u = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`;
    `u:thlf_adele`]
    IDELE_NORM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[THLF_ADELE_MAP_FACTS]);;

let SUBGROUP_OF_PRINCIPAL_IDELIC_NORMS = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I
        ==> {z | ?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                       z = ring_mul (adele_ring k) (adele_map k a)
                                    (idelic_norm (k,m) I h)}
            subgroup_of unit_group(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  THLF_CTX_USE_TAC THLF_ADELE_MAP_FACTS THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_MUL];
    MAP_EVERY EXISTS_TAC
     [`ring_1 k:A`; `ring_1(adele_ring (m:A ring))`] THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1];
    X_GEN_TAC `z:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN
     `h:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
     STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv k a:A`; `ring_inv (adele_ring (m:A ring)) h`] THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RING_INV_MUL; RING_UNIT_IN_CARRIER];
    MAP_EVERY X_GEN_TAC
     [`z:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `z':((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN
       `h:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
       STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN
       `h':((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
       STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul k a a':A`; `ring_mul (adele_ring (m:A ring)) h h'`] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_IN_CARRIER] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r a h) (ring_mul r a' h') =
      ring_mul r (ring_mul r a a') (ring_mul r h (h':A))`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

let PRINCIPAL_IDELIC_NORMS_MUL = prove
 (`!(k:A ring) (m:A ring) w z.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        ring_unit (adele_ring k) z /\
        (?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
               w = ring_mul (adele_ring k) (adele_map k a)
                            (idelic_norm (k,m) I h))
        ==> ((?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                    ring_mul (adele_ring k) w z =
                    ring_mul (adele_ring k) (adele_map k a)
                             (idelic_norm (k,m) I h)) <=>
             (?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                    z = ring_mul (adele_ring k) (adele_map k a)
                                 (idelic_norm (k,m) I h)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`]
    SUBGROUP_OF_PRINCIPAL_IDELIC_NORMS) THEN
  ASM_REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `z:thlf_adele =
      ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) w)
               (ring_mul (adele_ring k) w z)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LINV_LCANCEL; RING_UNIT_IN_CARRIER];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let OPEN_IN_PRINCIPAL_IDELIC_NORMS = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2
        ==> open_in (idele_topology k)
             {z | ?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                        z = ring_mul (adele_ring k) (adele_map k a)
                                     (idelic_norm (k,m) I h)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  MAP_EVERY EXISTS_TAC
   [`unit_group(adele_ring (k:A ring))`;
    `IMAGE (idelic_norm (k:A ring,m:A ring) I)
           (topspace(idele_topology m))`] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES;
               SUBGROUP_OF_PRINCIPAL_IDELIC_NORMS] THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  THLF_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`] IDELIC_NORM_OPEN_MAP) THEN
    ASM_REWRITE_TAC[open_map] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[OPEN_IN_TOPSPACE];
    REWRITE_TAC[UNIT_GROUP; IN_IMAGE] THEN
    EXISTS_TAC `ring_1(adele_ring (m:A ring))` THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM; RING_UNIT_1];
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_IDELE_TOPOLOGY;
                 IN_ELIM_THM] THEN
    X_GEN_TAC `h:thlf_adele` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `h:thlf_adele`] THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_UNIT_IN_CARRIER]]);;

(* ========================================================================= *)
(* The pairs; the clauses of the datum that are used.                        *)
(* ========================================================================= *)

let THLF_IN_PAIRS = prove
 (`!(k:A ring) (m:A ring) g h.
        (g,h) IN theta_pairs (k,m) <=>
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit (adele_ring m) h /\
        idelic_norm (k,m) I h = ring_matrix_det (adele_ring k) g`,
  REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM]);;

let THLF_PAIR_MUL_IN_PAIRS = prove
 (`!(k:A ring) (m:A ring) p p'.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        p IN theta_pairs (k,m) /\ p' IN theta_pairs (k,m)
        ==> theta_pair_mul (k,m) p p' IN theta_pairs (k,m)`,
  REWRITE_TAC[FORALL_PAIR_THM; theta_pair_mul; THLF_IN_PAIRS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP; RING_UNIT_MUL] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_DET_MUL THEN
  ASM_SMT_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]);;

let THLF_RATIONAL_PAIRS = prove
 (`!(k:A ring) (m:A ring) r.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        r IN theta_rational_pairs (k,m)
        ==> r IN theta_pairs (k,m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_rational_pairs; IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:A^2^2` (X_CHOOSE_THEN `y:A`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[THLF_IN_PAIRS] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` THLF_MATRIX_MAP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

let THLF_PAIR_NORM_ONE = prove
 (`!(k:A ring) (m:A ring) g h u.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        (g,h) IN theta_pairs (k,m) /\ ring_unit (adele_ring m) u /\
        idelic_norm (k,m) I u = ring_1(adele_ring k)
        ==> (g,ring_mul (adele_ring m) h u) IN theta_pairs (k,m)`,
  REWRITE_TAC[THLF_IN_PAIRS] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MATRIX_DET]);;

let THLF_SCALAR_PAIR = prove
 (`!(k:A ring) (m:A ring) z.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ ring_unit (adele_ring k) z
        ==> ring_unit (adele_ring m) (adele_transport (k,m) I z) /\
            (ring_matrix_scalar (adele_ring k) z,adele_transport (k,m) I z) IN
            theta_pairs (k,m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_SIMP_TAC[ADELE_BASECHANGE];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[THLF_IN_PAIRS; RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP;
               RING_MATRIX_DET_SCALAR; DIMINDEX_2; RING_POW_2;
               RING_UNIT_IN_CARRIER] THEN
  MATCH_MP_TAC IDELIC_NORM_BASECHANGE_QUADRATIC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pair of a matrix whose determinant is a * Nm h.                       *)
(* ------------------------------------------------------------------------- *)

let THLF_DIAG_PAIR = prove
 (`!(k:A ring) (m:A ring) g a h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)
        ==> (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k)
                 (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
               g,h) IN theta_pairs (k,m)`,
  REPEAT STRIP_TAC THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  THLF_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  THLF_USE_TAC(ISPECL [`k:A ring`; `a:A`] THLF_DIAG_MAP) THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  ASM_SIMP_TAC[THLF_IN_PAIRS] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LINV_LCANCEL THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

let THLF_LEVEL_PAIR = prove
 (`!(k:A ring) (m:A ring) N kappa e.
        number_field k /\ number_field m /\
        kappa IN adelic_level_one k N INTER finite_adelic_gl_subgroup k /\
        e IN unit_ideles_outside m {} /\
        FST e = ring_1(infinite_adele_ring m) /\
        idelic_norm (k,m) I e = ring_matrix_det (adele_ring k) kappa
        ==> (kappa,e) IN theta_pairs (k,m) /\
            ring_unit (adele_ring m) e /\ idele_norm m e = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A ring`; `e:thlf_adele`]
    IDELE_NORM_UNIT_IDELES_OUTSIDE_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[THLF_IN_PAIRS] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`; `kappa:thlf_adele^2^2`]
    ADELIC_LEVEL_ONE_FINITE_DET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(e:thlf_adele) IN unit_ideles_outside (m:A ring) {}` THEN
  SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]);;

(* The clauses of the datum that this file uses (K1, K4, the two halves of
   K6 without the continuity of ev v, the finiteness of s0 and the level
   relation of K9, v0 IN S of K12, the ramification indices of K13).       *)

let THLF_DATUM = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0.
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
        ==> (!p v. p IN theta_pairs (k,m) /\ v IN S ==> act p v IN S) /\
            (!p p' v. p IN theta_pairs (k,m) /\ p' IN theta_pairs (k,m) /\
                      v IN S
                      ==> act (theta_pair_mul (k,m) p p') v =
                          act p (act p' v)) /\
            (!z v x. ring_unit (adele_ring k) z /\ v IN S /\
                     x IN ring_carrier(adele_ring m)
                     ==> ev (act (ring_matrix_scalar (adele_ring k) z,
                                  adele_transport (k,m) I z) v) x =
                         eps z * ev v x) /\
            (!v. v IN S
                 ==> family_summable (ring_carrier m)
                     (\x. ev v (adele_map m x))) /\
            (!p v. p IN theta_rational_pairs (k,m) /\ v IN S
                   ==> theta_sum m (ev (act p v)) = theta_sum m (ev v)) /\
            FINITE s0 /\
            (!p kappa e x.
                p IN theta_pairs (k,m) /\
                kappa IN adelic_level_one k N INTER
                         finite_adelic_gl_subgroup k /\
                e IN unit_ideles_outside m {} /\
                FST e = ring_1(infinite_adele_ring m) /\
                idelic_norm (k,m) I e = ring_matrix_det (adele_ring k) kappa /\
                x IN ring_carrier(adele_ring m)
                ==> chi e * ev (act (theta_pair_mul (k,m) p (kappa,e)) v0) x =
                    ev (act p v0) x) /\
            v0 IN S /\
            (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ~(P IN s0) /\
                   prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
                   ==> ramification_index
                         (ring_of_integers k,ring_of_integers m) I Q = 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_kernel_datum] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_SIMP_TAC[]));;

(* ========================================================================= *)
(* The class average: the band of the fundamental domain; linearity; the     *)
(* lift on the pairs depends on the values on the ideles of norm 1 only (by  *)
(* THAV_CLASS_AVERAGE_EQ of thetaaverage.ml).                                *)
(* ========================================================================= *)

let THLF_BAND = prove
 (`!(k:A ring) (m:A ring) s mu d.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m)) mu d
        ==> measure_carrier
             (restrict_measure mu
               (d INTER {y | ring_unit (adele_ring m) y /\
                             &1 <= idele_norm m y /\ idele_norm m y <= &2})) =
            d INTER {y | ring_unit (adele_ring m) y /\
                         &1 <= idele_norm m y /\ idele_norm m y <= &2} /\
            (d INTER {y | ring_unit (adele_ring m) y /\
                          &1 <= idele_norm m y /\ idele_norm m y <= &2}) IN
            measure_finite
             (restrict_measure mu
               (d INTER {y | ring_unit (adele_ring m) y /\
                             &1 <= idele_norm m y /\ idele_norm m y <= &2})) /\
            (!y. y IN d INTER {y | ring_unit (adele_ring m) y /\
                                   &1 <= idele_norm m y /\
                                   idele_norm m y <= &2}
                 ==> ring_unit (adele_ring m) (idele_conj_ratio m s y) /\
                     idelic_norm (k,m) I (idele_conj_ratio m s y) =
                     ring_1(adele_ring k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A ring`;
    `mu:thlf_adele measure_space`;
    `d:thlf_adele->bool`;
    `&1:real`; `&2:real`] IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC IDELE_CONJ_RATIO_NORM_ONE THEN ASM_REWRITE_TAC[]);;

let THLF_CLASS_AVERAGE_LMUL = prove
 (`!(k:A ring) (m:A ring) s mu d J c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_class_function (k,m) J
        ==> theta_class_average m s mu d (\u. c * J u) =
            c * theta_class_average m s mu d J`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_class_average] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `s:A->A`;
    `mu:thlf_adele measure_space`;
    `d:thlf_adele->bool`;
    `J:thlf_adele->complex`]
    THETA_CLASS_AVERAGE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:complex` o
    MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  SIMP_TAC[]);;

let THLF_CLASS_AVERAGE_VSUM = prove
 (`!(k:A ring) (m:A ring) s mu d (t:B->bool) J c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        FINITE t /\ (!i. i IN t ==> theta_class_function (k,m) (J i))
        ==> theta_class_average m s mu d (\u. vsum t (\i. c i * J i u)) =
            vsum t (\i. c i * theta_class_average m s mu d (J i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_class_average] THEN
  SUBGOAL_THEN
   `!i:B. i IN t
          ==> measure_integrable
               (restrict_measure mu
                 (d INTER {y | ring_unit (adele_ring (m:A ring)) y /\
                               &1 <= idele_norm m y /\
                               idele_norm m y <= &2}))
               (\y. c i * J i (idele_conj_ratio m s y)) /\
              measure_integral
               (restrict_measure mu
                 (d INTER {y | ring_unit (adele_ring m) y /\
                               &1 <= idele_norm m y /\
                               idele_norm m y <= &2}))
               (\y. c i * J i (idele_conj_ratio m s y)) =
              c i *
              measure_integral
               (restrict_measure mu
                 (d INTER {y | ring_unit (adele_ring m) y /\
                               &1 <= idele_norm m y /\
                               idele_norm m y <= &2}))
               (\y. J i (idele_conj_ratio m s y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `s:A->A`;
      `mu:thlf_adele measure_space`;
      `d:thlf_adele->bool`;
      `(J:B->thlf_adele->complex) i`]
      THETA_CLASS_AVERAGE_INTEGRABLE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(c:B->complex) i` o
      MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure mu
      (d INTER {y | ring_unit (adele_ring (m:A ring)) y /\
                    &1 <= idele_norm m y /\ idele_norm m y <= &2})`;
    `\(i:B) y. (c:B->complex) i *
               (J:B->thlf_adele->complex)
               i (idele_conj_ratio (m:A ring) s y)`;
    `t:B->bool`] MEASURE_INTEGRAL_VSUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]);;

let THLF_LIFT_PAIRS_CONG = prove
 (`!(k:A ring) (m:A ring) chi s mu d
    (act:thlf_adele^2^2#
         thlf_adele->X->X)
    ev v v' g h g' h'.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        idele_norm m h' = idele_norm m h /\
        (!u. ring_unit (adele_ring m) u /\
             idelic_norm (k,m) I u = ring_1(adele_ring k)
             ==> chi(ring_mul (adele_ring m) h' u) *
                 theta_sum m (ev (act (g',ring_mul (adele_ring m) h' u) v')) =
                 chi(ring_mul (adele_ring m) h u) *
                 theta_sum m (ev (act (g,ring_mul (adele_ring m) h u) v)))
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev) v' (g',h') =
            theta_lift_pairs (k,m) chi s mu d (act,ev) v (g,h)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[theta_lift_pairs] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC THAV_CLASS_AVERAGE_EQ THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The function under the class average: continuity, the class function, the *)
(* clauses K4, K6, K9 and linear relations under the sum over m.             *)
(* ========================================================================= *)

let THLF_PAIRS_NORM_ONE_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S
        ==> continuous_map
             (prod_topology
               (subtopology
                 (prod_topology
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   (idele_topology m))
                 (theta_pairs (k,m)))
               (subtopology (idele_topology m)
                 {u | ring_unit (adele_ring m) u /\
                      idelic_norm (k,m) I u = ring_1(adele_ring k)}),
              euclidean)
             (\z. chi(ring_mul (adele_ring m) (SND(FST z)) (SND z)) *
                  theta_sum m
                   (ev (act (FST(FST z),
                             ring_mul (adele_ring m) (SND(FST z)) (SND z))
                            v)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `tz = prod_topology
          (subtopology
            (prod_topology
              (general_linear_topology (adele_ring (k:A ring))
                                       (adele_topology k))
              (idele_topology (m:A ring)))
            (theta_pairs (k,m)))
          (subtopology (idele_topology m)
            {u | ring_unit (adele_ring m) u /\
                 idelic_norm (k,m) I u = ring_1(adele_ring k)})` THEN
  SUBGOAL_THEN
   `continuous_map (tz,idele_topology (m:A ring))
      (\z:(thlf_adele^2^2#thlf_adele)#thlf_adele. SND(FST z)) /\
    continuous_map (tz,idele_topology (m:A ring))
      (\z:(thlf_adele^2^2#thlf_adele)#thlf_adele. SND z) /\
    continuous_map
      (tz,general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
      (\z:(thlf_adele^2^2#thlf_adele)#thlf_adele. FST(FST z))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tz" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_SND_OF THEN
      EXISTS_TAC `general_linear_topology (adele_ring (k:A ring))
                    (adele_topology k):(thlf_adele^2^2)topology` THEN
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_FULLTOPOLOGY THEN
      EXISTS_TAC `theta_pairs (k:A ring,m:A ring)` THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_FULLTOPOLOGY THEN
      EXISTS_TAC `{u | ring_unit (adele_ring (m:A ring)) u /\
                       idelic_norm (k:A ring,m) I u =
                       ring_1(adele_ring k)}` THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND];
      MATCH_MP_TAC CONTINUOUS_MAP_FST_OF THEN
      EXISTS_TAC `idele_topology (m:A ring)` THEN
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_FULLTOPOLOGY THEN
      EXISTS_TAC `theta_pairs (k:A ring,m:A ring)` THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (tz,idele_topology (m:A ring))
      (\z:(thlf_adele^2^2#thlf_adele)#thlf_adele.
          ring_mul (adele_ring m) (SND(FST z)) (SND z))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group(adele_ring (m:A ring))`; `idele_topology (m:A ring)`;
      `tz:((thlf_adele^2^2#thlf_adele)#thlf_adele)topology`;
      `\z:(thlf_adele^2^2#thlf_adele)#thlf_adele. SND(FST z)`;
      `\z:(thlf_adele^2^2#thlf_adele)#thlf_adele. SND z`]
     CONTINUOUS_MAP_GROUP_MUL) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; UNIT_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [THLF_CTX_USE_TAC THLF_HECKE_FACTS THEN
    SUBGOAL_THEN
     `(\z:(thlf_adele^2^2#thlf_adele)#thlf_adele.
          (chi:thlf_adele->complex)
          (ring_mul (adele_ring (m:A ring)) (SND(FST z)) (SND z))) =
      chi o (\z. ring_mul (adele_ring m) (SND(FST z)) (SND z))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology (m:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  THLF_CTX_TAC (MP_TAC o SPEC `v:X`) THETA_SUM_CONTINUOUS THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z:(thlf_adele^2^2#thlf_adele)#thlf_adele.
       theta_sum (m:A ring)
        ((ev:X->thlf_adele->complex)
         (act (FST(FST z),ring_mul (adele_ring m) (SND(FST z)) (SND z))
              (v:X)))) =
    (\p. theta_sum m (ev (act p v))) o
    (\z. (FST(FST z),ring_mul (adele_ring m) (SND(FST z)) (SND z)))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `subtopology
     (prod_topology
       (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
       (idele_topology (m:A ring)))
     (theta_pairs (k,m))` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; CONTINUOUS_MAP_PAIRED] THEN
  EXPAND_TAC "tz" THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_PROD_TOPOLOGY;
              TOPSPACE_SUBTOPOLOGY; FORALL_PAIR_THM; IN_CROSS; IN_INTER;
              IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC THLF_PAIR_NORM_ONE THEN
  ASM_REWRITE_TAC[]);;

let THLF_THETA_SUM_RATIONAL = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v p r.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        p IN theta_pairs (k,m) /\ r IN theta_rational_pairs (k,m)
        ==> theta_sum m (ev (act (theta_pair_mul (k,m) r p) v)) =
            theta_sum m (ev (act p v))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THLF_DATUM) THEN
  SUBGOAL_THEN `r IN theta_pairs (k:A ring,m:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC THLF_RATIONAL_PAIRS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let THETA_LIFT_PAIRS_CLASS_FUNCTION = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v g h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        (g,h) IN theta_pairs (k,m)
        ==> theta_class_function (k,m)
             (\u. chi(ring_mul (adele_ring m) h u) *
                  theta_sum m (ev (act (g,ring_mul (adele_ring m) h u) v)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_class_function] THEN CONJ_TAC THENL
   [THLF_CTX_TAC (MP_TAC o SPEC `v:X`) THLF_PAIRS_NORM_ONE_CONTINUOUS THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      ISPEC `\u:thlf_adele. (g:thlf_adele^2^2,h:thlf_adele),u` o
      MATCH_MP THLF_CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                CONTINUOUS_MAP_CONST] THEN
    DISJ2_TAC THEN
    ASM_SIMP_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_PROD_TOPOLOGY; IN_INTER;
                 IN_CROSS; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                 TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[THLF_IN_PAIRS]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `u:thlf_adele`] THEN STRIP_TAC THEN BETA_TAC THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  THLF_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  THLF_USE_TAC(ISPEC `k:A ring` THLF_MATRIX_MAP_FACTS) THEN
  THLF_CTX_USE_TAC THLF_HECKE_FACTS THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [THLF_IN_PAIRS]) THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring m) h (ring_mul (adele_ring m) (adele_map m c) u) =
    ring_mul (adele_ring m) (adele_map (m:A ring) c)
                            (ring_mul (adele_ring m) h u)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r h (ring_mul r c u) = ring_mul r c (ring_mul r h (u:A))`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; COMPLEX_MUL_LID] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(g:thlf_adele^2^2,
     ring_mul (adele_ring m) (adele_map (m:A ring) c)
                             (ring_mul (adele_ring m) h u)) =
    theta_pair_mul (k,m)
     (ring_matrix_map (adele_map k) (ring_matrix_1 k:A^2^2),adele_map m c)
     (g,ring_mul (adele_ring m) h u)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[theta_pair_mul; PAIR_EQ] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
    ASM_SMT_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  THLF_CTX_TAC MATCH_MP_TAC THLF_THETA_SUM_RATIONAL THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC THLF_PAIR_NORM_ONE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[theta_rational_pairs; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`ring_matrix_1 k:A^2^2`; `c:A`] THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET_1] THEN
    MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP]]);;

let THLF_THETA_SUM_SCALAR = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v z.
        number_field m /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        ring_unit (adele_ring k) z
        ==> theta_sum m
             (ev (act (ring_matrix_scalar (adele_ring k) z,
                       adele_transport (k,m) I z) v)) =
            eps z * theta_sum m (ev v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THLF_DATUM) THEN
  REWRITE_TAC[theta_sum] THEN MATCH_MP_TAC USUM_COMPLEX_LMUL_EQ THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[THLF_ADELE_MAP_FACTS]);;

let THLF_THETA_SUM_LEVEL = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 p kappa e.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        p IN theta_pairs (k,m) /\
        kappa IN adelic_level_one k N INTER finite_adelic_gl_subgroup k /\
        e IN unit_ideles_outside m {} /\
        FST e = ring_1(infinite_adele_ring m) /\
        idelic_norm (k,m) I e = ring_matrix_det (adele_ring k) kappa
        ==> chi e *
            theta_sum m (ev (act (theta_pair_mul (k,m) p (kappa,e)) v0)) =
            theta_sum m (ev (act p v0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THLF_DATUM) THEN
  THLF_USE_TAC(ISPECL [`k:A ring`; `m:A ring`; `N:A->bool`;
                       `kappa:thlf_adele^2^2`; `e:thlf_adele`]
    THLF_LEVEL_PAIR) THEN
  THLF_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[theta_sum] THEN
  MATCH_MP_TAC USUM_COMPLEX_LMUL_EQ THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC THLF_PAIR_MUL_IN_PAIRS THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

let THLF_THETA_SUM_LINEAR = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0
    (t:B->bool) c w p.
        number_field m /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        FINITE t /\ (!i. i IN t ==> w i IN S) /\
        (!p x. p IN theta_pairs (k,m) /\ x IN ring_carrier (adele_ring m)
               ==> vsum t (\i. c i * ev (act p (w i)) x) = Cx(&0)) /\
        p IN theta_pairs (k,m)
        ==> vsum t (\i. c i * theta_sum m (ev (act p (w i)))) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THLF_DATUM) THEN
  THLF_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  REWRITE_TAC[theta_sum] THEN
  MP_TAC(ISPECL
   [`ring_carrier (m:A ring)`; `t:B->bool`;
    `\(i:B) (x:A). (ev:X->thlf_adele->complex)
                   (act (p:thlf_adele^2^2#thlf_adele) ((w:B->X) i))
                   (adele_map m x)`;
    `c:B->complex`;
    `\i:B. family_sum (ring_carrier (m:A ring))
            (\x. (ev:X->thlf_adele->complex)
                 (act (p:thlf_adele^2^2#thlf_adele) ((w:B->X) i))
                 (adele_map m x))`]
   USUMS_VSUM_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:B` THEN DISCH_TAC THEN MATCH_MP_TAC USUMS_USUM THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] FAMILY_SUMS_EQ))
  THEN
  DISCH_THEN(MP_TAC o SPEC `\x:A. Cx(&0)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[FAMILY_SUMS_UNIQUE]
   `((f:A->complex) family_sums (Cx(&0))) s
    ==> (f family_sums l) s ==> l = Cx(&0)`) THEN
  REWRITE_TAC[family_sums; VSUM_0; GSYM COMPLEX_VEC_0; DIST_REFL] THEN
  GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `{}:A->bool` THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET]);;

(* ========================================================================= *)
(* The laws of the lift on the pairs (c1 to c4 of G2, linear relations, the  *)
(* level).                                                                   *)
(* ========================================================================= *)

let THLF_LIFT_PAIRS_RATIONAL = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 v g h
    (c:A^2^2) y.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        (g,h) IN theta_pairs (k,m) /\
        c IN group_carrier(general_linear_group k) /\ ring_unit m y /\
        algebra_norm (k,m) I y = ring_matrix_det k c
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev) v
             (ring_matrix_mul (adele_ring k)
                (ring_matrix_map (adele_map k) c) g,
              ring_mul (adele_ring m) (adele_map m y) h) =
            theta_lift_pairs (k,m) chi s mu d (act,ev) v (g,h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC THLF_LIFT_PAIRS_CONG THEN
  ASM_REWRITE_TAC[] THEN
  THLF_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  THLF_USE_TAC(ISPECL [`m:A ring`;
       `chi:thlf_adele->complex`]
      THLF_HECKE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [THLF_IN_PAIRS]) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_MUL; REAL_MUL_LID]; ALL_TAC] THEN
  X_GEN_TAC `u:thlf_adele` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring m) (ring_mul (adele_ring m) (adele_map m y) h) u =
    ring_mul (adele_ring m) (adele_map (m:A ring) y)
                            (ring_mul (adele_ring m) h u)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r c h) u = ring_mul r c (ring_mul r h (u:A))`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; COMPLEX_MUL_LID] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) c) g,
     ring_mul (adele_ring m) (adele_map (m:A ring) y)
                             (ring_mul (adele_ring m) h u)) =
    theta_pair_mul (k,m)
     (ring_matrix_map (adele_map (k:A ring)) (c:A^2^2),adele_map m y)
     (g,ring_mul (adele_ring m) h u)`
  SUBST1_TAC THENL [REWRITE_TAC[theta_pair_mul]; ALL_TAC] THEN
  MATCH_MP_TAC THLF_THETA_SUM_RATIONAL THEN
  MAP_EVERY EXISTS_TAC
   [`chi:thlf_adele->complex`;
    `S:X->bool`;
    `eps:thlf_adele->complex`;
    `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC THLF_PAIR_NORM_ONE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[theta_rational_pairs; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`c:A^2^2`; `y:A`] THEN ASM_REWRITE_TAC[]]);;

let THETA_LIFT_PAIRS_NORM_ONE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 v g h u.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        (g,h) IN theta_pairs (k,m) /\ ring_unit (adele_ring m) u /\
        idelic_norm (k,m) I u = ring_1(adele_ring k)
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev) v
              (g,ring_mul (adele_ring m) h u) =
            theta_lift_pairs (k,m) chi s mu d (act,ev) v (g,h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [THLF_IN_PAIRS]) THEN
  SUBGOAL_THEN
   `idele_norm (m:A ring) (ring_mul (adele_ring m) h u) = idele_norm m h`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`;
     `u:thlf_adele`]
     IDELE_NORM_IDELIC_NORM_ONE) THEN
    ASM_SIMP_TAC[REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[theta_lift_pairs] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `s:A->A`;
    `mu:thlf_adele measure_space`;
    `d:thlf_adele->bool`;
    `\u. (chi:thlf_adele->complex)
         (ring_mul (adele_ring (m:A ring)) h u) *
         theta_sum m
          ((ev:X->thlf_adele->complex)
           (act (g:thlf_adele^2^2,
                 ring_mul (adele_ring m) h u) (v:X)))`;
    `u:thlf_adele`]
    THETA_CLASS_AVERAGE_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC THETA_LIFT_PAIRS_CLASS_FUNCTION THEN
    MAP_EVERY EXISTS_TAC
     [`S:X->bool`;
      `eps:thlf_adele->complex`;
      `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC THAV_CLASS_AVERAGE_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u':thlf_adele` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (m:A ring)) (ring_mul (adele_ring m) h u) u' =
    ring_mul (adele_ring m) h (ring_mul (adele_ring m) u' u)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r h u) u' =
      ring_mul r h (ring_mul r u' (u:A))`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    REFL_TAC]);;

let THETA_LIFT_PAIRS_MUL = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 v p
    g' h'.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        p IN theta_pairs (k,m) /\ (g',h') IN theta_pairs (k,m)
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev) v
              (theta_pair_mul (k,m) p (g',h')) =
            Cx(sqrt(idele_norm m h')) * chi h' *
            theta_lift_pairs (k,m) chi s mu d (act,ev) (act (g',h') v) p`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC
   `p:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#
      ((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
   (X_CHOOSE_THEN
     `h:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` SUBST1_TAC)) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THLF_DATUM) THEN
  THLF_CTX_USE_TAC THLF_HECKE_FACTS THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (m:A ring)) h /\ ring_unit (adele_ring m) h'`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[THLF_IN_PAIRS]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#
         ((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->X->X)
    (g',h') v IN S`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[theta_pair_mul; theta_lift_pairs] THEN
  ASM_SIMP_TAC[IDELE_NORM_MUL; SQRT_MUL; CX_MUL] THEN
  SUBGOAL_THEN
   `theta_class_average m s mu d
     (\u. chi(ring_mul (adele_ring m) (ring_mul (adele_ring m) h h') u) *
          theta_sum m
           ((ev:X->((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
            (act (ring_matrix_mul (adele_ring (k:A ring))
                    (g:thlf_adele^2^2) g',
                  ring_mul (adele_ring m) (ring_mul (adele_ring m) h h') u)
                 (v:X)))) =
    chi h' *
    theta_class_average (m:A ring) s mu d
     (\u. chi(ring_mul (adele_ring m) h u) *
          theta_sum m (ev (act (g,ring_mul (adele_ring m) h u)
                               (act (g',h') v))))`
  SUBST1_TAC THENL
   [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
  W(MP_TAC o PART_MATCH (rand o rand) THLF_CLASS_AVERAGE_LMUL o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    THLF_CTX_TAC MATCH_MP_TAC THETA_LIFT_PAIRS_CLASS_FUNCTION THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  THLF_CTX_TAC MATCH_MP_TAC THAV_CLASS_AVERAGE_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring m) (ring_mul (adele_ring m) h h') u =
    ring_mul (adele_ring (m:A ring)) (ring_mul (adele_ring m) h u) h'`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r h h') u =
      ring_mul r (ring_mul r h u) (h':A)`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (k:A ring)) g g',
     ring_mul (adele_ring (m:A ring)) (ring_mul (adele_ring m) h u) h') =
    theta_pair_mul (k,m) (g,ring_mul (adele_ring m) h u) (g',h')`
  SUBST1_TAC THENL [REWRITE_TAC[theta_pair_mul]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g,ring_mul (adele_ring (m:A ring)) h u) IN theta_pairs (k:A ring,m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THLF_PAIR_NORM_ONE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

let THETA_LIFT_PAIRS_CENTRAL = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 v g h z.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        (g,h) IN theta_pairs (k,m) /\ ring_unit (adele_ring k) z
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev) v
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) g,
               ring_mul (adele_ring m) (adele_transport (k,m) I z) h) =
            theta_central_character (k,m) chi eps z *
            theta_lift_pairs (k,m) chi s mu d (act,ev) v (g,h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THLF_DATUM) THEN
  THLF_CTX_USE_TAC THLF_HECKE_FACTS THEN
  THLF_USE_TAC(ISPECL [`k:A ring`; `m:A ring`; `z:thlf_adele`]
    THLF_SCALAR_PAIR) THEN
  SUBGOAL_THEN `ring_unit (adele_ring (m:A ring)) h` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[THLF_IN_PAIRS]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `jz:thlf_adele = adele_transport (k:A ring,m:A ring) I z` THEN
  REWRITE_TAC[theta_lift_pairs; theta_central_character] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sqrt(idele_norm (m:A ring) (ring_mul (adele_ring m) jz h)) =
    idele_norm (k:A ring) z * sqrt(idele_norm m h)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_MUL] THEN EXPAND_TAC "jz" THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `z:thlf_adele`]
      IDELE_NORM_BASECHANGE_QUADRATIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SQRT_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC POW_2_SQRT THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_class_average m s mu d
     (\u. chi(ring_mul (adele_ring m) (ring_mul (adele_ring m) jz h) u) *
          theta_sum m
           ((ev:X->thlf_adele->complex)
            (act (ring_matrix_mul (adele_ring (k:A ring))
                    (ring_matrix_scalar (adele_ring k) z)
                    (g:thlf_adele^2^2),
                  ring_mul (adele_ring m) (ring_mul (adele_ring m) jz h) u)
                 (v:X)))) =
    (chi jz * eps z) *
    theta_class_average (m:A ring) s mu d
     (\u. chi(ring_mul (adele_ring m) h u) *
          theta_sum m (ev (act (g,ring_mul (adele_ring m) h u) v)))`
  SUBST1_TAC THENL
   [ALL_TAC; REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING] THEN
  W(MP_TAC o PART_MATCH (rand o rand) THLF_CLASS_AVERAGE_LMUL o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    THLF_CTX_TAC MATCH_MP_TAC THETA_LIFT_PAIRS_CLASS_FUNCTION THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  THLF_CTX_TAC MATCH_MP_TAC THAV_CLASS_AVERAGE_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:thlf_adele` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring m) (ring_mul (adele_ring m) jz h) u =
    ring_mul (adele_ring (m:A ring)) jz (ring_mul (adele_ring m) h u)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r j h) u = ring_mul r j (ring_mul r h (u:A))`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_scalar (adele_ring k) z) g,
     ring_mul (adele_ring (m:A ring)) jz (ring_mul (adele_ring m) h u)) =
    theta_pair_mul (k,m) (ring_matrix_scalar (adele_ring k) z,jz)
                         (g,ring_mul (adele_ring m) h u)`
  SUBST1_TAC THENL [REWRITE_TAC[theta_pair_mul]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g,ring_mul (adele_ring (m:A ring)) h u) IN theta_pairs (k:A ring,m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THLF_PAIR_NORM_ONE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_sum (m:A ring)
     ((ev:X->thlf_adele->complex)
      (act (theta_pair_mul (k:A ring,m)
             (ring_matrix_scalar (adele_ring k) z,jz)
             (g,ring_mul (adele_ring m) h u)) (v:X))) =
    eps z * theta_sum m (ev (act (g,ring_mul (adele_ring m) h u) v))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN EXPAND_TAC "jz" THEN
    THLF_CTX_TAC MATCH_MP_TAC THLF_THETA_SUM_SCALAR THEN
    ASM_SIMP_TAC[];
    CONV_TAC COMPLEX_RING]);;

let THETA_LIFT_PAIRS_LINEAR = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    (t:B->bool) c w.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        FINITE t /\ (!i. i IN t ==> w i IN S) /\
        (!p x. p IN theta_pairs (k,m) /\ x IN ring_carrier (adele_ring m)
               ==> vsum t (\i. c i * ev (act p (w i)) x) = Cx(&0))
        ==> !p. p IN theta_pairs (k,m)
                ==> vsum t (\i. c i *
                                theta_lift_pairs (k,m) chi s mu d (act,ev)
                                  (w i) p) =
                    Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:thlf_adele^2^2`; `h:thlf_adele`] THEN DISCH_TAC THEN
  REWRITE_TAC[theta_lift_pairs] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `c * a * b = a * c * (b:complex)`] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC(COMPLEX_RING `x = Cx(&0) ==> a * x = Cx(&0)`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `s:A->A`; `mu:thlf_adele measure_space`;
    `d:thlf_adele->bool`; `t:B->bool`;
    `\(i:B) (u:thlf_adele).
        (chi:thlf_adele->complex) (ring_mul (adele_ring (m:A ring)) h u) *
        theta_sum m
         ((ev:X->thlf_adele->complex)
          (act (g:thlf_adele^2^2,ring_mul (adele_ring m) h u) ((w:B->X) i)))`;
    `c:B->complex`] THLF_CLASS_AVERAGE_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    THLF_CTX_TAC MATCH_MP_TAC THETA_LIFT_PAIRS_CLASS_FUNCTION THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `theta_class_average (m:A ring) s mu d (\u:thlf_adele. Cx(&0))` THEN
  CONJ_TAC THENL
   [THLF_CTX_TAC MATCH_MP_TAC THAV_CLASS_AVERAGE_EQ THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:thlf_adele` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `c * a * b = a * c * (b:complex)`] THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC(COMPLEX_RING `x = Cx(&0) ==> a * x = Cx(&0)`) THEN
    THLF_CTX_TAC MATCH_MP_TAC THLF_THETA_SUM_LINEAR THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC THLF_PAIR_NORM_ONE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[theta_class_average; GSYM COMPLEX_VEC_0;
                MEASURE_INTEGRAL_0]]);;

let THLF_LIFT_PAIRS_LEVEL = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 g h
    kappa e.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (g,h) IN theta_pairs (k,m) /\
        kappa IN adelic_level_one k N INTER finite_adelic_gl_subgroup k /\
        e IN unit_ideles_outside m {} /\
        FST e = ring_1(infinite_adele_ring m) /\
        idelic_norm (k,m) I e = ring_matrix_det (adele_ring k) kappa
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k) g kappa,
               ring_mul (adele_ring m) h e) =
            theta_lift_pairs (k,m) chi s mu d (act,ev) v0 (g,h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [THLF_IN_PAIRS]) THEN
  THLF_USE_TAC(ISPECL [`k:A ring`; `m:A ring`; `N:A->bool`;
                       `kappa:thlf_adele^2^2`; `e:thlf_adele`]
    THLF_LEVEL_PAIR) THEN
  THLF_CTX_USE_TAC THLF_HECKE_FACTS THEN
  MATCH_MP_TAC THLF_LIFT_PAIRS_CONG THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_MUL; REAL_MUL_RID]; ALL_TAC] THEN
  X_GEN_TAC `u:thlf_adele` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (m:A ring)) (ring_mul (adele_ring m) h e) u =
    ring_mul (adele_ring m) (ring_mul (adele_ring m) h u) e`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r h e) u = ring_mul r (ring_mul r h u) (e:A)`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (k:A ring)) g kappa,
     ring_mul (adele_ring (m:A ring)) (ring_mul (adele_ring m) h u) e) =
    theta_pair_mul (k,m) (g,ring_mul (adele_ring m) h u) (kappa,e)`
  SUBST1_TAC THENL [REWRITE_TAC[theta_pair_mul]; ALL_TAC] THEN
  SUBGOAL_THEN
   `chi e *
    theta_sum (m:A ring)
     ((ev:X->thlf_adele->complex)
      (act (theta_pair_mul (k:A ring,m)
             (g,ring_mul (adele_ring m) h u) (kappa,e)) (v0:X))) =
    theta_sum m (ev (act (g,ring_mul (adele_ring m) h u) v0))`
   (fun th -> REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; th]) THEN
  THLF_CTX_TAC MATCH_MP_TAC THLF_THETA_SUM_LEVEL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC THLF_PAIR_NORM_ONE THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The lift on GL2 of the adeles: the choice does not matter, left           *)
(* invariance, central character (d1, d2), the norm level group.             *)
(* ========================================================================= *)

let THLF_LIFT_PAIRS_SND = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 v g h h'.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        (g,h) IN theta_pairs (k,m) /\ (g,h') IN theta_pairs (k,m)
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev) v (g,h') =
            theta_lift_pairs (k,m) chi s mu d (act,ev) v (g,h)`,
  REPEAT STRIP_TAC THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (m:A ring)) h /\ ring_unit (adele_ring m) h' /\
    idelic_norm (k:A ring,m) I h' = idelic_norm (k,m) I h`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[THLF_IN_PAIRS]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h':thlf_adele = ring_mul (adele_ring (m:A ring)) h
                (ring_mul (adele_ring m) (ring_inv (adele_ring m) h) h')`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MUL_RINV_CANCEL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  THLF_CTX_TAC MATCH_MP_TAC THETA_LIFT_PAIRS_NORM_ONE THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
  MATCH_MP_TAC RING_MUL_LINV THEN ASM_SIMP_TAC[]);;

let THLF_LIFT_PAIRS_INDEPENDENT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 v g
    a h a' h'.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h) /\
        ring_unit k a' /\ ring_unit (adele_ring m) h' /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a') (idelic_norm (k,m) I h')
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev) v
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k)
                 (ring_mat2 (ring_inv k a') (ring_0 k) (ring_0 k) (ring_1 k)))
               g,h') =
            theta_lift_pairs (k,m) chi s mu d (act,ev) v
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k)
                 (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
               g,h)`,
  REPEAT STRIP_TAC THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  THLF_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  THLF_USE_TAC(ISPEC `k:A ring` THLF_MATRIX_MAP_FACTS) THEN
  SUBGOAL_THEN `ring_unit k (ring_mul k a (ring_inv k a'):A)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k a (ring_inv k a')) (ring_inv k a):A =
    ring_inv k a'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`] RING_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r a ia = ring_1 r
      ==> ring_mul r (ring_mul r a ia') ia = (ia':A)`) THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k)
      (adele_map (k:A ring) (ring_mul k a (ring_inv k a')))
      (idelic_norm (k,m:A ring) I h) =
    idelic_norm (k,m) I h'`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV] THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_map (k:A ring) a'`]
      RING_MUL_RINV) THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `ring_matrix_det (adele_ring k) (g:thlf_adele^2^2) =
      ring_mul (adele_ring k) (adele_map (k:A ring) a')
                              (idelic_norm (k,m:A ring) I h')` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IMP_IMP] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r a h = ring_mul r a' h' /\ ring_mul r a' ia' = ring_1 r
      ==> ring_mul r (ring_mul r a ia') h = (h':A)`) THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `b:A = ring_mul k a (ring_inv k a')` THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `b:A`;
                 `ring_mul (adele_ring (m:A ring)) h'
                           (ring_inv (adele_ring m) h)`]
    NUMBER_FIELD_HASSE_NORM_QUADRATIC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `idelic_norm (k:A ring,m:A ring) I h'`)) THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`;
                   `idelic_norm (k:A ring,m:A ring) I h`] RING_MUL_RINV) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r h ih = ring_1 r
      ==> ring_mul r (ring_mul r b h) ih = (b:A)`) THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
  THLF_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] IN_GENERAL_LINEAR_GROUP_MAT2_DIAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_inv k a:A`]
    IN_GENERAL_LINEAR_GROUP_MAT2_DIAG) THEN
  ASM_SIMP_TAC[RING_UNIT_INV] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring k)
      (ring_matrix_map (adele_map k)
        (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
      g,h) IN theta_pairs (k:A ring,m:A ring) /\
    (ring_matrix_mul (adele_ring k)
      (ring_matrix_map (adele_map k)
        (ring_mat2 (ring_inv k a') (ring_0 k) (ring_0 k) (ring_1 k)))
      g,h') IN theta_pairs (k,m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC THLF_DIAG_PAIR THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  THLF_CTX_TAC (MP_TAC o SPECL
   [`v:X`;
    `ring_matrix_mul (adele_ring k)
      (ring_matrix_map (adele_map (k:A ring))
        (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
      (g:thlf_adele^2^2)`;
    `h:thlf_adele`;
    `ring_mat2 (b:A) (ring_0 k) (ring_0 k) (ring_1 k)`; `c:A`])
   THLF_LIFT_PAIRS_RATIONAL THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
     (ring_matrix_map (adele_map (k:A ring))
       (ring_mat2 (b:A) (ring_0 k) (ring_0 k) (ring_1 k)))
     (ring_matrix_mul (adele_ring k)
       (ring_matrix_map (adele_map k)
         (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
       (g:thlf_adele^2^2)) =
    ring_matrix_mul (adele_ring k)
     (ring_matrix_map (adele_map k)
       (ring_mat2 (ring_inv k a') (ring_0 k) (ring_0 k) (ring_1 k)))
     g`
  SUBST1_TAC THENL
   [STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP th (CONJ
        (ASSUME `ring_mat2 (b:A) (ring_0 k) (ring_0 k) (ring_1 k) IN
                 group_carrier(general_linear_group k)`)
        (ASSUME `ring_mat2 (ring_inv k a:A) (ring_0 k) (ring_0 k)
                           (ring_1 k) IN
                 group_carrier(general_linear_group k)`)))]) THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAG; RING_INV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  THLF_CTX_TAC MATCH_MP_TAC THLF_LIFT_PAIRS_SND THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ASSUME
   `(ring_matrix_mul (adele_ring k)
      (ring_matrix_map (adele_map k)
        (ring_mat2 (ring_inv k a') (ring_0 k) (ring_0 k) (ring_1 k)))
      g,h') IN theta_pairs (k:A ring,m:A ring)`) THEN
  REWRITE_TAC[THLF_IN_PAIRS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_IN_CARRIER]);;

let THETA_LIFT_EQ_PAIRS = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 g a h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)
        ==> theta_lift (k,m) chi s mu d (act,ev) v0 g =
            theta_lift_pairs (k,m) chi s mu d (act,ev) v0
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k)
                 (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
               g,h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_lift] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `h:thlf_adele`] o
      REWRITE_RULE[NOT_EXISTS_THM] o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC
   `p0 = @p. ?a h.
             ring_unit k a /\ ring_unit (adele_ring (m:A ring)) h /\
             ring_matrix_det (adele_ring (k:A ring)) (g:thlf_adele^2^2) =
             ring_mul (adele_ring k) (adele_map k a)
                      (idelic_norm (k,m) I h) /\
             p = (ring_matrix_mul (adele_ring k)
                   (ring_matrix_map (adele_map k)
                     (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k)
                                (ring_1 k)))
                   g,h)` THEN
  SUBGOAL_THEN
   `?a' h'.
        ring_unit k a' /\ ring_unit (adele_ring (m:A ring)) h' /\
        ring_matrix_det (adele_ring (k:A ring)) (g:thlf_adele^2^2) =
        ring_mul (adele_ring k) (adele_map k a') (idelic_norm (k,m) I h') /\
        p0 = (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k)
                 (ring_mat2 (ring_inv k a') (ring_0 k) (ring_0 k) (ring_1 k)))
               g,h')`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p0" THEN CONV_TAC SELECT_CONV THEN
    MAP_EVERY EXISTS_TAC
     [`ring_matrix_mul (adele_ring k)
        (ring_matrix_map (adele_map (k:A ring))
          (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
        (g:thlf_adele^2^2),(h:thlf_adele)`; `a:A`; `h:thlf_adele`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THLF_DATUM) THEN
  THLF_CTX_TAC MATCH_MP_TAC THLF_LIFT_PAIRS_INDEPENDENT THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let THLF_LIFT_OUTSIDE = prove
 (`!(k:A ring) (m:A ring) chi s mu d
    (act:thlf_adele^2^2#thlf_adele->X->X) ev v g.
        ~(?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                ring_matrix_det (adele_ring k) g =
                ring_mul (adele_ring k) (adele_map k a)
                         (idelic_norm (k,m) I h))
        ==> theta_lift (k,m) chi s mu d (act,ev) v g = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_lift] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let THLF_LIFT_OUTSIDE_PAIR = prove
 (`!(k:A ring) (m:A ring) chi s mu d
    (act:thlf_adele^2^2#thlf_adele->X->X) ev v g x w.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        (?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
               w = ring_mul (adele_ring k) (adele_map k a)
                            (idelic_norm (k,m) I h)) /\
        ring_matrix_det (adele_ring k) x =
        ring_mul (adele_ring k) w (ring_matrix_det (adele_ring k) g) /\
        ~(?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                ring_matrix_det (adele_ring k) g =
                ring_mul (adele_ring k) (adele_map k a)
                         (idelic_norm (k,m) I h))
        ==> theta_lift (k,m) chi s mu d (act,ev) v x = Cx(&0) /\
            theta_lift (k,m) chi s mu d (act,ev) v g = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THEN MATCH_MP_TAC THLF_LIFT_OUTSIDE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `w:thlf_adele`;
                 `ring_matrix_det (adele_ring (k:A ring)) (g:thlf_adele^2^2)`]
    PRINCIPAL_IDELIC_NORMS_MUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]; ASM_SIMP_TAC[]]);;

let THETA_LIFT_LEFT_INVARIANT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    (c:A^2^2) g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        c IN group_carrier(general_linear_group k) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> theta_lift (k,m) chi s mu d (act,ev) v0
             (ring_matrix_mul (adele_ring k)
                (ring_matrix_map (adele_map k) c) g) =
            theta_lift (k,m) chi s mu d (act,ev) v0 g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THLF_DATUM) THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  THLF_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  THLF_USE_TAC(ISPEC `k:A ring` THLF_MATRIX_MAP_FACTS) THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  STRIP_ASSUME_TAC(ISPEC `k:A ring` THLF_GL_FACTS) THEN
  ABBREV_TAC `dc:A = ring_matrix_det k (c:A^2^2)` THEN
  SUBGOAL_THEN `ring_unit k (dc:A)` ASSUME_TAC THENL
   [EXPAND_TAC "dc" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map (k:A ring)) c)
                    (g:thlf_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_det (adele_ring k)
     (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) c) g) =
    ring_mul (adele_ring k) (adele_map k dc)
             (ring_matrix_det (adele_ring k) g)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `?a h. ring_unit k a /\ ring_unit (adele_ring (m:A ring)) h /\
          ring_matrix_det (adele_ring (k:A ring)) (g:thlf_adele^2^2) =
          ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)`
  THENL
   [ALL_TAC;
    THLF_CTX_TAC (MP_TAC o SPECL
     [`v0:X`; `g:thlf_adele^2^2`;
      `ring_matrix_mul (adele_ring k)
        (ring_matrix_map (adele_map (k:A ring)) (c:A^2^2))
        (g:thlf_adele^2^2)`;
      `adele_map (k:A ring) dc`]) THLF_LIFT_OUTSIDE_PAIR THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`dc:A`; `ring_1(adele_ring (m:A ring))`] THEN
      ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_RID; RING_UNIT_IN_CARRIER];
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:thlf_adele`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_unit k (ring_mul k dc a:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  THLF_CTX_TAC (MP_TAC o SPECL [`g:thlf_adele^2^2`; `a:A`; `h:thlf_adele`])
    THETA_LIFT_EQ_PAIRS THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  THLF_CTX_TAC (MP_TAC o SPECL
   [`ring_matrix_mul (adele_ring k)
      (ring_matrix_map (adele_map (k:A ring)) (c:A^2^2)) (g:thlf_adele^2^2)`;
    `ring_mul k dc a:A`; `h:thlf_adele`]) THETA_LIFT_EQ_PAIRS THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r x (ring_mul r y z) = ring_mul r (ring_mul r x y) (z:A)`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  THLF_USE_TAC(ISPECL [`k:A ring`; `a:A`] THLF_DIAG_MAP) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] IN_GENERAL_LINEAR_GROUP_MAT2_DIAG) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_inv k (ring_mul k dc a):A`]
    IN_GENERAL_LINEAR_GROUP_MAT2_DIAG) THEN
  ASM_SIMP_TAC[RING_UNIT_INV] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring k)
      (ring_matrix_inv (adele_ring k)
        (ring_mat2 (adele_map (k:A ring) a) (ring_0(adele_ring k))
                   (ring_0(adele_ring k)) (ring_1(adele_ring k))))
      g,h) IN theta_pairs (k,m:A ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `g:thlf_adele^2^2`; `a:A`;
                   `h:thlf_adele`] THLF_DIAG_PAIR) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  THLF_CTX_TAC (MP_TAC o SPECL
   [`v0:X`;
    `ring_matrix_mul (adele_ring k)
      (ring_matrix_inv (adele_ring k)
        (ring_mat2 (adele_map (k:A ring) a) (ring_0(adele_ring k))
                   (ring_0(adele_ring k)) (ring_1(adele_ring k))))
      (g:thlf_adele^2^2)`;
    `h:thlf_adele`;
    `ring_matrix_mul k
      (ring_matrix_mul k
        (ring_mat2 (ring_inv k (ring_mul k dc a)) (ring_0 k) (ring_0 k)
                   (ring_1 k))
        (c:A^2^2))
      (ring_mat2 (a:A) (ring_0 k) (ring_0 k) (ring_1 k))`;
    `ring_1 m:A`]) THLF_LIFT_PAIRS_RATIONAL THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_1; ALGEBRA_NORM_1] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
                 RING_MUL_LINV];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  THLF_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_UNIT_IN_CARRIER] THEN
  MATCH_MP_TAC(THLF_GL_RULE
   `group_mul G x (group_mul G c g) =
    group_mul G (group_mul G (group_mul G x c) e)
                (group_mul G (group_inv G e) (g:A^2^2))`) THEN
  ASM_SIMP_TAC[]);;

let THETA_LIFT_CENTRAL = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 z g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        ring_unit (adele_ring k) z /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> theta_lift (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) g) =
            theta_central_character (k,m) chi eps z *
            theta_lift (k,m) chi s mu d (act,ev) v0 g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THLF_DATUM) THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  THLF_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  THLF_USE_TAC(ISPECL [`k:A ring`; `m:A ring`; `z:thlf_adele`]
    THLF_SCALAR_PAIR) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [THLF_IN_PAIRS]) THEN
  ABBREV_TAC `jz:thlf_adele = adele_transport (k:A ring,m:A ring) I z` THEN
  ABBREV_TAC
   `sz:thlf_adele^2^2 = ring_matrix_scalar (adele_ring (k:A ring)) z` THEN
  ASM_CASES_TAC
   `?a h. ring_unit k a /\ ring_unit (adele_ring (m:A ring)) h /\
          ring_matrix_det (adele_ring (k:A ring)) (g:thlf_adele^2^2) =
          ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)`
  THENL
   [ALL_TAC;
    THLF_CTX_TAC (MP_TAC o SPECL
     [`v0:X`; `g:thlf_adele^2^2`;
      `ring_matrix_mul (adele_ring (k:A ring)) (sz:thlf_adele^2^2)
        (g:thlf_adele^2^2)`;
      `ring_matrix_det (adele_ring (k:A ring)) (sz:thlf_adele^2^2)`])
     THLF_LIFT_OUTSIDE_PAIR THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `jz:thlf_adele`] THEN
      ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID];
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:thlf_adele`
    STRIP_ASSUME_TAC)) THEN
  THLF_CTX_TAC (MP_TAC o SPECL [`g:thlf_adele^2^2`; `a:A`; `h:thlf_adele`])
    THETA_LIFT_EQ_PAIRS THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  THLF_CTX_TAC (MP_TAC o SPECL
   [`ring_matrix_mul (adele_ring (k:A ring)) (sz:thlf_adele^2^2)
        (g:thlf_adele^2^2)`;
    `a:A`; `ring_mul (adele_ring (m:A ring)) jz h`]) THETA_LIFT_EQ_PAIRS THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r x (ring_mul r y z) = ring_mul r y (ring_mul r x (z:A))`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  THLF_USE_TAC(ISPECL [`k:A ring`; `a:A`] THLF_DIAG_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring k)
      (ring_matrix_inv (adele_ring k)
        (ring_mat2 (adele_map (k:A ring) a) (ring_0(adele_ring k))
                   (ring_0(adele_ring k)) (ring_1(adele_ring k))))
      g,h) IN theta_pairs (k,m:A ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `g:thlf_adele^2^2`; `a:A`;
                   `h:thlf_adele`] THLF_DIAG_PAIR) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
     (ring_matrix_inv (adele_ring k)
       (ring_mat2 (adele_map (k:A ring) a) (ring_0(adele_ring k))
                  (ring_0(adele_ring k)) (ring_1(adele_ring k))))
     (ring_matrix_mul (adele_ring k) sz (g:thlf_adele^2^2)) =
    ring_matrix_mul (adele_ring k) sz
     (ring_matrix_mul (adele_ring k)
       (ring_matrix_inv (adele_ring k)
         (ring_mat2 (adele_map k a) (ring_0(adele_ring k))
                    (ring_0(adele_ring k)) (ring_1(adele_ring k))))
       g)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "sz" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  EXPAND_TAC "sz" THEN EXPAND_TAC "jz" THEN
  THLF_CTX_TAC MATCH_MP_TAC THETA_LIFT_PAIRS_CENTRAL THEN
  ASM_REWRITE_TAC[]);;

let THETA_LIFT_LEVEL_NORM_INVARIANT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 g
    kappa e.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        kappa IN adelic_level_one k N INTER finite_adelic_gl_subgroup k /\
        e IN unit_ideles_outside m {} /\
        FST e = ring_1(infinite_adele_ring m) /\
        idelic_norm (k,m) I e = ring_matrix_det (adele_ring k) kappa
        ==> theta_lift (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k) g kappa) =
            theta_lift (k,m) chi s mu d (act,ev) v0 g`,
  REPEAT STRIP_TAC THEN
  THLF_USE_TAC(ISPECL [`k:A ring`; `m:A ring`; `N:A->bool`;
                       `kappa:thlf_adele^2^2`; `e:thlf_adele`]
    THLF_LEVEL_PAIR) THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  THLF_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [THLF_IN_PAIRS]) THEN
  ASM_CASES_TAC
   `?a h. ring_unit k a /\ ring_unit (adele_ring (m:A ring)) h /\
          ring_matrix_det (adele_ring (k:A ring)) (g:thlf_adele^2^2) =
          ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:thlf_adele`
      STRIP_ASSUME_TAC)) THEN
    THLF_CTX_TAC (MP_TAC o SPECL [`g:thlf_adele^2^2`; `a:A`; `h:thlf_adele`])
      THETA_LIFT_EQ_PAIRS THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    THLF_CTX_TAC (MP_TAC o SPECL
     [`ring_matrix_mul (adele_ring (k:A ring)) (g:thlf_adele^2^2)
        (kappa:thlf_adele^2^2)`;
      `a:A`; `ring_mul (adele_ring (m:A ring)) h e`]) THETA_LIFT_EQ_PAIRS THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_mul r a x) y =
        ring_mul r a (ring_mul r x (y:A))`) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    THLF_USE_TAC(ISPECL [`k:A ring`; `a:A`] THLF_DIAG_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(ring_matrix_mul (adele_ring k)
        (ring_matrix_inv (adele_ring k)
          (ring_mat2 (adele_map (k:A ring) a) (ring_0(adele_ring k))
                     (ring_0(adele_ring k)) (ring_1(adele_ring k))))
        g,h) IN theta_pairs (k,m:A ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `g:thlf_adele^2^2`; `a:A`;
                     `h:thlf_adele`] THLF_DIAG_PAIR) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k)
       (ring_matrix_inv (adele_ring k)
         (ring_mat2 (adele_map (k:A ring) a) (ring_0(adele_ring k))
                    (ring_0(adele_ring k)) (ring_1(adele_ring k))))
       (ring_matrix_mul (adele_ring k) (g:thlf_adele^2^2)
         (kappa:thlf_adele^2^2)) =
      ring_matrix_mul (adele_ring k)
       (ring_matrix_mul (adele_ring k)
         (ring_matrix_inv (adele_ring k)
           (ring_mat2 (adele_map k a) (ring_0(adele_ring k))
                      (ring_0(adele_ring k)) (ring_1(adele_ring k))))
         g) kappa`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC]; ALL_TAC] THEN
    THLF_CTX_TAC MATCH_MP_TAC THLF_LIFT_PAIRS_LEVEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  THLF_CTX_TAC (MP_TAC o SPECL
   [`v0:X`; `g:thlf_adele^2^2`]) THLF_LIFT_OUTSIDE THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC THLF_LIFT_OUTSIDE THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`;
                 `ring_matrix_det (adele_ring (k:A ring))
                    (kappa:thlf_adele^2^2)`;
                 `ring_matrix_det (adele_ring (k:A ring)) (g:thlf_adele^2^2)`]
    PRINCIPAL_IDELIC_NORMS_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `e:thlf_adele`] THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k)
      (ring_matrix_det (adele_ring (k:A ring)) (kappa:thlf_adele^2^2))
      (ring_matrix_det (adele_ring k) (g:thlf_adele^2^2)) =
    ring_mul (adele_ring k) (ring_matrix_det (adele_ring k) g)
                            (ring_matrix_det (adele_ring k) kappa)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The transversal and the level lift (G4 c, d, e).                          *)
(* ========================================================================= *)

let THETA_UNIT_TRANSVERSAL_EXISTS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
        ==> ?R. theta_unit_transversal (k,m) s0 R`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THLF_DATUM) THEN
  MATCH_MP_TAC THETA_UNIT_TRANSVERSAL_EXISTS_GEN THEN ASM_REWRITE_TAC[]);;

(* The step of G4 d: for y in the level group and t a unit idele of k with
   infinite part 1, if det(y) t = t' Nm(e) with t' and e unit ideles with
   infinite part 1 then FX ((g y) dg(t)) = FX (g dg(t')). *)

let THLF_LEVEL_LIFT_STEP = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 g y
    t t' e.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN adelic_level_one k N INTER finite_adelic_gl_subgroup k /\
        t IN unit_ideles_outside k {} /\
        FST t = ring_1(infinite_adele_ring k) /\
        t' IN unit_ideles_outside k {} /\
        FST t' = ring_1(infinite_adele_ring k) /\
        e IN unit_ideles_outside m {} /\
        FST e = ring_1(infinite_adele_ring m) /\
        ring_mul (adele_ring k) (ring_matrix_det (adele_ring k) y) t =
        ring_mul (adele_ring k) t' (idelic_norm (k,m) I e)
        ==> theta_lift (k,m) chi s mu d (act,ev) v0
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k) g y)
               (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                            (ring_1(adele_ring k)))) =
            theta_lift (k,m) chi s mu d (act,ev) v0
             (ring_matrix_mul (adele_ring k) g
               (ring_mat2 t' (ring_0(adele_ring k)) (ring_0(adele_ring k))
                             (ring_1(adele_ring k))))`,
  REPEAT STRIP_TAC THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`; `y:thlf_adele^2^2`]
    ADELIC_LEVEL_ONE_FINITE_DET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) t /\ ring_unit (adele_ring k) t' /\
    ring_unit (adele_ring (m:A ring)) e`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(t:thlf_adele) IN unit_ideles_outside (k:A ring) {}`;
      `(t':thlf_adele) IN unit_ideles_outside (k:A ring) {}`;
      `(e:thlf_adele) IN unit_ideles_outside (m:A ring) {}`] THEN
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `t:thlf_adele`]
    IN_GENERAL_LINEAR_GROUP_MAT2_DIAG) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `t':thlf_adele`]
    IN_GENERAL_LINEAR_GROUP_MAT2_DIAG) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`; `t:thlf_adele`]
    ADELIC_LEVEL_ONE_FINITE_DIAG) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`; `t':thlf_adele`]
    ADELIC_LEVEL_ONE_FINITE_DIAG) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `dt:thlf_adele^2^2 =
    ring_mat2 t (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
              (ring_1(adele_ring k))` THEN
  ABBREV_TAC
   `dt':thlf_adele^2^2 =
    ring_mat2 t' (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
               (ring_1(adele_ring k))` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`]
    ADELIC_LEVEL_ONE_FINITE_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; SUBSET; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det (adele_ring (k:A ring))
     (ring_matrix_mul (adele_ring k)
       (ring_matrix_mul (adele_ring k)
         (ring_matrix_inv (adele_ring k) (dt':thlf_adele^2^2))
         (y:thlf_adele^2^2))
       (dt:thlf_adele^2^2)) =
    idelic_norm (k,m:A ring) I e`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `ring_mul (adele_ring k)
        (ring_matrix_det (adele_ring (k:A ring)) (y:thlf_adele^2^2)) t =
      ring_mul (adele_ring k) t' (idelic_norm (k,m:A ring) I e)` THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`; `t':thlf_adele`]
      RING_MUL_RINV) THEN
    ASM_REWRITE_TAC[IMP_IMP] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r t' it' = ring_1 r /\ ring_mul r dy t = ring_mul r t' ne
      ==> ring_mul r (ring_mul r it' dy) t = (ne:A)`) THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `y':thlf_adele^2^2 =
    ring_matrix_mul (adele_ring (k:A ring))
     (ring_matrix_mul (adele_ring k)
       (ring_matrix_inv (adele_ring k) (dt':thlf_adele^2^2))
       (y:thlf_adele^2^2))
     (dt:thlf_adele^2^2)` THEN
  SUBGOAL_THEN
   `(y':thlf_adele^2^2) IN
    adelic_level_one (k:A ring) N INTER finite_adelic_gl_subgroup k`
  ASSUME_TAC THENL [EXPAND_TAC "y'" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
     (ring_matrix_mul (adele_ring k) (g:thlf_adele^2^2) (y:thlf_adele^2^2))
     (dt:thlf_adele^2^2) =
    ring_matrix_mul (adele_ring k)
     (ring_matrix_mul (adele_ring k) g (dt':thlf_adele^2^2))
     (y':thlf_adele^2^2)`
  SUBST1_TAC THENL
   [EXPAND_TAC "y'" THEN
    MATCH_MP_TAC(THLF_GL_RULE
     `group_mul G (group_mul G g y) d =
      group_mul G (group_mul G g d')
        (group_mul G (group_mul G (group_inv G d') y) (d:A^2^2))`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  THLF_CTX_TAC MATCH_MP_TAC THETA_LIFT_LEVEL_NORM_INVARIANT THEN
  EXISTS_TAC `e:thlf_adele` THEN ASM_SIMP_TAC[]);;

let THETA_LEVEL_LIFT_INVARIANT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R g y.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN adelic_level_one k N INTER finite_adelic_gl_subgroup k
        ==> theta_level_lift (k,m) chi s mu d (act,ev) v0 R
              (ring_matrix_mul (adele_ring k) g y) =
            theta_level_lift (k,m) chi s mu d (act,ev) v0 R g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_level_lift] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [theta_unit_transversal]) THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`; `y:thlf_adele^2^2`]
    ADELIC_LEVEL_ONE_FINITE_DET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` UNIT_IDELES_INFINITE_PART_ONE_SUBGROUP) THEN
  MP_TAC(ISPEC `m:A ring` UNIT_IDELES_INFINITE_PART_ONE_SUBGROUP) THEN
  ASM_REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?f. !t. t IN R
            ==> (f:thlf_adele->thlf_adele) t IN R /\
                (?e. e IN unit_ideles_outside (m:A ring) {} /\
                     FST e = ring_1(infinite_adele_ring m) /\
                     ring_mul (adele_ring (k:A ring))
                       (ring_matrix_det (adele_ring k) (y:thlf_adele^2^2)) t =
                     ring_mul (adele_ring k) (f t) (idelic_norm (k,m) I e)) /\
                theta_lift (k,m) chi s mu d (act,ev) (v0:X)
                 (ring_matrix_mul (adele_ring k)
                   (ring_matrix_mul (adele_ring k) (g:thlf_adele^2^2) y)
                   (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                                (ring_1(adele_ring k)))) =
                theta_lift (k,m) chi s mu d (act,ev) v0
                 (ring_matrix_mul (adele_ring k) g
                   (ring_mat2 (f t) (ring_0(adele_ring k))
                              (ring_0(adele_ring k)) (ring_1(adele_ring k))))`
  (X_CHOOSE_TAC `f:thlf_adele->thlf_adele`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `t:thlf_adele` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:thlf_adele` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun x -> x = `s0:(A->bool)->bool`)) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_mul (adele_ring (k:A ring))
        (ring_matrix_det (adele_ring k) (y:thlf_adele^2^2)) t` o
     check (fun th ->
       can (dest_uexists o rand o snd o dest_forall) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(X_CHOOSE_THEN `t':thlf_adele` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `e:thlf_adele` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `t':thlf_adele` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `e:thlf_adele` THEN ASM_REWRITE_TAC[];
      THLF_CTX_TAC MATCH_MP_TAC THLF_LEVEL_LIFT_STEP THEN
      EXISTS_TAC `e:thlf_adele` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `t':thlf_adele` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun x -> x = `s0:(A->bool)->bool`)) (concl th))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t1 t2. t1 IN R /\ t2 IN R /\
            (f:thlf_adele->thlf_adele) t1 = f t2 ==> t1 = t2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(t1:thlf_adele) IN unit_ideles_outside (k:A ring) {} /\
      FST t1 = ring_1(infinite_adele_ring k) /\
      (t2:thlf_adele) IN unit_ideles_outside k {} /\
      FST t2 = ring_1(infinite_adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_forall(concl th) &&
           can (find_term (fun x -> x = `s0:(A->bool)->bool`)) (concl th)
        then MP_TAC(SPEC `t1:thlf_adele` th) THEN
             MP_TAC(SPEC `t2:thlf_adele` th)
        else NO_TAC) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         free_in `f:thlf_adele->thlf_adele` (concl th)
      then MP_TAC(SPEC `t2:thlf_adele` th) THEN
           MP_TAC(SPEC `t1:thlf_adele` th)
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `e1:thlf_adele` STRIP_ASSUME_TAC) (K ALL_TAC))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `e2:thlf_adele` STRIP_ASSUME_TAC) (K ALL_TAC))) THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring (m:A ring)) e1 /\ ring_unit (adele_ring m) e2`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k) (idelic_norm (k:A ring,m:A ring) I e1) /\
      ring_unit (adele_ring k) (idelic_norm (k,m) I e2)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t1:thlf_adele` o check (fun th ->
      can (dest_uexists o rand o snd o dest_forall) (concl th))) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ring_1(adele_ring (m:A ring))` THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_UNIT_IN_CARRIER];
      EXISTS_TAC `ring_mul (adele_ring (m:A ring)) e1
                           (ring_inv (adele_ring m) e2)` THEN
      ASM_SIMP_TAC[RING_UNIT_INV] THEN
      MAP_EVERY UNDISCH_TAC
       [`ring_mul (adele_ring (k:A ring))
           (ring_matrix_det (adele_ring k) (y:thlf_adele^2^2)) t1 =
         ring_mul (adele_ring k) ((f:thlf_adele->thlf_adele) t2)
                  (idelic_norm (k,m:A ring) I e1)`;
        `ring_mul (adele_ring (k:A ring))
           (ring_matrix_det (adele_ring k) (y:thlf_adele^2^2)) t2 =
         ring_mul (adele_ring k) ((f:thlf_adele->thlf_adele) t2)
                  (idelic_norm (k,m:A ring) I e2)`] THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`;
                     `idelic_norm (k:A ring,m:A ring) I e2`]
        RING_MUL_RINV) THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`;
                     `ring_matrix_det (adele_ring (k:A ring))
                        (y:thlf_adele^2^2)`] RING_MUL_RINV) THEN
      ASM_SIMP_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul r dy idy = ring_1 r /\ ring_mul r n2 in2 = ring_1 r /\
        ring_mul r dy t2 = ring_mul r t' n2 /\
        ring_mul r dy t1 = ring_mul r t' n1
        ==> t1 = ring_mul r t2 (ring_mul r n1 (in2:A))`) THEN
      ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum (IMAGE (f:thlf_adele->thlf_adele) R)
      (\t. theta_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v0:X)
            (ring_matrix_mul (adele_ring k) (g:thlf_adele^2^2)
              (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                           (ring_1(adele_ring k)))))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[o_THM];
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]]]);;

(* For t in the transversal, dg(t) is in GL2 of the adeles. *)

let THLF_TRANSVERSAL_DIAG = prove
 (`!(k:A ring) (m:A ring) s0 R t.
        theta_unit_transversal (k,m) s0 R /\ t IN R
        ==> ring_unit (adele_ring k) t /\
            ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                        (ring_1(adele_ring k)) IN
            group_carrier(general_linear_group(adele_ring k))`,
  REWRITE_TAC[theta_unit_transversal] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `t:thlf_adele` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun x -> x = `s0:(A->bool)->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG]]);;

let THETA_LEVEL_LIFT_LEFT_INVARIANT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    (c:A^2^2) g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        c IN group_carrier(general_linear_group k) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> theta_level_lift (k,m) chi s mu d (act,ev) v0 R
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_map (adele_map k) c) g) =
            theta_level_lift (k,m) chi s mu d (act,ev) v0 R g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_level_lift] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:thlf_adele` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `s0:(A->bool)->bool`;
                 `R:thlf_adele->bool`; `t:thlf_adele`]
    THLF_TRANSVERSAL_DIAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  THLF_USE_TAC(ISPEC `k:A ring` THLF_MATRIX_MAP_FACTS) THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC] THEN
  THLF_CTX_TAC MATCH_MP_TAC THETA_LIFT_LEFT_INVARIANT THEN
  ASM_SIMP_TAC[]);;

let THETA_LEVEL_LIFT_CENTRAL = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R z g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        ring_unit (adele_ring k) z /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> theta_level_lift (k,m) chi s mu d (act,ev) v0 R
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) g) =
            theta_central_character (k,m) chi eps z *
            theta_level_lift (k,m) chi s mu d (act,ev) v0 R g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_level_lift] THEN
  SUBGOAL_THEN `FINITE(R:thlf_adele->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `theta_unit_transversal (k:A ring,m:A ring) s0 R` THEN
    SIMP_TAC[theta_unit_transversal];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:thlf_adele` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `s0:(A->bool)->bool`;
                 `R:thlf_adele->bool`; `t:thlf_adele`]
    THLF_TRANSVERSAL_DIAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  SUBGOAL_THEN
   `ring_matrix_scalar (adele_ring (k:A ring)) z IN
    group_carrier(general_linear_group(adele_ring k):(thlf_adele^2^2)group)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC] THEN
  THLF_CTX_TAC MATCH_MP_TAC THETA_LIFT_CENTRAL THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Continuity.                                                               *)
(* ========================================================================= *)

let THLF_PAIRS_FIXED_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v u.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        ring_unit (adele_ring m) u /\
        idelic_norm (k,m) I u = ring_1(adele_ring k)
        ==> continuous_map
             (subtopology
               (prod_topology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (idele_topology m))
               (theta_pairs (k,m)),
              euclidean)
             (\p. chi(ring_mul (adele_ring m) (SND p) u) *
                  theta_sum m
                   (ev (act (FST p,ring_mul (adele_ring m) (SND p) u) v)))`,
  REPEAT STRIP_TAC THEN
  THLF_CTX_TAC (MP_TAC o SPEC `v:X`) THLF_PAIRS_NORM_ONE_CONTINUOUS THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    ISPEC `\p:thlf_adele^2^2#thlf_adele. p,(u:thlf_adele)` o
    MATCH_MP THLF_CONTINUOUS_MAP_COMPOSE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
              CONTINUOUS_MAP_CONST] THEN
  DISJ2_TAC THEN
  ASM_SIMP_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; TOPSPACE_IDELE_TOPOLOGY;
               IN_ELIM_THM]);;

let THLF_PAIRS_BOUND = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v cs.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        compact_in
         (subtopology
           (prod_topology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (idele_topology m))
           (theta_pairs (k,m))) cs
        ==> ?b. !p u. p IN cs /\ ring_unit (adele_ring m) u /\
                      idelic_norm (k,m) I u = ring_1(adele_ring k)
                      ==> norm(chi(ring_mul (adele_ring m) (SND p) u) *
                               theta_sum m
                                (ev (act (FST p,
                                          ring_mul (adele_ring m) (SND p) u)
                                         v))) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] IDELIC_NORM_ONE_COMPACT_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:thlf_adele->bool` STRIP_ASSUME_TAC) THEN
  THLF_CTX_TAC (MP_TAC o SPEC `v:X`) THLF_PAIRS_NORM_ONE_CONTINUOUS THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `(cs:thlf_adele^2^2#thlf_adele->bool) CROSS (W:thlf_adele->bool)` o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] IMAGE_COMPACT_IN)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPACT_IN_CROSS; COMPACT_IN_SUBTOPOLOGY] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:thlf_adele^2^2#thlf_adele`; `u:thlf_adele`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(FST(p:thlf_adele^2^2#thlf_adele),SND p) IN
    theta_pairs (k:A ring,m:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[PAIR] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE o check (fun th ->
      rand(concl th) = `cs:thlf_adele^2^2#thlf_adele->bool`)) THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; IN_INTER] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:thlf_adele` o check (fun th ->
    is_forall(concl th) &&
    is_imp(snd(dest_forall(concl th))) &&
    is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `w:thlf_adele`
    STRIP_ASSUME_TAC)) THEN
  THLF_CTX_TAC (MP_TAC o SPECL
   [`v:X`; `FST(p:thlf_adele^2^2#thlf_adele)`;
    `SND(p:thlf_adele^2^2#thlf_adele)`])
    THETA_LIFT_PAIRS_CLASS_FUNCTION THEN
  ASM_REWRITE_TAC[theta_class_function] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `w:thlf_adele`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(p:thlf_adele^2^2#thlf_adele),(w:thlf_adele)`) THEN
  ASM_REWRITE_TAC[IN_CROSS]);;

let THLF_CLASS_AVERAGE_CONTINUOUS_GEN = prove
 (`!(k:A ring) (m:A ring) s mu d (tp:Y topology) (J:Y->thlf_adele->complex).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        first_countable tp /\
        (!p. p IN topspace tp ==> theta_class_function (k,m) (J p)) /\
        (!u. ring_unit (adele_ring m) u /\
             idelic_norm (k,m) I u = ring_1(adele_ring k)
             ==> continuous_map (tp,euclidean) (\p. J p u)) /\
        (!cs. compact_in tp cs
              ==> ?b. !p u. p IN cs /\ ring_unit (adele_ring m) u /\
                            idelic_norm (k,m) I u = ring_1(adele_ring k)
                            ==> norm(J p u) <= b)
        ==> continuous_map (tp,euclidean)
              (\p. theta_class_average m s mu d (J p))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_SEQUENTIALLY_FIRST_COUNTABLE THEN
  ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV; LIMIT_EUCLIDEAN] THEN
  MAP_EVERY X_GEN_TAC [`y:num->Y`; `a:Y`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:Y) IN topspace tp` ASSUME_TAC THENL
   [UNDISCH_TAC `limit tp (y:num->Y) a sequentially` THEN
    SIMP_TAC[limit];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in tp ((a:Y) INSERT IMAGE (y:num->Y) (:num))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_SEQUENCE_WITH_LIMIT THEN
    EXISTS_TAC `y:num->Y` THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(a:Y) INSERT IMAGE (y:num->Y) (:num)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
              FORALL_IN_IMAGE; IN_UNIV] THEN
  REWRITE_TAC[IMP_IMP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `s:A->A`;
                 `mu:thlf_adele measure_space`; `d:thlf_adele->bool`]
    THLF_BAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[theta_class_average] THEN
  MATCH_MP_TAC MEASURE_DOMINATED_CONVERGENCE THEN
  EXISTS_TAC `\x:thlf_adele. b:real` THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC THETA_CLASS_AVERAGE_INTEGRABLE THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC THETA_CLASS_AVERAGE_INTEGRABLE THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_CONST]
     `measure_carrier mm IN measure_finite mm
      ==> measure_real_integrable mm (\x:Z1. c:real)`) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:thlf_adele` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM LIMIT_EUCLIDEAN] THEN
    MP_TAC(ISPECL
     [`sequentially`; `tp:Y topology`; `euclidean:complex topology`;
      `y:num->Y`;
      `\p. (J:Y->thlf_adele->complex) p (idele_conj_ratio (m:A ring) s x)`;
      `a:Y`] CONTINUOUS_MAP_LIMIT) THEN
    ASM_SIMP_TAC[o_DEF]]);;

let THLF_LIFT_PAIRS_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 v.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S
        ==> continuous_map
             (subtopology
               (prod_topology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (idele_topology m))
               (theta_pairs (k,m)),
              euclidean)
             (theta_lift_pairs (k,m) chi s mu d (act,ev) v)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\p. Cx(sqrt(idele_norm (m:A ring) (SND p))) *
        theta_class_average m s mu d
         (\u. chi(ring_mul (adele_ring m) (SND p) u) *
              theta_sum m
               ((ev:X->thlf_adele->complex)
                (act (FST p:thlf_adele^2^2,
                      ring_mul (adele_ring m) (SND p) u) (v:X))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; theta_lift_pairs]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN MATCH_MP_TAC CONTINUOUS_MAP_SQRT THEN
    SUBGOAL_THEN
     `(\p:thlf_adele^2^2#thlf_adele. idele_norm (m:A ring) (SND p)) =
      idele_norm m o SND`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology (m:A ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    REWRITE_TAC[CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `s:A->A`; `mu:thlf_adele measure_space`;
    `d:thlf_adele->bool`;
    `subtopology
      (prod_topology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        (idele_topology (m:A ring)))
      (theta_pairs (k,m))`;
    `\(p:thlf_adele^2^2#thlf_adele) (u:thlf_adele).
        (chi:thlf_adele->complex)
          (ring_mul (adele_ring (m:A ring)) (SND p) u) *
        theta_sum m
         ((ev:X->thlf_adele->complex)
          (act (FST p,ring_mul (adele_ring m) (SND p) u) (v:X)))`]
   THLF_CLASS_AVERAGE_CONTINUOUS_GEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIRST_COUNTABLE_SUBTOPOLOGY THEN
    MATCH_MP_TAC SECOND_COUNTABLE_IMP_FIRST_COUNTABLE THEN
    MATCH_MP_TAC SECOND_COUNTABLE_PROD_TOPOLOGY THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY;
                 SECOND_COUNTABLE_IDELE_TOPOLOGY];
    X_GEN_TAC `p:thlf_adele^2^2#thlf_adele` THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN STRIP_TAC THEN
    THLF_CTX_TAC MATCH_MP_TAC THETA_LIFT_PAIRS_CLASS_FUNCTION THEN
    ASM_REWRITE_TAC[PAIR];
    REPEAT STRIP_TAC THEN
    THLF_CTX_TAC MATCH_MP_TAC THLF_PAIRS_FIXED_CONTINUOUS THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    THLF_CTX_TAC MATCH_MP_TAC THLF_PAIRS_BOUND THEN
    ASM_REWRITE_TAC[]]);;

let THLF_PAIRS_FST_OPEN = prove
 (`!(k:A ring) (m:A ring) U.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        open_in
         (subtopology
           (prod_topology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (idele_topology m))
           (theta_pairs (k,m))) U
        ==> open_in (general_linear_topology (adele_ring k) (adele_topology k))
                    (IMAGE FST U)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `U':thlf_adele^2^2#thlf_adele->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_INTER] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  REWRITE_TAC[THLF_IN_PAIRS] THEN
  MAP_EVERY X_GEN_TAC [`g0:thlf_adele^2^2`; `h0:thlf_adele`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`g0:thlf_adele^2^2`; `h0:thlf_adele`] o
    GEN_REWRITE_RULE I [OPEN_IN_PROD_TOPOLOGY_ALT]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`V1:thlf_adele^2^2->bool`; `V2:thlf_adele->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] IDELIC_NORM_OPEN_MAP) THEN
  ASM_REWRITE_TAC[open_map] THEN
  DISCH_THEN(MP_TAC o SPEC `V2:thlf_adele->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  EXISTS_TAC
   `{g:thlf_adele^2^2 |
      g IN topspace(general_linear_topology (adele_ring (k:A ring))
                                            (adele_topology k)) /\
      ring_matrix_det (adele_ring k) g IN
      IMAGE (idelic_norm (k,m:A ring) I) V2} INTER V1` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN
    ASM_SIMP_TAC[ETA_AX; CONTINUOUS_MAP_RING_MATRIX_DET_IDELE];
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_IMAGE] THEN
    EXISTS_TAC `h0:thlf_adele` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_IMAGE;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    X_GEN_TAC `g:thlf_adele^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h:thlf_adele`
        STRIP_ASSUME_TAC))
     ASSUME_TAC) THEN
    EXISTS_TAC `(g:thlf_adele^2^2),(h:thlf_adele)` THEN
    ASM_REWRITE_TAC[THLF_IN_PAIRS] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[IN_CROSS];
      FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET o check (fun th ->
        rand(concl th) = `V2:thlf_adele->bool`)) THEN
      ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM]]]);;

let THETA_LIFT_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean)
             (theta_lift (k,m) chi s mu d (act,ev) v0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THLF_DATUM) THEN
  THLF_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  THLF_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
  X_GEN_TAC `W:complex->bool` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
  REWRITE_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  X_GEN_TAC `g:thlf_adele^2^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group (adele_ring (k:A ring)))
     (general_linear_topology (adele_ring k) (adele_topology k):
      (thlf_adele^2^2)topology)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    ASM_SIMP_TAC[GSYM topological_ring; TOPOLOGICAL_RING_ADELE_RING];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?a h. ring_unit k a /\ ring_unit (adele_ring (m:A ring)) h /\
          ring_matrix_det (adele_ring (k:A ring)) (g:thlf_adele^2^2) =
          ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)`
  THENL
   [ALL_TAC;
    EXISTS_TAC
     `{x:thlf_adele^2^2 |
        x IN topspace(general_linear_topology (adele_ring (k:A ring))
                                              (adele_topology k)) /\
        ring_matrix_det (adele_ring k) x IN
        topspace(idele_topology k) DIFF
        {z | ?a h. ring_unit k a /\ ring_unit (adele_ring (m:A ring)) h /\
                   z = ring_mul (adele_ring k) (adele_map k a)
                                (idelic_norm (k,m) I h)}}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN
      ASM_SIMP_TAC[ETA_AX; CONTINUOUS_MAP_RING_MATRIX_DET_IDELE] THEN
      MATCH_MP_TAC OPEN_IN_DIFF THEN REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
      MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
      EXISTS_TAC `unit_group(adele_ring (k:A ring))` THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES;
                   SUBGROUP_OF_PRINCIPAL_IDELIC_NORMS;
                   OPEN_IN_PRINCIPAL_IDELIC_NORMS];
      ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_DIFF;
                   TOPSPACE_IDELE_TOPOLOGY];
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                   IN_DIFF; TOPSPACE_IDELE_TOPOLOGY] THEN
      X_GEN_TAC `x:thlf_adele^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      THLF_CTX_TAC (MP_TAC o SPECL [`v0:X`; `x:thlf_adele^2^2`])
        THLF_LIFT_OUTSIDE THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      THLF_CTX_TAC (MP_TAC o SPECL [`v0:X`; `g:thlf_adele^2^2`])
        THLF_LIFT_OUTSIDE THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:thlf_adele`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `tp = subtopology
          (prod_topology
            (general_linear_topology (adele_ring (k:A ring))
                                     (adele_topology k))
            (idele_topology (m:A ring)))
          (theta_pairs (k,m))` THEN
  ABBREV_TAC
   `ma:thlf_adele^2^2 =
    ring_matrix_map (adele_map (k:A ring))
     (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k))` THEN
  SUBGOAL_THEN
   `(ma:thlf_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    ring_matrix_det (adele_ring k) ma =
    ring_inv (adele_ring k) (adele_map k a)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ma" THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] THLF_DIAG_MAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (k:A ring)) (ma:thlf_adele^2^2) g,h) IN
    theta_pairs (k,m:A ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ma" THEN MATCH_MP_TAC THLF_DIAG_PAIR THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `{x:thlf_adele^2^2 |
      x IN topspace(general_linear_topology (adele_ring (k:A ring))
                                            (adele_topology k)) /\
      group_mul (general_linear_group (adele_ring k)) ma x IN
      IMAGE FST
       {p | p IN topspace tp /\
            theta_lift_pairs (k,m:A ring) chi s mu d (act,ev) (v0:X) p IN
            W}}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `general_linear_topology (adele_ring (k:A ring))
                  (adele_topology k):(thlf_adele^2^2)topology` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group (adele_ring (k:A ring)):
         (thlf_adele^2^2)group`;
        `general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):(thlf_adele^2^2)topology`;
        `ma:thlf_adele^2^2`]
       TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN
      SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      MATCH_MP_TAC THLF_PAIRS_FST_OPEN THEN
      EXISTS_TAC `m:A ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclidean:complex topology` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "tp" THEN REWRITE_TAC[ETA_AX] THEN
      THLF_CTX_TAC MATCH_MP_TAC THLF_LIFT_PAIRS_CONTINUOUS THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_IMAGE;
                    CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    EXISTS_TAC
     `ring_matrix_mul (adele_ring (k:A ring)) (ma:thlf_adele^2^2)
        (g:thlf_adele^2^2),(h:thlf_adele)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "tp" THEN
      ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; TOPSPACE_PROD_TOPOLOGY;
                      IN_CROSS; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM];
      THLF_CTX_TAC (MP_TAC o SPECL [`g:thlf_adele^2^2`; `a:A`; `h:thlf_adele`])
        THETA_LIFT_EQ_PAIRS THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[]]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                IN_IMAGE; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    X_GEN_TAC `x:thlf_adele^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    GEN_REWRITE_TAC LAND_CONV [EXISTS_PAIR_THM] THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g1:thlf_adele^2^2` (X_CHOOSE_THEN
     `h1:thlf_adele` (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `g1:thlf_adele^2^2`)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring (m:A ring)) h1 /\
      idelic_norm (k:A ring,m) I h1 =
      ring_matrix_det (adele_ring k)
       (ring_matrix_mul (adele_ring k) (ma:thlf_adele^2^2) x)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(ring_matrix_mul (adele_ring (k:A ring)) (ma:thlf_adele^2^2)
           (x:thlf_adele^2^2),(h1:thlf_adele)) IN topspace tp` THEN
      EXPAND_TAC "tp" THEN
      SIMP_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; THLF_IN_PAIRS];
      ALL_TAC] THEN
    THLF_CTX_TAC (MP_TAC o SPECL
     [`x:thlf_adele^2^2`; `a:A`; `h1:thlf_adele`]) THETA_LIFT_EQ_PAIRS THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_RINV_CANCEL THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[]]]);;

let THETA_LEVEL_LIFT_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean)
             (theta_level_lift (k,m) chi s mu d (act,ev) v0 R)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[theta_level_lift] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN CONJ_TAC THENL
   [UNDISCH_TAC `theta_unit_transversal (k:A ring,m:A ring) s0 R` THEN
    SIMP_TAC[theta_unit_transversal];
    ALL_TAC] THEN
  X_GEN_TAC `t:thlf_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `s0:(A->bool)->bool`;
                 `R:thlf_adele->bool`; `t:thlf_adele`]
    THLF_TRANSVERSAL_DIAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  THLF_CTX_TAC MP_TAC THETA_LIFT_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    ISPEC `\g:thlf_adele^2^2.
             group_mul (general_linear_group (adele_ring (k:A ring))) g
               (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                            (ring_1(adele_ring k)))` o
    MATCH_MP THLF_CONTINUOUS_MAP_COMPOSE) THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (adele_ring (k:A ring)):(thlf_adele^2^2)group`;
    `general_linear_topology (adele_ring (k:A ring))
      (adele_topology k):(thlf_adele^2^2)topology`;
    `ring_mat2 (t:thlf_adele) (ring_0(adele_ring (k:A ring)))
               (ring_0(adele_ring k)) (ring_1(adele_ring k))`]
   TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    ASM_SIMP_TAC[GSYM topological_ring; TOPOLOGICAL_RING_ADELE_RING];
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP]]);;

remove_type_abbrev "thlf_adele";;
the_interface := thetalift_saved_interface;;
