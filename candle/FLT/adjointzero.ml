(* ========================================================================= *)
(* The trace-zero adjoint module ad^0 and its invariants in rank 2 (for the  *)
(* real places of the Greenberg-Wiles count). For a module M,                *)
(* trace_zero_module r M is the submodule of End(M) = hom_module r (M,M) of  *)
(* the endomorphisms of trace 0. Over a field whose characteristic does not  *)
(* divide dim M it is stable under the conjugation action hom_module_action  *)
(* of a G-module M, by the Library's HOM_MODULE_TRACE_SPLITTING_FIELD, so it *)
(* is a G-module (GROUP_MODULE_TRACE_ZERO_MODULE) and, for a discrete M =    *)
(* k^n, a discrete G-module (DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE). The   *)
(* trace is a k-linear map onto k (MODULE_HOMOMORPHISM_MODULE_TRACE,         *)
(* MODULE_TRACE_IMAGE_FREE_MODULE), so dim ad^0 = n^2 - 1                    *)
(* (MODULE_DIMENSION_TRACE_ZERO_MODULE).                                     *)
(*                                                                           *)
(* In rank 2, with 2 invertible in k, the trace-zero endomorphisms commuting *)
(* with a non-scalar endomorphism a form the line spanned by 2a - tr(a)      *)
(* (TRACE_ZERO_COMMUTANT_2, MODULE_DIMENSION_TRACE_ZERO_COMMUTANT_2). The    *)
(* proof is in coordinates: entries of endomorphisms of k^2                  *)
(* (FREE_MODULE_ENDOMORPHISM_COORDINATE, HOM_MODULE_FREE_MODULE_EQ), and the *)
(* field computation COMMUTANT_TRACE_ZERO_2_ARITH. For a representation of a *)
(* group G = {1, c} with det rb(c) = -1, as for complex conjugation and an   *)
(* odd rb, rb(c) is not scalar (ODD_NONSCALAR_2), the invariants of ad^0 are *)
(* the trace-zero endomorphisms commuting with rb(c)                         *)
(* (GROUP_INVARIANTS_TRACE_ZERO_2), and so h^0(G, ad^0) = 1                  *)
(* (MODULE_DIMENSION_TRACE_ZERO_INVARIANTS_ODD). This is the -1 of each real *)
(* place in the Greenberg-Wiles count for ad^0 of an odd rb. For a finite    *)
(* group of unit order the higher continuous cohomology for the discrete     *)
(* topology vanishes                                                         *)
(* (MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_FINITE_UNIT), which gives   *)
(* h^1 = h^2 = 0 at the real places.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

needs "Library/representations.ml";;


needs "FLT/deformationdet.ml";;

needs "FLT/contdeformation.ml";;

(* ------------------------------------------------------------------------- *)
(* The trace-zero module. The trace is k-linear on End(M) for M with a       *)
(* finite basis (MODULE_HOMOMORPHISM_MODULE_TRACE, from MODULE_TRACE_ADD and *)
(* MODULE_TRACE_SMUL). By HOM_MODULE_TRACE_SPLITTING_FIELD the trace-zero    *)
(* endomorphisms form a G-stable submodule when the characteristic does not  *)
(* divide dim M (GROUP_SUBMODULE_TRACE_ZERO), so trace_zero_module is a      *)
(* G-module (GROUP_MODULE_TRACE_ZERO_MODULE). A G-stable submodule of a      *)
(* discrete G-module is discrete, since the stabilizers are those of M       *)
(* (DISCRETE_GROUP_MODULE_GROUP_SUBMODULE), so for discrete k^n the          *)
(* trace-zero module is discrete (DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE,   *)
(* with contdeformation.ml's DISCRETE_GROUP_MODULE_ADJOINT_FREE). The        *)
(* scalars c/n have trace c (MODULE_TRACE_IMAGE_FREE_MODULE), so             *)
(* rank-nullity for the trace gives dim ad^0 = n^2 - 1                       *)
(* (MODULE_DIMENSION_TRACE_ZERO_MODULE).                                     *)
(* ------------------------------------------------------------------------- *)

let DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE = prove
 (`!k G (top:H topology) (s:K->bool) (act:H->(K->A)->K->A).
        field k /\ topological_group G top /\ FINITE s /\
        ~(ring_char k divides CARD s) /\
        discrete_group_module k G top (free_module k s) act
        ==> discrete_group_module k G top
              (trace_zero_module k (free_module k s))
              (hom_module_action G (free_module k s) act act)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[trace_zero_module] THEN
  MATCH_MP_TAC DISCRETE_GROUP_MODULE_GROUP_SUBMODULE THEN CONJ_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_ADJOINT_FREE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_SUBMODULE_TRACE_ZERO THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module]) THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE;
      MODULE_DIMENSION_FREE_MODULE]]);;

(* Scalars are invariant under conjugation (HOM_MODULE_ACTION_SCALAR), and   *)
(* ad = scalars + ad^0 when the characteristic does not divide dim M         *)
(* (HOM_MODULE_TRACE_SPLITTING_FIELD), so g X g^-1 - X does not change when  *)
(* a scalar is added to X and B^1(G, ad^0) = B^1(G, ad)                      *)
(* (PRINCIPAL_CROSSED_HOMOMORPHISMS_TRACE_ZERO, with                         *)
(* ABELIAN_GROUP_DIV_LCANCEL).                                               *)
let PRINCIPAL_CROSSED_HOMOMORPHISMS_TRACE_ZERO = prove
 (`!k G (M:B group#(A->B->B)) (act:K->B->B).
        field k /\ group_module k G M act /\ finitely_generated_module k M /\
        ~(ring_char k divides module_dimension k M)
        ==> principal_crossed_homomorphisms G (trace_zero_module k M)
              (hom_module_action G M act act) =
            principal_crossed_homomorphisms G (hom_module k (M,M))
              (hom_module_action G M act act)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`;
                 `act:K->B->B`;
                 `{RESTRICTION (group_carrier V) ((e:A->B->B) c) | c |
                   c IN ring_carrier k}`;
                 `{f | f IN group_carrier(FST(hom_module (k:A ring)
                                    ((V:B group,e:A->B->B),(V,e)))) /\
                       module_trace k (V,e) f = ring_0 k}`]
    HOM_MODULE_TRACE_SPLITTING_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `t = {f | f IN group_carrier(FST(hom_module (k:A ring)
                                    ((V:B group,e:A->B->B),(V,e)))) /\
             module_trace k (V,e) f = ring_0 k}` THEN
  SUBGOAL_THEN
   `(t:(B->B)->bool) subgroup_of FST(hom_module (k:A ring)
                                     ((V:B group,e:A->B->B),(V,e)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP);
     ALL_TAC] THEN
  REWRITE_TAC[trace_zero_module] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[principal_crossed_homomorphisms; SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `X:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(X:B->B) IN group_setmul (FST(hom_module (k:A ring)
                                 ((V:B group,e:A->B->B),(V,e))))
                  {RESTRICTION (group_carrier V) ((e:A->B->B) c) | c |
                   c IN ring_carrier k} t`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`sg:B->B`; `X0:B->B`] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `c:A` THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `X0:B->B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `(V:B group,e:A->B->B)`; `act:K->B->B`; `act:K->B->B`]
    GROUP_MODULE_HOM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier V) ((e:A->B->B) c) IN
    group_carrier(FST(hom_module (k:A ring) ((V:B group,e),(V,e)))) /\
    (X0:B->B) IN group_carrier(FST(hom_module k ((V,e),(V,e))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
        MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP o check (fun th ->
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "RESTRICTION")) (concl th))) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `(X0:B->B) IN t` THEN
      UNDISCH_TAC `(t:(B->B)->bool) subgroup_of
                   FST(hom_module (k:A ring) ((V:B
                     group,e:A->B->B),(V,e)))` THEN
      SIMP_TAC[subgroup_of; SUBSET]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:K` THEN
  REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `V:B group`; `e:A->B->B`;
                 `act:K->B->B`; `g:K`; `c:A`] HOM_MODULE_ACTION_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM group_div] THEN
  MATCH_MP_TAC ABELIAN_GROUP_DIV_LCANCEL THEN ASM_SIMP_TAC[]);;

(* If every G-endomorphism of k^n is a scalar, an invariant X of ad^0        *)
(* commutes with every rb(g), so X = lam 1 and n lam = tr X = 0 force X = 0  *)
(* (GROUP_INVARIANTS_TRACE_ZERO_SCALAR).                                     *)
let GROUP_INVARIANTS_TRACE_ZERO_SCALAR = prove
 (`!(G:H group) n (k:K ring) rb.
        field k /\ ~(ring_char k divides n) /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        (!f. group_module_homomorphism k G
               (free_module k {i:num | i < n},free_module k {i | i < n})
               (rb,rb) f
             ==> ?lam. lam IN ring_carrier k /\
                       !y. y IN group_carrier(FST(free_module k {i | i < n}))
                           ==> f y = SND(free_module k {i | i < n}) lam y)
        ==> group_invariants G
              (trace_zero_module k (free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb) =
            {group_id(FST(trace_zero_module k (free_module k {i | i < n})))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`;
                 `free_module (k:K ring) {i:num | i < n}`;
                 `rb:H->(num->K)->num->K`] GROUP_SUBMODULE_TRACE_ZERO) THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
               FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  REWRITE_TAC[group_submodule] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
    ONCE_REWRITE_RULE[GSYM PAIR] o CONJUNCT1) THEN
  REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`;
                 `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`;
                 `rb:H->(num->K)->num->K`; `rb:H->(num->K)->num->K`]
    GROUP_MODULE_HOM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  ASM_SIMP_TAC[group_invariants; trace_zero_module; FST;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `X:(num->K)->num->K` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_ID] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [subgroup_of] o check (fun th ->
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "module_trace")) (concl th))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1(CONJUNCT2 th)]))
    THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\
          x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (X:(num->K)->num->K) ((rb:H->(num->K)->num->K) g x) =
              rb g (X x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `(rb:H->(num->K)->num->K) g x` o
      C MATCH_MP (ASSUME `(g:H) IN group_carrier G`) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
                                     "hom_module_action"
                                 with Failure _ -> false)) (concl th))) THEN
    REWRITE_TAC[hom_module_action; RESTRICTION; FST] THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`group_inv G g:H`; `g:H`; `x:num->K`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 3 &&
                       can (find_term ((=) `group_mul (G:H group)`))
                           (concl th))) THEN
    (ANTS_TAC THENL
      [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:(num->K)->num->K` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
                                 "group_module_homomorphism"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `lam = ring_0(k:K ring)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `module_trace k (free_module (k:K ring) {i:num | i < n})
                   (X:(num->K)->num->K) =
      ring_mul k lam (ring_of_num k n)`
    MP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `module_trace (k:K ring) (free_module k {i:num | i < n})
          (\x. SND(free_module k {i | i < n}) lam ((\x:num->K. x) x))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_TRACE_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; `{i:num | i < n}`]
        CARD_IMAGE_FREE_MODULE_BASIS) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL; HAS_SIZE; FINITE_NUMSEG_LT;
                   CARD_NUMSEG_LT] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`; `\x:num->K. x`;
        `lam:K`; `IMAGE (free_module_basis (k:K ring) {i:num | i < n})
                        {i:num | i < n}`] MODULE_TRACE_SMUL) THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_BASIS_FREE_MODULE;
                   MODULE_HOMOMORPHISM_ID; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                     `IMAGE (free_module_basis (k:K ring) {i:num | i < n})
                        {i:num | i < n}`] MODULE_TRACE_ID) THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_BASIS_FREE_MODULE;
                   FINITE_IMAGE; FINITE_NUMSEG_LT];
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0]];
    ALL_TAC] THEN
  REWRITE_TAC[HOM_MODULE_ID; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:num->K` THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < n})`;
                   `SND(free_module (k:K ring) {i:num | i < n})`]
      MODULE_0_SMUL) THEN
    ASM_SIMP_TAC[PAIR; MODULE_FREE_MODULE];
    ASM_SMT_TAC[IN_EXTENSIONAL; IN]]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates in rank n and in rank 2. An endomorphism h of k^s has h(x)_j  *)
(* = sum_i x_i h(e_i)_j (FREE_MODULE_ENDOMORPHISM_COORDINATE), and two       *)
(* elements of End(k^s) are equal iff their entries h(e_j)_i are             *)
(* (HOM_MODULE_FREE_MODULE_EQ). For s = {0,1} a sum over s has two terms     *)
(* (RING_SUM_LT_2), vectors are equal iff their two coordinates are          *)
(* (FREE_MODULE_2_EQ), the coordinates of basis vectors, scalar multiples    *)
(* and differences are explicit (FREE_MODULE_2_COORDINATES), and a           *)
(* non-scalar endomorphism has a nonzero off-diagonal entry or distinct      *)
(* diagonal entries (FREE_MODULE_2_NONSCALAR).                               *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_2_NONSCALAR = prove
 (`!(k:K ring) a.
        module_homomorphism k (free_module (k:K ring) {i:num | i <
          2},free_module k {i:num | i < 2}) a /\
        ~(?c. c IN ring_carrier k
          /\ !x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
          ==> (a:(num->K)->num->K) x = SND(free_module k {i:num | i < 2}) c x)
        ==> ~((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 1 =
          ring_0 k
          /\ (a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 0 =
          ring_0 k
          /\ (a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0 =
          (a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i j. i < 2 /\ j < 2
    ==> (a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} j) i IN
    ring_carrier k` ASSUME_TAC THENL [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FREE_MODULE_COORDINATE THEN EXISTS_TAC `{i:num | i < 2}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM]; ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    is_exists(rand(concl th)))) THEN
  REWRITE_TAC[] THEN
    EXISTS_TAC `(a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0`
    THEN CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE_EQ THEN
    EXISTS_TAC `free_module (k:K ring) {i:num | i < 2}` THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_SCALAR_GEN;
    ETA_AX] THEN
  CONJ_TAC THENL [MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`k:K ring`; lhs w;
    rhs w] FREE_MODULE_2_EQ)) THEN
  ANTS_TAC THENL [CONJ_TAC THENL
    [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM];
    MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
    `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM; ARITH]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `j = 0 \/ j = 1` MP_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[FREE_MODULE_2_COORDINATES; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The commutant in rank 2. If f has trace 0 and commutes with a, where a is *)
(* not scalar and 2 is a unit, then f = c (2a - tr(a)), coefficientwise      *)
(* (COMMUTANT_TRACE_ZERO_2_ARITH: divide by a00 - a11 if it is nonzero, and  *)
(* otherwise by 2 a01 or 2 a10). So the trace-zero commutant of a is the     *)
(* span of the nonzero 2a - tr(a) (TRACE_ZERO_COMMUTANT_2), a line           *)
(* (MODULE_DIMENSION_TRACE_ZERO_COMMUTANT_2, by vectorspaces.ml's            *)
(* MODULE_DIMENSION_SPAN_SING). The local tactic FREE_MODULE_ENTRY_RING_TAC  *)
(* proves ring identities between entries h(e_j)_i by abstracting them to    *)
(* variables for RING_RULE.                                                  *)
(* ------------------------------------------------------------------------- *)

let COMMUTANT_TRACE_ZERO_2_ARITH = prove
 (`!(k:K ring) a00 a01 a10 a11 f00 f01 f10 f11.
        field k /\ ~(ring_char k divides 2) /\
        a00 IN ring_carrier k /\ a01 IN ring_carrier k /\
        a10 IN ring_carrier k /\ a11 IN ring_carrier k /\
        f00 IN ring_carrier k /\ f01 IN ring_carrier k /\
        f10 IN ring_carrier k /\ f11 IN ring_carrier k /\
        ~(a10 = ring_0 k /\ a01 = ring_0 k /\ a00 = a11) /\
        ring_add k f00 f11 = ring_0 k /\
        ring_mul k f01 a10 = ring_mul k a01 f10 /\
        ring_add k (ring_mul k f00 a01) (ring_mul k f01 a11) =
        ring_add k (ring_mul k a00 f01) (ring_mul k a01 f11) /\
        ring_add k (ring_mul k f10 a00) (ring_mul k f11 a10) =
        ring_add k (ring_mul k a10 f00) (ring_mul k a11 f10)
        ==> ?c. c IN ring_carrier k /\
                f00 = ring_mul k c (ring_sub k a00 a11) /\
                f11 = ring_mul k c (ring_sub k a11 a00) /\
                f01 = ring_mul k c (ring_mul k (ring_of_num k 2) a01) /\
                f10 = ring_mul k c (ring_mul k (ring_of_num k 2) a10)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (k:K ring) (ring_of_num k 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:K. x IN ring_carrier k /\ ~(x = ring_0 k)
          ==> ring_inv k x IN ring_carrier k /\
              ring_mul k (ring_inv k x) x = ring_1 k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_INV; RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f11:K) = ring_neg k f00` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `ring_add k (f00:K) f11 = ring_0 k` THEN
    ASM_SIMP_TAC[RING_ADD_EQ_0; RING_NEG];
    ALL_TAC] THEN
  ASM_CASES_TAC `a00:K = a11` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      is_var(lhs(concl th)))) THEN
    SUBGOAL_THEN `(f00:K) = ring_0 k` SUBST_ALL_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k (ring_of_num k 2) (ring_mul k f00 a01):K = ring_0 k /\
        ring_mul k (ring_of_num k 2) (ring_mul k f00 a10):K = ring_0 k`
      MP_TAC THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL; RING_OF_NUM;
        RING_OF_NUM_EQ_0] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `a01:K = ring_0 k` THENL
     [SUBGOAL_THEN `~(a10:K = ring_0 k)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul k (ring_of_num k 2) a10:K`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; FIELD_MUL_EQ_0;
        RING_OF_NUM_EQ_0] THEN
      STRIP_TAC THEN
      EXISTS_TAC
       `ring_mul k f10 (ring_inv k (ring_mul k (ring_of_num k 2) a10)):K` THEN
      ASM_SIMP_TAC[RING_MUL] THEN REPEAT CONJ_TAC THEN RING_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul k (ring_of_num k 2) a01:K`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; FIELD_MUL_EQ_0;
        RING_OF_NUM_EQ_0] THEN
      STRIP_TAC THEN
      EXISTS_TAC
       `ring_mul k f01 (ring_inv k (ring_mul k (ring_of_num k 2) a01)):K` THEN
      ASM_SIMP_TAC[RING_MUL] THEN REPEAT CONJ_TAC THEN RING_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub k a00 a11:K`) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_mul k f00 (ring_inv k (ring_sub k a00 a11)):K` THEN
  ASM_SIMP_TAC[RING_MUL] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let FREE_MODULE_ENTRY_RING_TAC =
  fun (asl,w as g) ->
  let is_atom t = is_comb t &&
    (let h,args = strip_comb t in
     length args = 2 && is_var h && is_comb(hd args) &&
     (try fst(dest_const(fst(strip_comb(hd args)))) = "free_module_basis"
      with Failure _ -> false)) in
  let atoms = setify Term.(<=) (find_terms is_atom w) in
  let vs = map (fun t -> genvar(type_of t)) atoms in
  let w' = subst (zip vs atoms) w in
  let th = RING_RULE (list_mk_forall(vs,w')) in
  (MATCH_MP_TAC (ISPECL atoms th) THEN ASM_SIMP_TAC[ARITH]) g;;

let TRACE_ZERO_COMMUTANT_2 = prove
 (`!(k:K ring) a.
        field k /\ ~(ring_char k divides 2) /\
        module_homomorphism k
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) a /\
        ~(?c. c IN ring_carrier k /\
              !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                  ==> a x = SND(free_module k {i | i < 2}) c x)
        ==> ?f0. f0 IN group_carrier(FST(hom_module k
                         (free_module k {i | i < 2},
                          free_module k {i | i < 2}))) /\
                 ~(f0 = group_id(FST(hom_module k
                          (free_module k {i | i < 2},
                           free_module k {i | i < 2})))) /\
                 {f | f IN group_carrier(FST(hom_module k
                              (free_module k {i | i < 2},
                               free_module k {i | i < 2}))) /\
                      module_trace k (free_module k {i | i < 2}) f =
                      ring_0 k /\
                      !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                          ==> f(a x) = a(f x)} =
                 module_span k (hom_module k
                   (free_module k {i | i < 2},free_module k {i | i < 2}))
                   {f0}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
    `free_module (k:K ring) {i:num | i < 2}`] MODULE_HOM_MODULE) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i j. i < 2 /\ j < 2
    ==> (a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} j) i IN
    ring_carrier k` ASSUME_TAC THENL [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FREE_MODULE_COORDINATE THEN EXISTS_TAC `{i:num | i < 2}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
    `a:(num->K)->num->K`] FREE_MODULE_2_NONSCALAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
  SUBGOAL_THEN
    `module_trace k (free_module k {i:num | i < 2}) (a:(num->K)->num->K) =
    ring_add k ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0)
    ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1)
    1)` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`;
    `a:(num->K)->num->K`] FREE_MODULE_TRACE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; FIELD_NONTRIVIAL] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_LT_2 THEN
    ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  EXISTS_TAC
    `RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
    (\x. group_div (FST(free_module k {i:num | i < 2})) (SND(free_module k
    {i:num | i < 2}) (ring_of_num k 2) ((a:(num->K)->num->K) x))
    (SND(free_module k {i:num | i < 2}) (ring_add k ((a:(num->K)->num->K)
    (free_module_basis k {i:num | i < 2} 0) 0) ((a:(num->K)->num->K)
    (free_module_basis k {i:num | i < 2} 1) 1)) x))` THEN
  SUBGOAL_THEN
    `module_homomorphism k (free_module (k:K ring) {i:num | i < 2},free_module
    k {i:num | i < 2}) (\x. group_div (FST(free_module k {i:num | i < 2}))
    (SND(free_module k {i:num | i < 2}) (ring_of_num k 2) ((a:(num->K)->num->K)
    x)) (SND(free_module k {i:num | i < 2}) (ring_add k ((a:(num->K)->num->K)
    (free_module_basis k {i:num | i < 2} 0) 0) ((a:(num->K)->num->K)
    (free_module_basis k {i:num | i < 2} 1) 1)) x))` ASSUME_TAC THENL
    [MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE_DIV THEN CONJ_TAC THENL
    [MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
    `free_module (k:K ring) {i:num | i < 2}`;
    `free_module (k:K ring) {i:num | i < 2}`; `a:(num->K)->num->K`;
    `SND(free_module (k:K ring) {i:num | i < 2}) (ring_of_num k 2)`]
    MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; MODULE_FREE_MODULE;
    RING_OF_NUM; o_DEF]; REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN MATCH_MP_TAC RING_ADD THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN
    `(RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
    (\x. group_div (FST(free_module k {i:num | i < 2})) (SND(free_module k
    {i:num | i < 2}) (ring_of_num k 2) ((a:(num->K)->num->K) x))
    (SND(free_module k {i:num | i < 2}) (ring_add k ((a:(num->K)->num->K)
    (free_module_basis k {i:num | i < 2} 0) 0) ((a:(num->K)->num->K)
    (free_module_basis k {i:num | i < 2} 1) 1)) x))) IN
    group_carrier(FST(hom_module (k:K ring) (free_module k {i:num | i <
    2},free_module k {i:num | i < 2})))` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
    `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION_GEN; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i < 2 /\ j < 2
    ==> (RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i <
    2}))) (\x. group_div (FST(free_module k {i:num | i < 2})) (SND(free_module
    k {i:num | i < 2}) (ring_of_num k 2) ((a:(num->K)->num->K) x))
    (SND(free_module k {i:num | i < 2}) (ring_add k ((a:(num->K)->num->K)
    (free_module_basis k {i:num | i < 2} 0) 0) ((a:(num->K)->num->K)
    (free_module_basis k {i:num | i < 2} 1) 1)) x))) (free_module_basis k
    {i:num | i < 2} j) i = ring_sub k (ring_mul k (ring_of_num k 2)
    ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} j) i)) (ring_mul
    k (ring_add k ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0)
    0) ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 1)) (if i
    = j then ring_1 k else ring_0 k))` ASSUME_TAC THENL [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM;
    FREE_MODULE_2_COORDINATES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [W(fun (asl,w) -> MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`;
     lhand(rand w); rand(rand w)] HOM_MODULE_FREE_MODULE_EQ)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[HOM_MODULE_ID] THEN
      ASM_SIMP_TAC[RESTRICTION; FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM;
      FREE_MODULE_OPERATIONS] THEN
    DISCH_THEN(fun th -> MP_TAC(SPECL [`0`;`1`] th) THEN
      MP_TAC(SPECL [`1`;`0`] th) THEN MP_TAC(SPECL [`0`;`0`] th)) THEN
      REWRITE_TAC[ARITH] THEN
    SUBGOAL_THEN `!i j. i < 2 /\ j < 2
      ==> (a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} j) i IN
      ring_carrier
      k` (fun th -> MAP_EVERY (fun (i,j) -> ASSUME_TAC(REWRITE_RULE[ARITH]
      (SPECL [i;j] th))) [`0`,`0`;`0`,`1`;`1`,`0`;`1`,`1`]) THENL
      [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL_RID; RING_MUL;
      RING_OF_NUM; RING_ADD; FIELD_MUL_EQ_0; RING_OF_NUM_EQ_0] THEN
    REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
      `(a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0 =
      (a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1)
      1` ASSUME_TAC THENL
      [MATCH_MP_TAC(RING_RULE `!x y:K. x IN ring_carrier k
      /\ y IN ring_carrier k
      /\ ring_sub k (ring_mul k (ring_of_num k 2) x) (ring_add k x y) = ring_0
      k ==> x = y`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_conj(rand(concl th)))) THEN ASM_REWRITE_TAC[];
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
      `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module k
      {i:num | i < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module k
      {i:num | i < 2}))`;
      `RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
      (\x. group_div (FST(free_module k {i:num | i < 2})) (SND(free_module k
      {i:num | i < 2}) (ring_of_num k 2) ((a:(num->K)->num->K) x))
      (SND(free_module k {i:num | i < 2}) (ring_add k ((a:(num->K)->num->K)
      (free_module_basis k {i:num | i < 2} 0) 0) ((a:(num->K)->num->K)
      (free_module_basis k {i:num | i < 2} 1) 1)) x))`] MODULE_SPAN_SING)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `f:(num->K)->num->K` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN
        `module_homomorphism k (free_module (k:K ring) {i:num | i <
        2},free_module k {i:num | i < 2})
        (f:(num->K)->num->K)` ASSUME_TAC THENL
        [UNDISCH_TAC
        `f IN group_carrier(FST(hom_module (k:K ring) (free_module k {i:num | i
        < 2},free_module k {i:num | i < 2})))` THEN
        MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
        `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
        REWRITE_TAC[MODULE_FREE_MODULE] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `!i j. i < 2 /\ j < 2
        ==> (f:(num->K)->num->K) (free_module_basis k {i:num | i < 2} j) i IN
        ring_carrier k` ASSUME_TAC THENL [REPEAT STRIP_TAC THEN
        MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
        EXISTS_TAC `{i:num | i < 2}` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `f:(num->K)->num->K`)) THEN
        ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
        `ring_add k ((f:(num->K)->num->K) (free_module_basis k {i:num | i < 2}
        0) 0) ((f:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 1)
        = ring_0 k` ASSUME_TAC THENL
        [MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`;
        `f:(num->K)->num->K`] FREE_MODULE_TRACE) THEN
        ASM_SIMP_TAC[FINITE_NUMSEG_LT; FIELD_NONTRIVIAL] THEN
        MP_TAC(ISPECL [`k:K ring`;
        `\i. (f:(num->K)->num->K) (free_module_basis k {i:num | i < 2} i) i`]
        RING_SUM_LT_2) THEN ANTS_TAC THENL
        [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
        SIMP_TAC[EQ_SYM_EQ]; ALL_TAC] THEN
      SUBGOAL_THEN `!i j. i < 2 /\ j < 2
        ==> ring_add k (ring_mul k ((a:(num->K)->num->K) (free_module_basis k
        {i:num | i < 2} j) 0) ((f:(num->K)->num->K) (free_module_basis k {i:num
        | i < 2} 0) i)) (ring_mul k ((a:(num->K)->num->K) (free_module_basis k
        {i:num | i < 2} j) 1) ((f:(num->K)->num->K) (free_module_basis k {i:num
        | i < 2} 1) i)) = ring_add k (ring_mul k ((f:(num->K)->num->K)
        (free_module_basis k {i:num | i < 2} j) 0) ((a:(num->K)->num->K)
        (free_module_basis k {i:num | i < 2} 0) i)) (ring_mul k
        ((f:(num->K)->num->K) (free_module_basis k {i:num | i < 2} j) 1)
        ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1)
        i))` ASSUME_TAC THENL [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
        `(a:(num->K)->num->K) (free_module_basis (k:K ring) {i:num | i < 2} j)
        IN group_carrier(FST(free_module k {i:num | i < 2}))
        /\ (f:(num->K)->num->K) (free_module_basis (k:K ring) {i:num | i < 2}
        j) IN group_carrier(FST(free_module k {i:num | i < 2}))
        /\ (free_module_basis (k:K ring) {i:num | i < 2} j) IN
        group_carrier(FST(free_module k {i:num | i <
        2}))` STRIP_ASSUME_TAC THENL
        [MATCH_MP_TAC(TAUT `r /\ (r ==> p /\ q) ==> p /\ q /\ r`) THEN
        CONJ_TAC THENL
        [ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM];
        DISCH_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
        THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
        `(f:(num->K)->num->K) (a (free_module_basis (k:K ring) {i:num | i < 2}
        j)) i` THEN CONJ_TAC THENL
        [MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`; `f:(num->K)->num->K`;
        `(a:(num->K)->num->K) (free_module_basis (k:K ring) {i:num | i < 2}
        j)`; `i:num`] FREE_MODULE_ENDOMORPHISM_COORDINATE) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`k:K ring`;
        `\l. ring_mul k ((a:(num->K)->num->K) (free_module_basis k {i:num | i <
        2} j) l) ((f:(num->K)->num->K) (free_module_basis k {i:num | i < 2} l)
        i)`] RING_SUM_LT_2) THEN REWRITE_TAC[] THEN ANTS_TAC THENL
        [CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[ARITH]; DISCH_THEN ACCEPT_TAC]; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
        `(a:(num->K)->num->K) (f (free_module_basis (k:K ring) {i:num | i < 2}
        j)) i` THEN CONJ_TAC THENL
        [FIRST_X_ASSUM(MP_TAC o SPEC
        `free_module_basis (k:K ring) {i:num | i < 2} j` o check (fun th ->
        is_forall(concl th) && can (find_term (fun t -> is_comb t &&
        fst(strip_comb t) = `a:(num->K)->num->K` && length(snd(strip_comb t)) =
        1 && is_comb(hd(snd(strip_comb t))) && fst(strip_comb(hd(snd(strip_comb
        t)))) = `f:(num->K)->num->K`)) (concl th))) THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[]; MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`;
        `a:(num->K)->num->K`;
        `(f:(num->K)->num->K) (free_module_basis (k:K ring) {i:num | i < 2}
        j)`; `i:num`] FREE_MODULE_ENDOMORPHISM_COORDINATE) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`k:K ring`;
        `\l. ring_mul k ((f:(num->K)->num->K) (free_module_basis k {i:num | i <
        2} j) l) ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} l)
        i)`] RING_SUM_LT_2) THEN REWRITE_TAC[] THEN ANTS_TAC THENL
        [CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[ARITH]; DISCH_THEN ACCEPT_TAC]]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`;
        `(a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0`;
        `(a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 0`;
        `(a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 1`;
        `(a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 1`;
        `(f:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0`;
        `(f:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 0`;
        `(f:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 1`;
        `(f:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 1`]
        COMMUTANT_TRACE_ZERO_2_ARITH) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[ARITH] THEN REPEAT CONJ_TAC THENL
        [FIRST_ASSUM(MP_TAC o REWRITE_RULE[ARITH] o SPECL [`0`;`0`] o check
        (fun th -> is_forall(concl th) && length(fst(strip_forall(concl th))) =
        2 && is_eq(snd(dest_imp(snd(strip_forall(concl th))))) && can
        (find_term ((=) `ring_add:(K)ring->K->K->K`))
        (lhs(snd(dest_imp(snd(strip_forall(concl th)))))))) THEN
        MATCH_MP_TAC(RING_RULE
        `!(k:K ring) A00 A10 A01 F00 F10 F01. ring_add k (ring_mul k A00 F00)
        (ring_mul k A10 F01) = ring_add k (ring_mul k F00 A00) (ring_mul k F10
        A01) ==> ring_mul k F01 A10 = ring_mul k A01 F10`) THEN
        ASM_SIMP_TAC[ARITH];
        FIRST_ASSUM(MP_TAC o REWRITE_RULE[ARITH] o SPECL [`0`;`1`] o check (fun
        th -> is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
        is_eq(snd(dest_imp(snd(strip_forall(concl th))))) && can (find_term
        ((=) `ring_add:(K)ring->K->K->K`))
        (lhs(snd(dest_imp(snd(strip_forall(concl th)))))))) THEN
        MATCH_MP_TAC(RING_RULE
        `!(k:K ring) A00 A01 A11 F00 F01 F11. ring_add k (ring_mul k A01 F00)
        (ring_mul k A11 F01) = ring_add k (ring_mul k F01 A00) (ring_mul k F11
        A01) ==> ring_add k (ring_mul k F00 A01) (ring_mul k F01 A11) =
        ring_add k (ring_mul k A00 F01) (ring_mul k A01 F11)`) THEN
        ASM_SIMP_TAC[ARITH];
        FIRST_ASSUM(MP_TAC o REWRITE_RULE[ARITH] o SPECL [`1`;`0`] o check (fun
        th -> is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
        is_eq(snd(dest_imp(snd(strip_forall(concl th))))) && can (find_term
        ((=) `ring_add:(K)ring->K->K->K`))
        (lhs(snd(dest_imp(snd(strip_forall(concl th)))))))) THEN
        MATCH_MP_TAC(RING_RULE
        `!(k:K ring) A00 A10 A11 F00 F10 F11. ring_add k (ring_mul k A00 F10)
        (ring_mul k A10 F11) = ring_add k (ring_mul k F00 A10) (ring_mul k F10
        A11) ==> ring_add k (ring_mul k F10 A00) (ring_mul k F11 A10) =
        ring_add k (ring_mul k A10 F00) (ring_mul k A11 F10)`) THEN
        ASM_SIMP_TAC[ARITH]]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `c:K` THEN CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `(SND(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module
        k {i:num | i < 2})) c (RESTRICTION (group_carrier(FST(free_module (k:K
        ring) {i:num | i < 2}))) (\x. group_div (FST(free_module k {i:num | i <
        2})) (SND(free_module k {i:num | i < 2}) (ring_of_num k 2)
        ((a:(num->K)->num->K) x)) (SND(free_module k {i:num | i < 2}) (ring_add
        k ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0)
        ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 1)) x))))
        IN group_carrier(FST(hom_module (k:K ring) (free_module k {i:num | i <
        2},free_module k {i:num | i < 2})))` ASSUME_TAC THENL
        [MP_TAC(ISPECL [`k:K ring`;
        `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module k
        {i:num | i < 2}))`;
        `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module k
        {i:num | i < 2}))`] MODULE_SMUL) THEN REWRITE_TAC[PAIR] THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN MATCH_MP_TAC] THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      W(fun (asl,w) -> MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`; lhs w;
        rhs w] HOM_MODULE_FREE_MODULE_EQ)) THEN
      ANTS_TAC THENL [CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
        `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
        REWRITE_TAC[MODULE_FREE_MODULE] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))])
        THEN ASM_SIMP_TAC[RESTRICTION; FREE_MODULE_BASIS_IN_FREE_MODULE;
        IN_ELIM_THM; FREE_MODULE_2_COORDINATES] THEN
      SUBGOAL_THEN `(i = 0 \/ i = 1) /\ (j = 0 \/ j = 1)` MP_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[ARITH] THEN FREE_MODULE_ENTRY_RING_TAC;
      DISCH_THEN(X_CHOOSE_THEN `c:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
        THEN
      SUBGOAL_THEN
        `(SND(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module
        k {i:num | i < 2})) c (RESTRICTION (group_carrier(FST(free_module (k:K
        ring) {i:num | i < 2}))) (\x. group_div (FST(free_module k {i:num | i <
        2})) (SND(free_module k {i:num | i < 2}) (ring_of_num k 2)
        ((a:(num->K)->num->K) x)) (SND(free_module k {i:num | i < 2}) (ring_add
        k ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0)
        ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 1)) x))))
        IN group_carrier(FST(hom_module (k:K ring) (free_module k {i:num | i <
        2},free_module k {i:num | i < 2})))` ASSUME_TAC THENL
        [MP_TAC(ISPECL [`k:K ring`;
        `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module k
        {i:num | i < 2}))`;
        `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module k
        {i:num | i < 2}))`] MODULE_SMUL) THEN REWRITE_TAC[PAIR] THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN MATCH_MP_TAC] THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `module_homomorphism k (free_module (k:K ring) {i:num | i <
        2},free_module k {i:num | i < 2}) (SND(hom_module (k:K ring)
        (free_module k {i:num | i < 2},free_module k {i:num | i < 2})) c
        (RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i <
        2}))) (\x. group_div (FST(free_module k {i:num | i < 2}))
        (SND(free_module k {i:num | i < 2}) (ring_of_num k 2)
        ((a:(num->K)->num->K) x)) (SND(free_module k {i:num | i < 2}) (ring_add
        k ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0)
        ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 1))
        x))))` ASSUME_TAC THENL
        [UNDISCH_TAC
        `(SND(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module
        k {i:num | i < 2})) c (RESTRICTION (group_carrier(FST(free_module (k:K
        ring) {i:num | i < 2}))) (\x. group_div (FST(free_module k {i:num | i <
        2})) (SND(free_module k {i:num | i < 2}) (ring_of_num k 2)
        ((a:(num->K)->num->K) x)) (SND(free_module k {i:num | i < 2}) (ring_add
        k ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 0) 0)
        ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} 1) 1)) x))))
        IN group_carrier(FST(hom_module (k:K ring) (free_module k {i:num | i <
        2},free_module k {i:num | i < 2})))` THEN
        MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
        `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
        REWRITE_TAC[MODULE_FREE_MODULE] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `!i j. i < 2 /\ j < 2
        ==> (SND(hom_module (k:K ring) (free_module k {i:num | i <
        2},free_module k {i:num | i < 2})) c (RESTRICTION
        (group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))) (\x.
        group_div (FST(free_module k {i:num | i < 2})) (SND(free_module k
        {i:num | i < 2}) (ring_of_num k 2) ((a:(num->K)->num->K) x))
        (SND(free_module k {i:num | i < 2}) (ring_add k ((a:(num->K)->num->K)
        (free_module_basis k {i:num | i < 2} 0) 0) ((a:(num->K)->num->K)
        (free_module_basis k {i:num | i < 2} 1) 1)) x)))) (free_module_basis k
        {i:num | i < 2} j) i = ring_mul k c (ring_sub k (ring_mul k
        (ring_of_num k 2) ((a:(num->K)->num->K) (free_module_basis k {i:num | i
        < 2} j) i)) (ring_mul k (ring_add k ((a:(num->K)->num->K)
        (free_module_basis k {i:num | i < 2} 0) 0) ((a:(num->K)->num->K)
        (free_module_basis k {i:num | i < 2} 1) 1)) (if i = j then ring_1 k
        else ring_0 k)))` ASSUME_TAC THENL [REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
        `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
        REWRITE_TAC[MODULE_FREE_MODULE] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))])
        THEN ASM_SIMP_TAC[RESTRICTION; FREE_MODULE_BASIS_IN_FREE_MODULE;
        IN_ELIM_THM; FREE_MODULE_2_COORDINATES]; ALL_TAC] THEN
      SUBGOAL_THEN `!i j. i < 2 /\ j < 2
        ==> (a:(num->K)->num->K) (free_module_basis k {i:num | i < 2} j) i IN
        ring_carrier
        k` (fun th -> MAP_EVERY (fun (i,j) -> ASSUME_TAC(REWRITE_RULE[ARITH]
        (SPECL [i;j] th))) [`0`,`0`;`0`,`1`;`1`,`0`;`1`,`1`]) THENL
        [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; W(fun (asl,w) -> MP_TAC(ISPECL [`k:K ring`;
        `{i:num | i < 2}`; rand(lhs w)] FREE_MODULE_TRACE)) THEN
        ASM_SIMP_TAC[FINITE_NUMSEG_LT; FIELD_NONTRIVIAL] THEN
        DISCH_THEN SUBST1_TAC THEN
        W(fun (asl,w) -> MP_TAC(ISPECL [`k:K ring`;
        rand(lhs w)] RING_SUM_LT_2)) THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[ARITH] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN
        RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC THEN
        FREE_MODULE_ENTRY_RING_TAC]; X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
        `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
        REWRITE_TAC[MODULE_FREE_MODULE] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))])
        THEN SUBGOAL_THEN
        `(a:(num->K)->num->K) x IN group_carrier(FST(free_module k {i:num | i <
        2})) /\ (ring_add k ((a:(num->K)->num->K) (free_module_basis k {i:num |
        i < 2} 0) 0) ((a:(num->K)->num->K) (free_module_basis k {i:num | i < 2}
        1) 1)) IN ring_carrier k` STRIP_ASSUME_TAC THENL [CONJ_TAC THENL
        [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `a:(num->K)->num->K`)) THEN
        ASM_REWRITE_TAC[]; MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
        SUBGOAL_THEN `(!c y. c IN ring_carrier k
        /\ y IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> (a:(num->K)->num->K) (SND(free_module k {i:num | i < 2}) c y) =
        SND(free_module k {i:num | i < 2}) c (a y))
        /\ (!u v. u IN group_carrier(FST(free_module k {i:num | i < 2}))
        /\ v IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> (a:(num->K)->num->K) (group_div (FST(free_module k {i:num | i <
        2})) u v) = group_div (FST(free_module k {i:num | i < 2})) (a u) (a v))
        /\ (!c y. c IN ring_carrier k
        /\ y IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> SND(free_module k {i:num | i < 2}) c y IN
        group_carrier(FST(free_module k {i:num | i < 2})))
        /\ (!u v. u IN group_carrier(FST(free_module k {i:num | i < 2}))
        /\ v IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> group_div (FST(free_module k {i:num | i < 2})) u v IN
        group_carrier(FST(free_module k {i:num | i <
        2})))` STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THENL
        [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
        `FST(free_module (k:K ring) {i:num | i < 2})`;
        `SND(free_module (k:K ring) {i:num | i < 2})`;
        `FST(free_module (k:K ring) {i:num | i < 2})`;
        `SND(free_module (k:K ring) {i:num | i < 2})`;
        `a:(num->K)->num->K`] MODULE_HOMOMORPHISM_SMUL)) THEN
        FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC GROUP_HOMOMORPHISM_DIV THEN
        MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
        `FST(free_module (k:K ring) {i:num | i < 2})`;
        `SND(free_module (k:K ring) {i:num | i < 2})`;
        `FST(free_module (k:K ring) {i:num | i < 2})`;
        `SND(free_module (k:K ring) {i:num | i < 2})`;
        `a:(num->K)->num->K`] MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
        `FST(free_module (k:K ring) {i:num | i < 2})`;
        `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_SMUL)) THEN
        REWRITE_TAC[MODULE_FREE_MODULE]; REWRITE_TAC[GROUP_DIV]]; ALL_TAC] THEN
        ASM_SIMP_TAC[RESTRICTION; RING_OF_NUM]]]]);;

let MODULE_DIMENSION_TRACE_ZERO_COMMUTANT_2 = prove
 (`!(k:K ring) a.
        field k /\ ~(ring_char k divides 2) /\
        module_homomorphism k
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) a /\
        ~(?c. c IN ring_carrier k /\
              !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                  ==> a x = SND(free_module k {i | i < 2}) c x)
        ==> finitely_generated_module k
              (subgroup_generated
                 (FST(hom_module k (free_module k {i | i < 2},
                                    free_module k {i | i < 2})))
                 {f | f IN group_carrier(FST(hom_module k
                              (free_module k {i | i < 2},
                               free_module k {i | i < 2}))) /\
                      module_trace k (free_module k {i | i < 2}) f =
                      ring_0 k /\
                      !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                          ==> f(a x) = a(f x)},
               SND(hom_module k (free_module k {i | i < 2},
                                 free_module k {i | i < 2}))) /\
            module_dimension k
              (subgroup_generated
                 (FST(hom_module k (free_module k {i | i < 2},
                                    free_module k {i | i < 2})))
                 {f | f IN group_carrier(FST(hom_module k
                              (free_module k {i | i < 2},
                               free_module k {i | i < 2}))) /\
                      module_trace k (free_module k {i | i < 2}) f =
                      ring_0 k /\
                      !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                          ==> f(a x) = a(f x)},
               SND(hom_module k (free_module k {i | i < 2},
                                 free_module k {i | i < 2}))) = 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `f0:(num->K)->num->K` STRIP_ASSUME_TAC o
    MATCH_MP TRACE_ZERO_COMMUTANT_2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                 `free_module (k:K ring) {i:num | i < 2}`] MODULE_HOM_MODULE)
                   THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`;
      `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i:num | i < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i:num | i < 2}))`;
      `module_span (k:K ring)
         (hom_module k (free_module k {i:num | i < 2},
                        free_module k {i:num | i < 2})) {f0}`]
     FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED)) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `{f0:(num->K)->num->K}` THEN
    REWRITE_TAC[FINITE_SING; PAIR] THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`;
      `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i:num | i < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i:num | i < 2}))`;
      `{f0:(num->K)->num->K}`] MODULE_SPAN_SUPERSET)) THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`;
      `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i:num | i < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                  free_module k {i:num | i < 2}))`;
      `f0:(num->K)->num->K`] MODULE_DIMENSION_SPAN_SING)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Odd representations. For G = {1, c}, rb(c)^2 = 1, so if rb(c) were a      *)
(* scalar lam then lam^2 = 1 and det rb(c) = lam^2 = 1; with det rb(c) = -1  *)
(* and 2 invertible this is impossible (ODD_NONSCALAR_2). The invariants of  *)
(* ad^0 are the trace-zero endomorphisms commuting with rb(c)                *)
(* (GROUP_INVARIANTS_TRACE_ZERO_2), so h^0(G, ad^0) = dim H^0_cont(G, ad^0)  *)
(* = 1, by GROUP_CONTINUOUS_COHOMOLOGY_0                                     *)
(* (MODULE_DIMENSION_TRACE_ZERO_INVARIANTS_ODD). No topology is needed: H^0  *)
(* is the module of invariants.                                              *)
(* ------------------------------------------------------------------------- *)

let ODD_NONSCALAR_2 = prove
 (`!(G:H group) (k:K ring) rb c.
        field k /\ ~(ring_char k divides 2) /\
        group_module k G (free_module k {i:num | i < 2}) rb /\
        c IN group_carrier G /\
        (!g. g IN group_carrier G ==> g = group_id G \/ g = c) /\
        module_det k (free_module k {i | i < 2}) (rb c) = ring_neg k (ring_1 k)
        ==> ~(?lam. lam IN ring_carrier k /\
                    !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                        ==> rb c x = SND(free_module k {i | i < 2}) lam x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:K` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (free_module k {i:num | i < 2},free_module k {i | i < 2})
      ((rb:H->(num->K)->num->K) c)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_module k (G:H group) (free_module k {i:num | i < 2})
        (rb:H->(num->K)->num->K)` THEN
    REWRITE_TAC[group_module] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G c c:H = group_id G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `group_mul G c c:H` o check (fun th ->
      is_forall(concl th) &&
      is_disj(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:H group`; `c:H`; `c:H`; `group_id G:H`]
      GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
        ==> (rb:H->(num->K)->num->K) c (rb c x) = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`c:H`; `c:H`; `x:num->K`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 3 &&
                       can (find_term ((=) `group_mul (G:H group)`))
                           (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k lam (ring_mul k lam (ring_1 k)):K = ring_1 k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `free_module_basis k {i:num | i < 2} 0 IN
      group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
    ASSUME_TAC THENL
     [SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM; ARITH];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `free_module_basis (k:K ring) {i:num | i < 2} 0`
      o check (fun th -> is_forall(concl th) &&
                         can (find_term ((=) `(rb:H->(num->K)->num->K) c`))
                             (lhs(snd(dest_imp(snd(dest_forall(concl th))))))
                         && is_comb(rand(lhs(snd(dest_imp(snd(dest_forall
                              (concl th))))))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `0`) THEN
    SUBGOAL_THEN
     `(rb:H->(num->K)->num->K) c (rb c (free_module_basis (k:K ring) {i:num | i
       < 2} 0)) =
      SND(free_module (k:K ring) {i:num | i < 2}) lam (SND(free_module (k:K
        ring) {i:num | i < 2}) lam (free_module_basis (k:K ring) {i:num | i <
        2} 0))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(rb:H->(num->K)->num->K) c (SND(free_module (k:K ring) {i:num | i < 2})
       lam (free_module_basis (k:K ring) {i:num | i < 2} 0))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`k:K ring`;
          `FST(free_module (k:K ring) {i:num | i < 2})`;
          `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_SMUL) THEN
        REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[FREE_MODULE_2_COORDINATES; ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < 2 /\ j < 2
          ==> (rb:H->(num->K)->num->K) c (free_module_basis k {i:num | i < 2}
            i) j =
              ring_mul k lam (if j = i then ring_1 k else ring_0 k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(rb:H->(num->K)->num->K) c (free_module_basis k {i:num | i < 2} i) =
      SND(free_module (k:K ring) {i:num | i < 2}) lam (free_module_basis k
        {i:num | i < 2} i)`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM];
      ASM_SIMP_TAC[FREE_MODULE_2_COORDINATES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`; `(rb:H->(num->K)->num->K) c`]
    MODULE_DET_FREE_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`;
                 `\i j. (rb:H->(num->K)->num->K) c
                          (free_module_basis k {i:num | i < 2} i) j`]
    RING_DET_DIAGONAL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_product k {i:num | i < 2}
      (\i. (rb:H->(num->K)->num->K) c
             (free_module_basis k {i:num | i < 2} i) i) =
    ring_mul k lam lam`
  (fun th -> REWRITE_TAC[th]) THENL
   [TRANS_TAC EQ_TRANS `ring_product k {i:num | i < 2} (\i. lam:K)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_MUL_RID];
      ASM_SIMP_TAC[RING_PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
                   RING_POW_2]];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_mul k lam (ring_mul k lam (ring_1 k)):K = ring_1 k` THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ring_char (k:K ring) divides 2)` THEN
  REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_neg k (ring_1 k) = ring_1 k
     ==> ring_of_num (k:K ring) 2 = ring_0 k`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a G-module M and g in G, the trace-zero endomorphisms of M fixed by g *)
(* under the conjugation action hom_module_action are exactly those          *)
(* commuting with the action of g (TRACE_ZERO_FIXED_EQ_COMMUTANT).           *)
(* ------------------------------------------------------------------------- *)

let GROUP_INVARIANTS_TRACE_ZERO_2 = prove
 (`!(G:H group) (k:K ring) rb c.
        field k /\ ~(ring_char k divides 2) /\
        group_module k G (free_module k {i:num | i < 2}) rb /\
        c IN group_carrier G /\
        (!g. g IN group_carrier G ==> g = group_id G \/ g = c)
        ==> group_invariants G (trace_zero_module k (free_module k {i | i <
          2}))
              (hom_module_action G (free_module k {i | i < 2}) rb rb) =
            {f | f IN group_carrier(FST(hom_module k
                         (free_module k {i | i < 2},
                          free_module k {i | i < 2}))) /\
                 module_trace k (free_module k {i | i < 2}) f = ring_0 k /\
                 !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                     ==> f(rb c x) = rb c (f x)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`;
                 `free_module (k:K ring) {i:num | i < 2}`;
                 `rb:H->(num->K)->num->K`] GROUP_SUBMODULE_TRACE_ZERO) THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
               FINITE_NUMSEG_LT; CARD_NUMSEG_LT; FIELD_NONTRIVIAL] THEN
  REWRITE_TAC[group_submodule] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
    ONCE_REWRITE_RULE[GSYM PAIR] o CONJUNCT1) THEN
  REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[group_invariants; trace_zero_module; FST;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                 `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
        ==> (rb:H->(num->K)->num->K) (group_inv G c) (rb c x) = x /\
            rb c (rb (group_inv G c) x) = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`group_inv G c:H`; `c:H`; `x:num->K`] o
        check (fun th -> length(fst(strip_forall(concl th))) = 3 &&
                         can (find_term ((=) `group_mul (G:H group)`))
                             (concl th)));
      FIRST_ASSUM(MP_TAC o SPECL [`c:H`; `group_inv G c:H`; `x:num->K`] o
        check (fun th -> length(fst(strip_forall(concl th))) = 3 &&
                         can (find_term ((=) `group_mul (G:H group)`))
                             (concl th)))] THEN
    (ANTS_TAC THENL
      [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_MUL_RINV];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `f:(num->K)->num->K` THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
        ==> (f:(num->K)->num->K) x IN group_carrier(FST(free_module k {i | i <
          2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER);
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:H` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
                                   "hom_module_action"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `(rb:H->(num->K)->num->K) c x`) THEN
    REWRITE_TAC[hom_module_action; RESTRICTION] THEN ASM_SIMP_TAC[FST] THEN
    SIMP_TAC[EQ_SYM_EQ];
    DISCH_TAC THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    REWRITE_TAC[hom_module_action; FUN_EQ_THM; RESTRICTION; FST] THEN
    X_GEN_TAC `x:num->K` THEN COND_CASES_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[]] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o C MATCH_MP (ASSUME
      `(g:H) IN group_carrier G`) o check (fun th ->
        is_forall(concl th) &&
        is_disj(snd(dest_imp(snd(dest_forall(concl th))))))) THENL
     [ASM_SIMP_TAC[GROUP_INV_ID];
      FIRST_X_ASSUM(MP_TAC o SPEC `(rb:H->(num->K)->num->K) (group_inv G c) x`
        o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `(rb:H->(num->K)->num->K) c`)) (concl th) &&
          can (find_term ((=) `f:(num->K)->num->K`)) (concl th))) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[]]]);;

let MODULE_DIMENSION_TRACE_ZERO_INVARIANTS_ODD = prove
 (`!(G:H group) (top:H topology) (k:K ring) rb c.
        field k /\ ~(ring_char k divides 2) /\
        group_module k G (free_module k {i:num | i < 2}) rb /\
        c IN group_carrier G /\
        (!g. g IN group_carrier G ==> g = group_id G \/ g = c) /\
        module_det k (free_module k {i | i < 2}) (rb c) = ring_neg k (ring_1 k)
        ==> finitely_generated_module k
              (group_continuous_cohomology G top
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (hom_module_action G (free_module k {i | i < 2}) rb rb) 0) /\
            module_dimension k
              (group_continuous_cohomology G top
                 (trace_zero_module k (free_module k {i | i < 2}))
                 (hom_module_action G (free_module k {i | i < 2}) rb rb) 0) =
                   1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`;
    `free_module (k:K ring) {i:num | i < 2}`;
    `rb:H->(num->K)->num->K`] GROUP_MODULE_TRACE_ZERO_MODULE) THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
    FINITE_NUMSEG_LT; CARD_NUMSEG_LT; FIELD_NONTRIVIAL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`; `top:H topology`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
    `hom_module_action (G:H group) (free_module (k:K ring) {i:num | i < 2})
    (rb:H->(num->K)->num->K) rb`] GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun e -> MP_TAC(ISPECL [`k:K ring`;
    `G:H group`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
    `hom_module_action (G:H group) (free_module (k:K ring) {i:num | i < 2})
    (rb:H->(num->K)->num->K) rb`; `0`] MODULE_GROUP_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[GSYM e] THEN DISCH_TAC) ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
    `hom_module_action (G:H group) (free_module (k:K ring) {i:num | i < 2})
    (rb:H->(num->K)->num->K) rb`] SUBMODULE_GROUP_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `module k (subgroup_generated (FST(trace_zero_module (k:K ring)
    (free_module k {i:num | i < 2}))) (group_invariants G (trace_zero_module
    (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action (G:H group)
    (free_module (k:K ring) {i:num | i < 2}) (rb:H->(num->K)->num->K) rb)),
    SND(trace_zero_module (k:K ring) (free_module k {i:num | i <
    2})))` ASSUME_TAC THENL
    [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
    `FST(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`;
    `SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`]
    MODULE_SUBMODULE)) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `k:K ring`; `rb:H->(num->K)->num->K`;
    `c:H`] GROUP_INVARIANTS_TRACE_ZERO_2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN
    `subgroup_generated (FST(trace_zero_module (k:K ring) (free_module k {i:num
    | i < 2}))) ({f | f IN group_carrier(FST(hom_module (k:K ring) (free_module
    k {i:num | i < 2},free_module k {i:num | i < 2})))
    /\ module_trace k (free_module k {i:num | i < 2}) f = ring_0 k
    /\ !x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
    ==> f((rb:H->(num->K)->num->K) c x) = rb c (f x)}) = subgroup_generated
    (FST(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module k
    {i:num | i < 2}))) ({f | f IN group_carrier(FST(hom_module (k:K ring)
    (free_module k {i:num | i < 2},free_module k {i:num | i < 2})))
    /\ module_trace k (free_module k {i:num | i < 2}) f = ring_0 k
    /\ !x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
    ==> f((rb:H->(num->K)->num->K) c x) = rb c (f x)})
    /\ SND(trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) =
    SND(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module k
    {i:num | i < 2}))` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
    [REWRITE_TAC[trace_zero_module] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
    `(rb:H->(num->K)->num->K) c`] MODULE_DIMENSION_TRACE_ZERO_COMMUTANT_2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [UNDISCH_TAC
    `group_module k (G:H group) (free_module (k:K ring) {i:num | i < 2})
    (rb:H->(num->K)->num->K)` THEN REWRITE_TAC[group_module] THEN
    ASM_SMT_TAC[]; MATCH_MP_TAC ODD_NONSCALAR_2 THEN
    EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[]]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
    `(subgroup_generated (FST(hom_module (k:K ring) (free_module k {i:num | i <
    2},free_module k {i:num | i < 2}))) ({f | f IN group_carrier(FST(hom_module
    (k:K ring) (free_module k {i:num | i < 2},free_module k {i:num | i < 2})))
    /\ module_trace k (free_module k {i:num | i < 2}) f = ring_0 k
    /\ !x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
    ==> f((rb:H->(num->K)->num->K) c x) = rb c (f x)}),
    SND(hom_module (k:K ring) (free_module k {i:num | i < 2},free_module k
    {i:num | i < 2})))`;
    `group_continuous_cohomology G (top:H topology) (trace_zero_module (k:K
    ring) (free_module k {i:num | i < 2})) (hom_module_action (G:H group)
    (free_module (k:K ring) {i:num | i < 2}) (rb:H->(num->K)->num->K) rb)
    0`] MODULE_DIMENSION_ISOMORPHIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN ASM_REWRITE_TAC[]; STRIP_TAC THEN
    ASM_REWRITE_TAC[]]);;

