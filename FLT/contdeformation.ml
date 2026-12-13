(* ========================================================================= *)
(* Continuous deformations of a residual representation of a profinite group *)
(* (Mazur, Deformation theory of Galois representations, in                  *)
(* Cornell-Silverman-Stevens, ch. VIII, sections 1 and 19-21; Gouvea, Galois *)
(* deformations, Park City lectures, Lecture 3, Theorem 3.3 and Lemmas       *)
(* 3.4-3.9, pp. 273-275, and Lecture 4). Let G be a topological group,       *)
(* usually profinite, and rho-bar a residual representation, a G-module      *)
(* structure rb on V = free_module k {i | i < n}; it is continuous when V is *)
(* a discrete G-module. The adjoint module ad rho-bar = hom_module k (V,V)   *)
(* with hom_module_action is then discrete                                   *)
(* (DISCRETE_GROUP_MODULE_ADJOINT_FREE). A lift of rho-bar                   *)
(* (deformation_lift) is continuous when the module it defines is discrete   *)
(* (continuous_deformation_lift); strict equivalence preserves continuity    *)
(* (CONTINUOUS_DEFORMATION_LIFT_STRICTLY_EQUIVALENT), so the classes of      *)
(* continuous lifts form a subset D_cont(a) of D(a)                          *)
(* (continuous_deformations, CONTINUOUS_DEFORMATIONS_SUBSET). The tangent    *)
(* lift of a crossed homomorphism c is continuous iff c is                   *)
(* (CONTINUOUS_TANGENT_LIFT), so D_cont(k[eps]) consists of the classes of   *)
(* tangent lifts of continuous crossed homomorphisms, equal iff these are    *)
(* cohomologous (CONTINUOUS_DEFORMATIONS_DUAL_NUMBERS_CROSSED), and for G    *)
(* profinite it is in bijection with H^1_cont(G,ad rho-bar)                  *)
(* (CONTINUOUS_DEFORMATIONS_DUAL_NUMBERS), mirroring                         *)
(* DEFORMATIONS_DUAL_NUMBERS. With Mazur's p-finiteness condition and k a    *)
(* finite field of characteristic p, D_cont(k[eps]) is finite and in         *)
(* bijection with k^d for some d                                             *)
(* (CONTINUOUS_DEFORMATIONS_DUAL_NUMBERS_FINITE), which is Schlessinger's    *)
(* (H3) for the continuous deformation functor. Pushforward preserves        *)
(* continuity, so D_cont is a subfunctor of D (CONTINUOUS_DEFORMATIONS_MAP), *)
(* and a class over a fibre product lies in D_cont when its two images do    *)
(* (CONTINUOUS_DEFORMATIONS_FIBRE_PRODUCT_PROJECTIONS); as in Mazur's        *)
(* section 19, D_cont therefore inherits D's (H1), (H2) and the injectivity  *)
(* for (H4) (CONTINUOUS_DEFORMATIONS_FIBRE_PRODUCT_ONTO,                     *)
(* CONTINUOUS_DEFORMATIONS_DUAL_NUMBERS_FIBRE_PRODUCT,                       *)
(* CONTINUOUS_DEFORMATIONS_FIBRE_PRODUCT_INJECTIVE). The last section        *)
(* supplies what a restatement of the hull construction for                  *)
(* continuous_deformations needs besides these: the continuity of the        *)
(* first-order lift and D_cont(k) = {class of rho-bar}. For the discrete     *)
(* topology on G every lift is continuous, so D_cont is D                    *)
(* (CONTINUOUS_DEFORMATIONS_DISCRETE_TOPOLOGY): results for                  *)
(* continuous_deformations G top with topological_group G top include those  *)
(* for abstract groups. The definitions are used unchanged, and this file    *)
(* does not need schlessinger.ml.                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 23 theorems of this file are kept.   *)

needs "Library/vectorspaces.ml";;
needs "FLT/deformation.ml";;
needs "FLT/contcohomology.ml";;
needs "FLT/pfiniteness.ml";;

(* ------------------------------------------------------------------------- *)
(* The adjoint module and finite modules (Mazur, CSS ch. VIII, section 21,   *)
(* Proposition 2a, p. 286). A finite module over a field is free of finite   *)
(* rank (FINITE_MODULE_ISOMORPHIC_FREE_MODULE, from vectorspaces.ml's        *)
(* FINITELY_GENERATED_MODULE_FINITE_BASIS and modules.ml's                   *)
(* ISOMORPHIC_FREE_MODULE_NUMSEG). Free modules of finite rank over a finite *)
(* ring, and modules of homomorphisms between finite modules, are finite     *)
(* (FINITE_FREE_MODULE, FINITE_HOM_MODULE), and a module over a ring of      *)
(* characteristic p is killed by p (MODULE_GROUP_POW_RING_CHAR). The kernel  *)
(* of the action on a finite discrete module is open, as a finite            *)
(* intersection of open stabilizers (OPEN_IN_DISCRETE_GROUP_MODULE_KERNEL);  *)
(* in a topological group, so is the set of elements fixing each of finitely *)
(* many given vectors (OPEN_IN_DISCRETE_GROUP_MODULE_FIX, by induction on    *)
(* the index set). On a free module of finite rank over any ring, an element *)
(* fixing the standard basis fixes everything                                *)
(* (MODULE_HOMOMORPHISM_FREE_MODULE_EQ), so the kernel of a discrete action  *)
(* is open (OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL;                       *)
(* RESTRICTION_IN_FREE_MODULE gives vectors of free modules). If the         *)
(* elements acting trivially on both M and N form an open set, the module of *)
(* homomorphisms with g f = g o f o g^-1 is discrete                         *)
(* (DISCRETE_GROUP_MODULE_HOM_MODULE): that set lies in every stabilizer. In *)
(* particular ad rho-bar is a discrete G-module when V is finite and         *)
(* discrete (DISCRETE_GROUP_MODULE_ADJOINT) and, for any field k, when V is  *)
(* discrete (DISCRETE_GROUP_MODULE_ADJOINT_FREE). For the discrete topology  *)
(* on G every G-module is discrete and every crossed homomorphism is         *)
(* continuous (DISCRETE_GROUP_MODULE_DISCRETE_TOPOLOGY,                      *)
(* CONTINUOUS_CROSSED_HOMOMORPHISMS_DISCRETE_TOPOLOGY).                      *)
(* ------------------------------------------------------------------------- *)

let DISCRETE_GROUP_MODULE_ADJOINT_FREE = prove
 (`!r G (top:H topology) (k:K->bool) (act:H->(K->A)->K->A).
        topological_group G top /\ FINITE k /\
        discrete_group_module r G top (free_module r k) act
        ==> discrete_group_module r G top
              (hom_module r (free_module r k,free_module r k))
              (hom_module_action G (free_module r k) act act)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MATCH_MP_TAC DISCRETE_GROUP_MODULE_HOM_MODULE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:H group`; `top:H topology`; `k:K->bool`;
                 `act:H->(K->A)->K->A`]
                OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

let DISCRETE_GROUP_MODULE_DISCRETE_TOPOLOGY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        discrete_group_module r G (discrete_topology(group_carrier G)) M act <=>
        group_module r G M act`,
  REWRITE_TAC[discrete_group_module; OPEN_IN_DISCRETE_TOPOLOGY;
              GROUP_STABILIZER_SUBSET_CARRIER]);;


(* ------------------------------------------------------------------------- *)
(* Continuous lifts and deformation sets (Mazur, CSS ch. VIII, section 1;    *)
(* Gouvea, Lecture 2, p. 256). continuous_deformation_lift G top n k rb a p  *)
(* rho is deformation_lift together with open stabilizers for rho on a^n,    *)
(* that is discrete_group_module a G top (free_module a {i | i < n}) rho;    *)
(* for a finite ring this is the continuity of rho into GL_n(a). A strict    *)
(* equivalence f carries the stabilizer of v to that of f(v), so lifts       *)
(* strictly equivalent to a continuous one are continuous                    *)
(* (CONTINUOUS_DEFORMATION_LIFT_STRICTLY_EQUIVALENT,                         *)
(* CONTINUOUS_DEFORMATION_LIFT_CLASS), and continuous_deformations, the      *)
(* classes of continuous lifts, is a subset of the deformations              *)
(* (CONTINUOUS_DEFORMATIONS_SUBSET); a class lies in it iff its lifts are    *)
(* continuous (DEFORMATION_CLASS_IN_CONTINUOUS_DEFORMATIONS). Pushforward    *)
(* along a ring homomorphism f: a -> b compatible with the residue maps      *)
(* preserves continuity: an open subgroup fixes the standard basis of a^n,   *)
(* and the pushforward of rho(g) depends only on the images of that basis    *)
(* (PUSHFORWARD_MAP_EQ), so the subgroup fixes all of b^n                    *)
(* (CONTINUOUS_DEFORMATION_LIFT_PUSHFORWARD). Hence deformations_map, the    *)
(* map D(f), sends D_cont(a) into D_cont(b) (CONTINUOUS_DEFORMATIONS_MAP),   *)
(* and D_cont is a subfunctor of D (Mazur, CSS ch. VIII, section 19, p.      *)
(* 278). For the discrete topology on G every lift is continuous and D_cont  *)
(* = D (CONTINUOUS_DEFORMATION_LIFT_DISCRETE_TOPOLOGY,                       *)
(* CONTINUOUS_DEFORMATIONS_DISCRETE_TOPOLOGY); with                          *)
(* TOPOLOGICAL_GROUP_DISCRETE_TOPOLOGY and                                   *)
(* GROUP_CONTINUOUS_COHOMOLOGY_DISCRETE_TOPOLOGY (H^n_cont = H^n), a theorem *)
(* about continuous_deformations G top for topological_group G top           *)
(* specializes to the form for abstract G.                                   *)
(* ------------------------------------------------------------------------- *)

let continuous_deformation_lift = new_definition
 `continuous_deformation_lift (G:H group) (top:H topology) n (k:K ring)
        (rb:H->(num->K)->num->K) (a:A ring) (p:A->K)
        (rho:H->(num->A)->num->A) <=>
        deformation_lift G n k rb a p rho /\
        discrete_group_module a G top (free_module a {i:num | i < n}) rho`;;


(* ------------------------------------------------------------------------- *)
(* The continuous tangent space theorem (Mazur, CSS ch. VIII, section 21,    *)
(* Proposition 1; Gouvea, Lecture 4, Problems 4.6 and 4.7, p. 283). For      *)
(* rho-bar continuous, the tangent lift of a crossed homomorphism c: G -> ad *)
(* rho-bar is continuous iff c is (CONTINUOUS_TANGENT_LIFT): if c is         *)
(* continuous it vanishes near 1, so the stabilizer of (v,w) in k[eps]^n     *)
(* contains the open kernel of rho-bar near 1; conversely the kernel of the  *)
(* tangent lift on k[eps]^n, open because it is the set fixing the standard  *)
(* basis, acts on (v,0) as (v, c(g) v), so c vanishes there and is constant  *)
(* on its cosets. With DEFORMATIONS_DUAL_NUMBERS_CROSSED this gives its      *)
(* continuous form: D_cont(k[eps]) consists of the classes of tangent lifts  *)
(* of continuous crossed homomorphisms, two of them equal iff the crossed    *)
(* homomorphisms differ by a principal one                                   *)
(* (CONTINUOUS_DEFORMATIONS_DUAL_NUMBERS_CROSSED). Hence, through H^1_cont = *)
(* continuous crossed homomorphisms modulo principal ones                    *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1), D_cont(k[eps]) is in bijection with      *)
(* H^1_cont(G,ad rho-bar) for G profinite                                    *)
(* (CONTINUOUS_DEFORMATIONS_DUAL_NUMBERS). For G with the p-finiteness       *)
(* condition and k a finite field of characteristic p, ad rho-bar is finite, *)
(* discrete and killed by p, so H^1_cont is finite                           *)
(* (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_EXPONENT), a finite k-module, hence *)
(* k^d, and D_cont(k[eps]) is finite and in bijection with k^d               *)
(* (CONTINUOUS_DEFORMATIONS_DUAL_NUMBERS_FINITE), the continuous form of     *)
(* DEFORMATIONS_DUAL_NUMBERS_FINITE.                                         *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_TANGENT_LIFT = prove
 (`!G (top:H topology) n (k:K ring) (rb:H->(num->K)->num->K) c.
        topological_group G top /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        c IN crossed_homomorphisms G
               (hom_module k (free_module k {i:num | i < n},
                              free_module k {i:num | i < n}))
               (hom_module_action G (free_module k {i:num | i < n}) rb rb)
        ==> (continuous_deformation_lift G top n k rb (dual_numbers_ring k) FST
               (tangent_lift n k rb c) <=>
             c IN continuous_crossed_homomorphisms G top
               (hom_module k (free_module k {i:num | i < n},
                              free_module k {i:num | i < n}))
               (hom_module_action G (free_module k {i:num | i < n}) rb rb))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`; `c:H->(num->K)->num->K`]
                TANGENT_LIFT_DEFORMATION_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [deformation_lift] o
    check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "tangent_lift")) (concl th))) THEN
  ASM_REWRITE_TAC[continuous_deformation_lift; discrete_group_module] THEN
  ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> aconv (concl th)
      `group_module (k:K ring) G (free_module k {i:num | i < n})
                    (rb:H->(num->K)->num->K)`)) THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`;
                 `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`;
                 `rb:H->(num->K)->num->K`; `rb:H->(num->K)->num->K`]
                GROUP_MODULE_HOM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (c:H->(num->K)->num->K) g IN EXTENSIONAL
              (group_carrier(FST(free_module (k:K ring) {i:num | i < n}))) /\
            !v. v IN group_carrier(FST(free_module k {i:num | i < n}))
                ==> c g v IN group_carrier(FST(free_module k {i:num | i < n}))`
  (LABEL_TAC "cval") THENL
   [UNDISCH_TAC
     `(c:H->(num->K)->num->K) IN crossed_homomorphisms G
        (hom_module k (free_module (k:K ring) {i:num | i < n},
                       free_module k {i:num | i < n}))
        (hom_module_action G (free_module k {i:num | i < n})
           (rb:H->(num->K)->num->K) rb)` THEN
    ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (rb:H->(num->K)->num->K) g
              (group_id(FST(free_module (k:K ring) {i:num | i < n}))) =
            group_id(FST(free_module k {i:num | i < n}))`
  (LABEL_TAC "rbid") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:H` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module] o
      check (fun th -> aconv (concl th)
        `group_module (k:K ring) G (free_module k {i:num | i < n})
                      (rb:H->(num->K)->num->K)`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `open_in top
       {g | g IN group_carrier G /\
            !z. z IN group_carrier(FST(free_module (dual_numbers_ring k)
                                         {i:num | i < n}))
                ==> tangent_lift n (k:K ring) (rb:H->(num->K)->num->K)
                      (c:H->(num->K)->num->K) g z = z}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`dual_numbers_ring(k:K ring)`; `G:H group`; `top:H topology`;
        `{i:num | i < n}`;
        `tangent_lift n (k:K ring) (rb:H->(num->K)->num->K)
           (c:H->(num->K)->num->K)`]
       OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL) THEN
      ASM_REWRITE_TAC[discrete_group_module; FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G /\
          (!z. z IN group_carrier(FST(free_module (dual_numbers_ring k)
                                        {i:num | i < n}))
               ==> tangent_lift n (k:K ring) (rb:H->(num->K)->num->K)
                     (c:H->(num->K)->num->K) g z = z)
          ==> c g = group_id(FST(hom_module k
                       (free_module k {i:num | i < n},
                        free_module k {i:num | i < n})))`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:H` THEN STRIP_TAC THEN
      REWRITE_TAC[HOM_MODULE_ID] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
      X_GEN_TAC `v:num->K` THEN REWRITE_TAC[RESTRICTION] THEN
      COND_CASES_TAC THENL
       [ALL_TAC;
        USE_THEN "cval" (fun th -> MP_TAC(CONJUNCT1(MP (SPEC `g:H` th)
          (ASSUME `(g:H) IN group_carrier G`)))) THEN
        REWRITE_TAC[IN_EXTENSIONAL] THEN
        DISCH_THEN(MP_TAC o SPEC `v:num->K`) THEN ASM_REWRITE_TAC[]] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
        `dual_vector n (v:num->K)
           (group_id(FST(free_module (k:K ring) {i:num | i < n})))`) THEN
      ASM_SIMP_TAC[DUAL_VECTOR_IN_FREE_MODULE; GROUP_ID;
                   TANGENT_LIFT_DUAL_VECTOR] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `n:num`; `(rb:H->(num->K)->num->K) g v`;
        `group_mul (FST(free_module (k:K ring) {i:num | i < n}))
           (group_id(FST(free_module k {i:num | i < n})))
           ((c:H->(num->K)->num->K) g ((rb:H->(num->K)->num->K) g v))`;
        `v:num->K`; `group_id(FST(free_module (k:K ring) {i:num | i < n}))`]
       DUAL_VECTOR_EQ) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_SIMP_TAC[GROUP_MUL_LID];
      ALL_TAC] THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    EXISTS_TAC
     `left_coset G (g:H)
        {g | g IN group_carrier G /\
             !z. z IN group_carrier(FST(free_module (dual_numbers_ring k)
                                          {i:num | i < n}))
                 ==> tangent_lift n (k:K ring) (rb:H->(num->K)->num->K)
                       (c:H->(num->K)->num->K) g z = z}` THEN
    ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES] THEN
    REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`g:H`; `group_id G:H`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ID] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        MATCH_MP GROUP_MODULE_ACTION o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "tangent_lift")) (concl th) &&
                         can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_module")) (concl th))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`z:H`; `x:H`; `h:H`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `(c:H->(num->K)->num->K) IN crossed_homomorphisms G
        (hom_module k (free_module (k:K ring) {i:num | i < n},
                       free_module k {i:num | i < n}))
        (hom_module_action G (free_module k {i:num | i < n})
           (rb:H->(num->K)->num->K) rb)` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:H`; `h:H`] o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:H` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (aconv `group_id(FST(hom_module (k:K ring)
             (free_module k {i:num | i < n}, free_module k {i:num | i < n})))`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[hom_module_action; HOM_MODULE_ID] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `v:num->K` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV] THEN
      USE_THEN "rbid" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]) THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      USE_THEN "cval" (fun th -> MP_TAC(CONJUNCT1(MP (SPEC `g:H` th)
        (ASSUME `(g:H) IN group_carrier G`)))) THEN
      REWRITE_TAC[IN_EXTENSIONAL] THEN
      DISCH_THEN(MP_TAC o SPEC `v:num->K`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_DUAL_VECTOR] THEN
  MAP_EVERY X_GEN_TAC [`v:num->K`; `w:num->K`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_id G:H`) THEN
  REWRITE_TAC[GROUP_ID] THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`;
                 `hom_module k (free_module (k:K ring) {i:num | i < n},
                                free_module k {i:num | i < n})`;
                 `hom_module_action G (free_module (k:K ring) {i:num | i < n})
                    (rb:H->(num->K)->num->K) rb`;
                 `c:H->(num->K)->num->K`] CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `u:H->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  EXISTS_TAC `G:H group` THEN
  EXISTS_TAC
   `u INTER {g | g IN group_carrier G /\
                 !x. x IN group_carrier(FST(free_module (k:K ring)
                                              {i:num | i < n}))
                     ==> (rb:H->(num->K)->num->K) g x = x}` THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; GROUP_ID] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC `group_carrier(FST(free_module (dual_numbers_ring(k:K ring))
                                    {i:num | i < n}))` THEN
    ASM_SIMP_TAC[DUAL_VECTOR_IN_FREE_MODULE] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module] o
      check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "tangent_lift")) (concl th) &&
                       can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_module")) (concl th))) THEN
    SIMP_TAC[];
    MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:K ring`; `G:H group`; `top:H topology`;
                         `{i:num | i < n}`; `rb:H->(num->K)->num->K`]
                        OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; group_stabilizer; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `g:H` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[TANGENT_LIFT_DUAL_VECTOR] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `u:H->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[HOM_MODULE_ID; RESTRICTION] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID]);;
