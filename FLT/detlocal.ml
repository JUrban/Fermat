(* ========================================================================= *)
(* Continuous deformations with fixed determinant and local conditions.      *)
(* For a profinite group G, in practice the Galois group of a number field   *)
(* unramified outside a finite set of places, a continuous rb, a map delta   *)
(* into l with det rb = pl o delta (a character, such as the cyclotomic      *)
(* one), and local conditions Qv v at the places v in S, given through       *)
(* homomorphisms iv v from local groups Gv v into G, the tangent space of    *)
(* the continuous deformations with determinant delta whose restrictions     *)
(* satisfy the local conditions is the trace-zero Selmer group: the classes  *)
(* x in H^1_cont(G,ad rb) of continuous cocycles with values in the          *)
(* trace-zero endomorphisms, with res_v x in L_v for every v in S            *)
(* (LOCAL_CONDITIONS_SELMER_DET). When the characteristic of k does not      *)
(* divide n, the inclusion ad^0 -> ad identifies H^1_cont(G,ad^0 rb) with    *)
(* the classes that have a trace-zero representative, and the trace-zero     *)
(* Selmer group with the Selmer group H^1_L(G,ad^0 rb) for the trace-zero    *)
(* parts of the local conditions (LOCAL_CONDITIONS_SELMER_TRACE_ZERO). So    *)
(* the tangent space is H^1_L(G,ad^0 rb)                                     *)
(* (LOCAL_CONDITIONS_SELMER_DET_TRACE_ZERO).                                 *)
(*                                                                           *)
(* For n = 2 and unipotent.ml's condition on subsets Nv v of the local       *)
(* groups, such as inertia groups (the minimal ordinary condition away from  *)
(* p: a fixed determinant, unramified outside S through the choice of G, and *)
(* unipotent on inertia at the places of S other than p), the tangent space  *)
(* is the trace-zero Selmer group for the local subspaces of classes of      *)
(* continuous crossed homomorphisms c with tr c(g) = 0 and tr(c(g) rb(g)) =  *)
(* 0 on Nv v (LOCAL_CONDITIONS_SELMER_DET_UNIPOTENT).                        *)
(*                                                                           *)
(* For the Greenberg-Wiles count with M = ad^0 rb (adjointzero.ml's          *)
(* trace_zero_module), a local condition given by a finite-dimensional space *)
(* Lt of continuous crossed homomorphisms with values in ad^0, between the   *)
(* principal and the continuous ones, contributes &dim L_v - &h^0(ad^0) =    *)
(* &dim Lt - &(n * n - 1) (MODULE_DIMENSION_LOCAL_CONDITION_TRACE_ZERO, from *)
(* contlocal.ml's MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_0). *)
(* If every G-endomorphism of k^n is a scalar, as in Mazur's theorem, then   *)
(* h^0(G,ad^0) = 0 (MODULE_DIMENSION_TRACE_ZERO_INVARIANTS_SCALAR), the      *)
(* global h^0 term.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

needs "FLT/contlocal.ml";;
needs "FLT/deformationdet.ml";;
needs "FLT/unipotent.ml";;
needs "FLT/adjointzero.ml";;

(* ------------------------------------------------------------------------- *)
(* Fixed determinant and local conditions. The condition fixed_determinant G *)
(* n delta, the local conditions and continuity combine into one deformation *)
(* condition (LIFT_CONDITION_STRICT_CONJ and its companions, with            *)
(* FIXED_DETERMINANT_STRICT, framedlocal.ml's FAMILY_CONDITION_STRICT and    *)
(* RESTRICTION_CONDITION_STRICT, and their analogues for the other axioms).  *)
(* Its tangent cocycles are the intersection of the trace-zero crossed       *)
(* homomorphisms (deformationdet.ml's FIXED_DETERMINANT_COCYCLES) with the   *)
(* Selmer cocycles (contlocal.ml's LOCAL_CONDITIONS_CONTINUOUS_COCYCLES), by *)
(* defcondition.ml's CONDITION_COCYCLES_CONJ, so                             *)
(* CONDITION_COCYCLES_CONTINUOUS_COHOMOLOGY and                              *)
(* LOCAL_CONDITIONS_SELMER_COCYCLES_GEN identify D_Q(k[eps]) with the        *)
(* trace-zero Selmer group (LOCAL_CONDITIONS_SELMER_DET).                    *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CONDITIONS_SELMER_DET = prove
 (`!G (top:H topology) n (k:K ring) rb l (pl:L->K) (delta:H->L)
    (Gv:W->E group) topv (iv:W->E->H)
    (Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool)
    (S:W->bool).
        profinite_group G top /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        residue_map (l,k) pl /\
        (!g. g IN group_carrier G ==> delta g IN ring_carrier l) /\
        (!g. g IN group_carrier G
             ==> module_det k (free_module k {i | i < n}) (rb g) =
                 pl(delta g)) /\
        (!v. v IN S
             ==> profinite_group (Gv v) (topv v) /\
                 group_homomorphism(Gv v,G) (iv v) /\
                 continuous_map (topv v,top) (iv v) /\
                 lift_condition_strict (Gv v) n k (\g. rb (iv v g)) (l,pl)
                   (Qv v) /\
                 condition_cocycles (Gv v) n k (\g. rb (iv v g)) pl (Qv v)
                 subgroup_of
                 FST(product_module (group_carrier(Gv v))
                       (\g. hom_module k (free_module k {i | i < n},
                                          free_module k {i | i < n}))) /\
                 principal_crossed_homomorphisms (Gv v)
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action (Gv v) (free_module k {i | i < n})
                      (\g. rb (iv v g)) (\g. rb (iv v g)))
                 SUBSET
                 condition_cocycles (Gv v) n k (\g. rb (iv v g)) pl (Qv v) /\
                 condition_cocycles (Gv v) n k (\g. rb (iv v g)) pl (Qv v)
                 SUBSET
                 continuous_crossed_homomorphisms (Gv v) (topv v)
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action (Gv v) (free_module k {i | i < n})
                      (\g. rb (iv v g)) (\g. rb (iv v g))))
        ==> ?f. BIJ f
                 {x | (?z. z IN group_continuous_cocycles G top
                                 (hom_module k (free_module k {i | i < n},
                                                free_module k {i | i < n}))
                                 (hom_module_action G
                                    (free_module k {i | i < n}) rb rb) 1 /\
                           (!g. g IN group_carrier G
                                ==> module_trace k (free_module k {i | i < n})
                                      (z(\i. g)) =
                                    ring_0 k) /\
                           x = right_coset
                                 (subgroup_generated
                                   (FST(group_cochains G
                                      (hom_module k
                                         (free_module k {i | i < n},
                                          free_module k {i | i < n})) 1))
                                   (group_continuous_cocycles G top
                                      (hom_module k
                                         (free_module k {i | i < n},
                                          free_module k {i | i < n}))
                                      (hom_module_action G
                                         (free_module k {i | i < n}) rb rb)
                                      1))
                                 (group_continuous_coboundaries G top
                                    (hom_module k
                                       (free_module k {i | i < n},
                                        free_module k {i | i < n}))
                                    (hom_module_action G
                                       (free_module k {i | i < n}) rb rb) 1)
                                 z) /\
                      !v. v IN S
                          ==> group_continuous_compatible_cohomology_map
                                (Gv v) (topv v)
                                (hom_module k (free_module k {i | i < n},
                                               free_module k {i | i < n}))
                                (hom_module_action (Gv v)
                                   (free_module k {i | i < n})
                                   (\g. rb (iv v g)) (\g. rb (iv v g)))
                                1 (iv v) (\x. x) x IN
                              {right_coset
                                (subgroup_generated
                                  (FST(group_cochains (Gv v)
                                     (hom_module k
                                        (free_module k {i | i < n},
                                         free_module k {i | i < n})) 1))
                                  (group_continuous_cocycles (Gv v) (topv v)
                                     (hom_module k
                                        (free_module k {i | i < n},
                                         free_module k {i | i < n}))
                                     (hom_module_action (Gv v)
                                        (free_module k {i | i < n})
                                        (\g. rb (iv v g)) (\g. rb (iv v g)))
                                     1))
                                (group_continuous_coboundaries (Gv v) (topv v)
                                   (hom_module k
                                      (free_module k {i | i < n},
                                       free_module k {i | i < n}))
                                   (hom_module_action (Gv v)
                                      (free_module k {i | i < n})
                                      (\g. rb (iv v g)) (\g. rb (iv v g)))
                                   1)
                                (RESTRICTION (group_tuples (Gv v) 1)
                                   (\t. c(t 0))) |c|
                               c IN condition_cocycles (Gv v) n k
                                      (\g. rb (iv v g)) pl (Qv v)}}
                 (deformations_cond G n k rb
                    (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)
                    (\x rho. fixed_determinant G n delta x rho /\
                             family_condition S
                               (\v. restriction_condition (iv v) (Qv v))
                               x rho /\
                             kernel_condition G n
                               {h | h subgroup_of G /\ open_in top h}
                               x rho)) /\
                !z. z IN group_continuous_cocycles G top
                           (hom_module k (free_module k {i | i < n},
                                          free_module k {i | i < n}))
                           (hom_module_action G (free_module k {i | i < n})
                              rb rb) 1
                    ==> f (right_coset
                            (subgroup_generated
                              (FST(group_cochains G
                                 (hom_module k (free_module k {i | i < n},
                                                free_module k {i | i < n}))
                                 1))
                              (group_continuous_cocycles G top
                                 (hom_module k (free_module k {i | i < n},
                                                free_module k {i | i < n}))
                                 (hom_module_action G
                                    (free_module k {i | i < n}) rb rb) 1))
                            (group_continuous_coboundaries G top
                               (hom_module k (free_module k {i | i < n},
                                              free_module k {i | i < n}))
                               (hom_module_action G
                                  (free_module k {i | i < n}) rb rb) 1) z) =
                        deformation_class G n k rb (dual_numbers_ring k) FST
                          (tangent_lift n k rb
                             (RESTRICTION (group_carrier G)
                                (\g. z(\i. g))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group] o
    check (fun th -> can (find_term ((=) `top:H topology`)) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module] o
    check (fun th -> can (find_term ((=) `rb:H->(num->K)->num->K`))
      (concl th))) THEN
  SUBGOAL_THEN
   `discrete_group_module k G (top:H topology)
      (hom_module k (free_module (k:K ring) {i:num | i < n},
                     free_module k {i | i < n}))
      (hom_module_action G (free_module k {i | i < n})
         (rb:H->(num->K)->num->K) rb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_ADJOINT_FREE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
                 `Gv:W->E group`; `iv:W->E->H`;
                 `Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->
                     (E->(num->K#K)->num->K#K)->bool`;
                 `S:W->bool`] LOCAL_CONDITIONS_CONTINUOUS_COCYCLES) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
                 `pl:L->K`; `delta:H->L`] FIXED_DETERMINANT_COCYCLES) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RESIDUE_MAP_FIELD]; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`; `pl:L->K`;
    `fixed_determinant (G:H group) n (delta:H->L):
       (K#K)ring#(L->K#K)#(K#K->K)->(H->(num->K#K)->num->K#K)->bool`;
    `\x rho. family_condition (S:W->bool)
               (\v. restriction_condition ((iv:W->E->H) v)
                      ((Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->
                           (E->(num->K#K)->num->K#K)->bool) v)) x rho /\
             kernel_condition (G:H group) n
               {h | h subgroup_of G /\ open_in (top:H topology) h} x rho`]
   CONDITION_COCYCLES_CONJ)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
    `rb:H->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
    `\x rho. fixed_determinant (G:H group) n (delta:H->L) x rho /\
             family_condition (S:W->bool)
               (\v. restriction_condition ((iv:W->E->H) v)
                      ((Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->
                           (E->(num->K#K)->num->K#K)->bool) v)) x rho /\
             kernel_condition G n {h | h subgroup_of G /\
                                       open_in (top:H topology) h} x rho`]
    CONDITION_COCYCLES_CONTINUOUS_COHOMOLOGY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ THEN
      REWRITE_TAC[ETA_AX; FIXED_DETERMINANT_STRICT] THEN
      MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ THEN
      REWRITE_TAC[ETA_AX; KERNEL_CONDITION_STRICT] THEN
      MATCH_MP_TAC FAMILY_CONDITION_STRICT THEN
      X_GEN_TAC `v:W` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC RESTRICTION_CONDITION_STRICT THEN
      EXISTS_TAC `(Gv:W->E group) v` THEN ASM_SIMP_TAC[];
      SIMP_TAC[SUBSET; IN_INTER; IN_ELIM_THM]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:(((num->H)->(num->K)->num->K)->bool)->
               (H->(num->K#K)->num->K#K)->bool` THEN
  MATCH_MP_TAC(TAUT `(p <=> p') ==> p /\ q ==> p' /\ q`) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
    `rb:H->(num->K)->num->K`; `Gv:W->E group`; `topv:W->E topology`;
    `iv:W->E->H`;
    `\v. condition_cocycles ((Gv:W->E group) v) n (k:K ring)
           (\g. (rb:H->(num->K)->num->K) ((iv:W->E->H) v g)) (pl:L->K)
           ((Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->
                (E->(num->K#K)->num->K#K)->bool) v)`;
    `S:W->bool`] LOCAL_CONDITIONS_SELMER_COCYCLES_GEN) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `x:((num->H)->(num->K)->num->K)->bool` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:(num->H)->(num->K)->num->K`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `z:(num->H)->(num->K)->num->K` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "module_trace")) (concl th))) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      ASM_SIMP_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `z:(num->H)->(num->K)->num->K` STRIP_ASSUME_TAC)
     MP_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `z:(num->H)->(num->K)->num->K` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `G:H group`; `top:H topology`;
      `hom_module k (free_module (k:K ring) {i:num | i < n},
                     free_module k {i | i < n})`;
      `hom_module_action G (free_module (k:K ring) {i:num | i < n})
         (rb:H->(num->K)->num->K) rb`;
      `z:(num->H)->(num->K)->num->K`] GROUP_CONTINUOUS_COCYCLES_1) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
      ASM_SIMP_TAC[RESTRICTION]]]);;

(* ------------------------------------------------------------------------- *)
(* The Greenberg-Wiles terms for ad^0. For a profinite G, a discrete rb on   *)
(* k^n with the characteristic of k not dividing n, and a finite-dimensional *)
(* submodule Lt of the crossed homomorphisms into ad^0 = trace_zero_module k *)
(* (k^n) between the principal and the continuous ones, the module L of      *)
(* classes of Lt in H^1_cont(G, ad^0) satisfies &dim L - &h^0(G, ad^0) =     *)
(* &dim Lt - &(n * n - 1) (MODULE_DIMENSION_LOCAL_CONDITION_TRACE_ZERO):     *)
(* contlocal.ml's MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_0   *)
(* with adjointzero.ml's DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE and         *)
(* MODULE_DIMENSION_TRACE_ZERO_MODULE. This is the local term of a place v   *)
(* in the Greenberg-Wiles count for ad^0. If every G-endomorphism of k^n is  *)
(* a scalar, an invariant X of ad^0 commutes with every rb(g), so X = lam 1  *)
(* and n lam = tr X = 0 force X = 0 (GROUP_INVARIANTS_TRACE_ZERO_SCALAR),    *)
(* and h^0(G, ad^0) = 0 (MODULE_DIMENSION_TRACE_ZERO_INVARIANTS_SCALAR, by   *)
(* GROUP_CONTINUOUS_COHOMOLOGY_0): the global h^0 term.                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_TRACE_ZERO_INVARIANTS_SCALAR = prove
 (`!(G:H group) (top:H topology) n (k:K ring) rb.
        field k /\ profinite_group G top /\ ~(ring_char k divides n) /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        (!f. group_module_homomorphism k G
               (free_module k {i:num | i < n},free_module k {i | i < n})
               (rb,rb) f
             ==> ?lam. lam IN ring_carrier k /\
                       !y. y IN group_carrier(FST(free_module k {i | i < n}))
                           ==> f y = SND(free_module k {i | i < n}) lam y)
        ==> finitely_generated_module k
              (group_continuous_cohomology G top
                 (trace_zero_module k (free_module k {i | i < n}))
                 (hom_module_action G (free_module k {i | i < n}) rb rb) 0) /\
            module_dimension k
              (group_continuous_cohomology G top
                 (trace_zero_module k (free_module k {i | i < n}))
                 (hom_module_action G (free_module k {i | i < n}) rb rb) 0) =
            0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group G (top:H topology)` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module k G (top:H topology)
      (trace_zero_module k (free_module (k:K ring) {i:num | i < n}))
      (hom_module_action G (free_module k {i | i < n})
         (rb:H->(num->K)->num->K) rb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_DIMENSION_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`; `top:H topology`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`;
    `hom_module_action (G:H group) (free_module (k:K ring) {i:num | i < n})
       (rb:H->(num->K)->num->K) rb`] GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`] GROUP_INVARIANTS_TRACE_ZERO_SCALAR)
                   THEN
  ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN; MODULE_ISOMORPHISM_GEN] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `u:(((num->H)->(num->K)->num->K)->bool)->(num->K)->num->K`
   (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY o
    REWRITE_RULE[GSYM isomorphic_group] o MATCH_MP (MESON[]
     `!P (u:A->B). P u ==> ?f. P f`)) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST] THEN
  MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
  REWRITE_TAC[SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The trace-zero module inside ad. Scalars are invariant under the          *)
(* conjugation action (HOM_MODULE_ACTION_SCALAR), and ad = scalars + ad^0    *)
(* when the characteristic does not divide n (the Library's                  *)
(* HOM_MODULE_TRACE_SPLITTING_FIELD), so g X g^-1 - X does not change when a *)
(* scalar is added to X and B^1(G, ad^0) = B^1(G, ad)                        *)
(* (PRINCIPAL_CROSSED_HOMOMORPHISMS_TRACE_ZERO, with                         *)
(* ABELIAN_GROUP_DIV_LCANCEL). For discrete rb on k^n this gives             *)
(* TRACE_ZERO_ADJOINT_FREE: ad and ad^0 are discrete G-modules, ad^0 is a    *)
(* G-submodule, B^1(G, ad^0) = B^1(G, ad), and the continuous crossed        *)
(* homomorphisms into ad^0 are those into ad with values of trace 0. The     *)
(* same holds for continuous 1-cocycles                                      *)
(* (GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO), and a local condition Lt for ad *)
(* gives one for ad^0, its members with values of trace 0                    *)
(* (TRACE_ZERO_LOCAL_CONDITION).                                             *)
(* ------------------------------------------------------------------------- *)

let TRACE_ZERO_ADJOINT_FREE = prove
 (`!G (top:H topology) n (k:K ring) rb.
        field k /\ topological_group G top /\ ~(ring_char k divides n) /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb
        ==> discrete_group_module k G top
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb) /\
            group_submodule k G
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb)
              {f | f IN group_carrier(FST(hom_module k
                          (free_module k {i | i < n},
                           free_module k {i | i < n}))) /\
                   module_trace k (free_module k {i | i < n}) f = ring_0 k} /\
            discrete_group_module k G top
              (trace_zero_module k (free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb) /\
            principal_crossed_homomorphisms G
              (trace_zero_module k (free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb) =
            principal_crossed_homomorphisms G
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb) /\
            !c. c IN continuous_crossed_homomorphisms G top
                       (trace_zero_module k (free_module k {i | i < n}))
                       (hom_module_action G (free_module k {i | i < n})
                          rb rb) <=>
                c IN continuous_crossed_homomorphisms G top
                       (hom_module k (free_module k {i | i < n},
                                      free_module k {i | i < n}))
                       (hom_module_action G (free_module k {i | i < n})
                          rb rb) /\
                !g. g IN group_carrier G
                    ==> module_trace k (free_module k {i | i < n}) (c g) =
                        ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  SUBGOAL_THEN
   `finitely_generated_module k (free_module (k:K ring) {i:num | i < n}) /\
    module_dimension k (free_module k {i:num | i < n}) = n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT;
                 MODULE_DIMENSION_FREE_MODULE; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c /\ d /\ e) ==> a /\ b /\ c /\ d
    /\ e`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_ADJOINT_FREE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    MATCH_MP_TAC GROUP_SUBMODULE_TRACE_ZERO THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `{f | f IN group_carrier(FST(hom_module (k:K ring)
           (free_module k {i:num | i < n},free_module k {i | i < n}))) /\
         module_trace k (free_module k {i | i < n}) f = ring_0 k}
    subgroup_of FST(hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[trace_zero_module] THEN
    MATCH_MP_TAC DISCRETE_GROUP_MODULE_GROUP_SUBMODULE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC PRINCIPAL_CROSSED_HOMOMORPHISMS_TRACE_ZERO THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:H->(num->K)->num->K` THEN
    REWRITE_TAC[trace_zero_module] THEN
    ASM_SIMP_TAC[CONTINUOUS_CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
                IN_ELIM_THM] THEN
    SMT_TAC[]]);;

let GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO = prove
 (`!G (top:H topology) n (k:K ring) rb z.
        field k /\ profinite_group G top /\ ~(ring_char k divides n) /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb
        ==> (z IN group_continuous_cocycles G top
                    (trace_zero_module k (free_module k {i | i < n}))
                    (hom_module_action G (free_module k {i | i < n}) rb rb)
                    1 <=>
             z IN group_continuous_cocycles G top
                    (hom_module k (free_module k {i | i < n},
                                   free_module k {i | i < n}))
                    (hom_module_action G (free_module k {i | i < n}) rb rb)
                    1 /\
             !g. g IN group_carrier G
                 ==> module_trace k (free_module k {i | i < n}) (z(\i. g)) =
                     ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group G (top:H topology)` ASSUME_TAC THENL
   [ASM_MESON_TAC[profinite_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`] TRACE_ZERO_ADJOINT_FREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[trace_zero_module] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `G:H group`; `top:H topology`;
    `hom_module k (free_module (k:K ring) {i:num | i < n},
                   free_module k {i | i < n})`;
    `hom_module_action G (free_module (k:K ring) {i:num | i < n})
       (rb:H->(num->K)->num->K) rb`;
    `{f | f IN group_carrier(FST(hom_module (k:K ring)
            (free_module k {i:num | i < n},free_module k {i | i < n}))) /\
          module_trace k (free_module k {i | i < n}) f = ring_0 k}`;
    `z:(num->H)->(num->K)->num->K`]
   GROUP_CONTINUOUS_COCYCLES_1_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `(z:(num->H)->(num->K)->num->K) IN group_continuous_cocycles G top
      (hom_module k (free_module (k:K ring) {i:num | i < n},
                     free_module k {i | i < n}))
      (hom_module_action G (free_module k {i | i < n}) rb rb) 1` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `G:H group`; `top:H topology`;
    `hom_module k (free_module (k:K ring) {i:num | i < n},
                   free_module k {i | i < n})`;
    `hom_module_action G (free_module (k:K ring) {i:num | i < n})
       (rb:H->(num->K)->num->K) rb`;
    `z:(num->H)->(num->K)->num->K`] GROUP_CONTINUOUS_COCYCLE_1_CROSSED) THEN
  ASM_REWRITE_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
                  IN_ELIM_THM] THEN
  STRIP_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_carrier")) (concl th) &&
    not(can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "module_trace")) (concl th)) &&
    not(can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_mul")) (concl th)))) THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

let TRACE_ZERO_LOCAL_CONDITION = prove
 (`!G (top:H topology) n (k:K ring) rb Lt.
        field k /\ topological_group G top /\ ~(ring_char k divides n) /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        principal_crossed_homomorphisms G
          (hom_module k (free_module k {i | i < n},
                         free_module k {i | i < n}))
          (hom_module_action G (free_module k {i | i < n}) rb rb)
        SUBSET Lt /\
        Lt SUBSET
        continuous_crossed_homomorphisms G top
          (hom_module k (free_module k {i | i < n},
                         free_module k {i | i < n}))
          (hom_module_action G (free_module k {i | i < n}) rb rb)
        ==> principal_crossed_homomorphisms G
              (trace_zero_module k (free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb)
            SUBSET
            {c | c IN Lt /\
                 !g. g IN group_carrier G
                     ==> module_trace k (free_module k {i | i < n}) (c g) =
                         ring_0 k} /\
            {c | c IN Lt /\
                 !g. g IN group_carrier G
                     ==> module_trace k (free_module k {i | i < n}) (c g) =
                         ring_0 k}
            SUBSET
            continuous_crossed_homomorphisms G top
              (trace_zero_module k (free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb) /\
            (Lt subgroup_of
             FST(product_module (group_carrier G)
                   (\g. hom_module k (free_module k {i | i < n},
                                      free_module k {i | i < n})))
             ==> {c | c IN Lt /\
                      !g. g IN group_carrier G
                          ==> module_trace k (free_module k {i | i < n})
                                (c g) = ring_0 k}
                 subgroup_of
                 FST(product_module (group_carrier G)
                       (\g. trace_zero_module k
                              (free_module k {i | i < n})))) /\
            (submodule k
               (product_module (group_carrier G)
                  (\g. hom_module k (free_module k {i | i < n},
                                     free_module k {i | i < n}))) Lt
             ==> submodule k
                   (product_module (group_carrier G)
                      (\g. trace_zero_module k (free_module k {i | i < n})))
                   {c | c IN Lt /\
                        !g. g IN group_carrier G
                            ==> module_trace k (free_module k {i | i < n})
                                  (c g) = ring_0 k})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`] TRACE_ZERO_ADJOINT_FREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{c | c IN Lt /\
         !g. g IN group_carrier G
             ==> module_trace k (free_module k {i | i < n}) (c g) =
                 ring_0 k} =
    {c | c IN Lt /\
         !g. g IN group_carrier G
             ==> (c:H->(num->K)->num->K) g IN
                 {f | f IN group_carrier(FST(hom_module (k:K ring)
                         (free_module k {i:num | i < n},
                          free_module k {i | i < n}))) /\
                      module_trace k (free_module k {i | i < n}) f =
                      ring_0 k}}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `c:H->(num->K)->num->K` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(c:H->(num->K)->num->K) IN Lt` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> (c:H->(num->K)->num->K) g IN
              group_carrier(FST(hom_module (k:K ring)
                (free_module k {i:num | i < n},free_module k {i | i < n})))`
    MP_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; continuous_crossed_homomorphisms;
                                crossed_homomorphisms; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[trace_zero_module] THEN
  MATCH_MP_TAC LOCAL_CONDITION_SUBGROUP_GENERATED THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[discrete_group_module]);;

(* ------------------------------------------------------------------------- *)
(* The trace-zero Selmer group is H^1_L(G, ad^0). When the characteristic of *)
(* k does not divide n, the classes of trace-zero continuous cocycles in     *)
(* H^1_cont(G, ad) whose restrictions lie in the classes of local conditions *)
(* Lt v are in bijection with the Selmer group of H^1_cont(G, ad^0) for the  *)
(* trace-zero parts of the Lt v, by the map induced by the inclusion ad^0 -> *)
(* ad (LOCAL_CONDITIONS_SELMER_TRACE_ZERO). Two trace-zero cocycles are      *)
(* cohomologous in ad iff they are in ad^0, since B^1(ad) = B^1(ad^0), and a *)
(* restriction lies in the classes of Lt v iff its trace-zero representative *)
(* lies in Lt v (contlocal.ml's GROUP_CONTINUOUS_RESTRICTION_1_SUBGROUP).    *)
(* With LOCAL_CONDITIONS_SELMER_DET, the tangent space D_Q(k[eps]) of the    *)
(* deformation problem with fixed determinant and local conditions is in     *)
(* bijection with H^1_L(G, ad^0), by [z] |-> the class of the tangent lift   *)
(* of z (LOCAL_CONDITIONS_SELMER_DET_TRACE_ZERO). This is the Selmer group   *)
(* H^1_L(G, ad^0) of the Greenberg-Wiles count.                              *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CONDITIONS_SELMER_TRACE_ZERO = prove
 (`!G (top:H topology) n (k:K ring) rb (Gv:W->E group) topv (iv:W->E->H)
    Lt (S:W->bool).
        field k /\ profinite_group G top /\ ~(ring_char k divides n) /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        (!v. v IN S
             ==> profinite_group (Gv v) (topv v) /\
                 group_homomorphism(Gv v,G) (iv v) /\
                 continuous_map (topv v,top) (iv v) /\
                 Lt v subgroup_of
                 FST(product_module (group_carrier(Gv v))
                       (\g. hom_module k (free_module k {i | i < n},
                                          free_module k {i | i < n}))) /\
                 principal_crossed_homomorphisms (Gv v)
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action (Gv v) (free_module k {i | i < n})
                      (\g. rb (iv v g)) (\g. rb (iv v g)))
                 SUBSET Lt v /\
                 Lt v SUBSET
                 continuous_crossed_homomorphisms (Gv v) (topv v)
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action (Gv v) (free_module k {i | i < n})
                      (\g. rb (iv v g)) (\g. rb (iv v g))))
        ==> ?f. BIJ f
                 {y | y IN group_carrier(FST(group_continuous_cohomology G top
                             (trace_zero_module k (free_module k {i | i < n}))
                             (hom_module_action G (free_module k {i | i < n})
                                rb rb) 1)) /\
                      !v. v IN S
                          ==> group_continuous_compatible_cohomology_map
                                (Gv v) (topv v)
                                (trace_zero_module k
                                   (free_module k {i | i < n}))
                                (hom_module_action (Gv v)
                                   (free_module k {i | i < n})
                                   (\g. rb (iv v g)) (\g. rb (iv v g)))
                                1 (iv v) (\x. x) y IN
                              {right_coset
                                (subgroup_generated
                                  (FST(group_cochains (Gv v)
                                     (trace_zero_module k
                                        (free_module k {i | i < n})) 1))
                                  (group_continuous_cocycles (Gv v) (topv v)
                                     (trace_zero_module k
                                        (free_module k {i | i < n}))
                                     (hom_module_action (Gv v)
                                        (free_module k {i | i < n})
                                        (\g. rb (iv v g)) (\g. rb (iv v g)))
                                     1))
                                (group_continuous_coboundaries (Gv v) (topv v)
                                   (trace_zero_module k
                                      (free_module k {i | i < n}))
                                   (hom_module_action (Gv v)
                                      (free_module k {i | i < n})
                                      (\g. rb (iv v g)) (\g. rb (iv v g)))
                                   1)
                                (RESTRICTION (group_tuples (Gv v) 1)
                                   (\t. c(t 0))) |c|
                               c IN {d | d IN Lt v /\
                                         !g. g IN group_carrier(Gv v)
                                             ==> module_trace k
                                                   (free_module k {i | i < n})
                                                   (d g) = ring_0 k}}}
                 {x | (?z. z IN group_continuous_cocycles G top
                                 (hom_module k (free_module k {i | i < n},
                                                free_module k {i | i < n}))
                                 (hom_module_action G
                                    (free_module k {i | i < n}) rb rb) 1 /\
                           (!g. g IN group_carrier G
                                ==> module_trace k (free_module k {i | i < n})
                                      (z(\i. g)) =
                                    ring_0 k) /\
                           x = right_coset
                                 (subgroup_generated
                                   (FST(group_cochains G
                                      (hom_module k
                                         (free_module k {i | i < n},
                                          free_module k {i | i < n})) 1))
                                   (group_continuous_cocycles G top
                                      (hom_module k
                                         (free_module k {i | i < n},
                                          free_module k {i | i < n}))
                                      (hom_module_action G
                                         (free_module k {i | i < n}) rb rb)
                                      1))
                                 (group_continuous_coboundaries G top
                                    (hom_module k
                                       (free_module k {i | i < n},
                                        free_module k {i | i < n}))
                                    (hom_module_action G
                                       (free_module k {i | i < n}) rb rb) 1)
                                 z) /\
                      !v. v IN S
                          ==> group_continuous_compatible_cohomology_map
                                (Gv v) (topv v)
                                (hom_module k (free_module k {i | i < n},
                                               free_module k {i | i < n}))
                                (hom_module_action (Gv v)
                                   (free_module k {i | i < n})
                                   (\g. rb (iv v g)) (\g. rb (iv v g)))
                                1 (iv v) (\x. x) x IN
                              {right_coset
                                (subgroup_generated
                                  (FST(group_cochains (Gv v)
                                     (hom_module k
                                        (free_module k {i | i < n},
                                         free_module k {i | i < n})) 1))
                                  (group_continuous_cocycles (Gv v) (topv v)
                                     (hom_module k
                                        (free_module k {i | i < n},
                                         free_module k {i | i < n}))
                                     (hom_module_action (Gv v)
                                        (free_module k {i | i < n})
                                        (\g. rb (iv v g)) (\g. rb (iv v g)))
                                     1))
                                (group_continuous_coboundaries (Gv v) (topv v)
                                   (hom_module k
                                      (free_module k {i | i < n},
                                       free_module k {i | i < n}))
                                   (hom_module_action (Gv v)
                                      (free_module k {i | i < n})
                                      (\g. rb (iv v g)) (\g. rb (iv v g)))
                                   1)
                                (RESTRICTION (group_tuples (Gv v) 1)
                                   (\t. c(t 0))) |c|
                               c IN Lt v}} /\
                !z. z IN group_continuous_cocycles G top
                           (trace_zero_module k (free_module k {i | i < n}))
                           (hom_module_action G (free_module k {i | i < n})
                              rb rb) 1
                    ==> f (right_coset
                            (subgroup_generated
                              (FST(group_cochains G
                                 (trace_zero_module k
                                    (free_module k {i | i < n})) 1))
                              (group_continuous_cocycles G top
                                 (trace_zero_module k
                                    (free_module k {i | i < n}))
                                 (hom_module_action G
                                    (free_module k {i | i < n}) rb rb) 1))
                            (group_continuous_coboundaries G top
                               (trace_zero_module k
                                  (free_module k {i | i < n}))
                               (hom_module_action G
                                  (free_module k {i | i < n}) rb rb) 1) z) =
                        right_coset
                         (subgroup_generated
                           (FST(group_cochains G
                              (hom_module k (free_module k {i | i < n},
                                             free_module k {i | i < n})) 1))
                           (group_continuous_cocycles G top
                              (hom_module k (free_module k {i | i < n},
                                             free_module k {i | i < n}))
                              (hom_module_action G
                                 (free_module k {i | i < n}) rb rb) 1))
                         (group_continuous_coboundaries G top
                            (hom_module k (free_module k {i | i < n},
                                           free_module k {i | i < n}))
                            (hom_module_action G
                               (free_module k {i | i < n}) rb rb) 1) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group G (top:H topology)` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`] TRACE_ZERO_ADJOINT_FREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. v IN S
        ==> topological_group ((Gv:W->E group) v) (topv v) /\
            discrete_group_module k (Gv v) (topv v)
              (free_module (k:K ring) {i:num | i < n})
              (\g. (rb:H->(num->K)->num->K) ((iv:W->E->H) v g))`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:W` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `topological_group ((Gv:W->E group) v) (topv v)`
    ASSUME_TAC THENL [ASM_SMT_TAC[profinite_group]; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
    MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC SELMER_CLASSES_BIJ THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:(num->H)->(num->K)->num->K` THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`z:(num->H)->(num->K)->num->K`;
      `z':(num->H)->(num->K)->num->K`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `z':(num->H)->(num->K)->num->K`]
      GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO) THEN
    MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `z:(num->H)->(num->K)->num->K`]
      GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`; `top:H topology`;
      `hom_module (k:K ring) (free_module k {i:num | i < n},free_module k {i |
      i < n})`;
      `hom_module_action (G:H group) (free_module k {i | i < n})
      (rb:H->(num->K)->num->K) rb`;
                   `z:(num->H)->(num->K)->num->K`;
                     `z':(num->H)->(num->K)->num->K`]
                     GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ) THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`; `top:H topology`;
      `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`;
      `hom_module_action (G:H group) (free_module k {i | i < n})
      (rb:H->(num->K)->num->K) rb`;
                   `z:(num->H)->(num->K)->num->K`;
                     `z':(num->H)->(num->K)->num->K`]
                     GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[group_div; product_module; PRODUCT_GROUP; FST;
             trace_zero_module; SUBGROUP_GENERATED];
    X_GEN_TAC `y:((num->H)->(num->K)->num->K)->bool` THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`; `top:H topology`;
      `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`;
      `hom_module_action (G:H group) (free_module k {i | i < n})
      (rb:H->(num->K)->num->K) rb`;
                   `1`] CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`z:(num->H)->(num->K)->num->K`; `v:W`] THEN
      STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `topological_group:E group->E topology->bool`))
        (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `profinite_group:E group->E topology->bool`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(Gv:W->E group) v`; `(topv:W->E topology) v`; `n:num`;
                   `k:K ring`;
                   `\g. (rb:H->(num->K)->num->K) ((iv:W->E->H) v g)`]
      TRACE_ZERO_ADJOINT_FREE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(Gv:W->E group) v`; `(topv:W->E topology) v`; `n:num`;
                   `k:K ring`;
                   `\g. (rb:H->(num->K)->num->K) ((iv:W->E->H) v g)`;
                   `(Lt:W->(E->(num->K)->num->K)->bool) v`]
      TRACE_ZERO_LOCAL_CONDITION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!g f. g IN group_carrier((Gv:W->E group) v)
            ==> hom_module_action ((Gv:W->E group) v) (free_module (k:K ring)
              {i:num | i < n}) (\g. (rb:H->(num->K)->num->K) ((iv:W->E->H) v
              g)) (\g. rb (iv v g)) g f = hom_module_action (G:H group)
              (free_module (k:K ring) {i:num | i < n}) (rb:H->(num->K)->num->K)
              rb ((iv:W->E->H) v g) f`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOM_MODULE_ACTION_PULLBACK THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `z:(num->H)->(num->K)->num->K`]
      GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`; `top:H topology`;
                   `(Gv:W->E group) v`; `(topv:W->E topology) v`;
                     `hom_module (k:K ring) (free_module k {i:num | i <
                     n},free_module k {i | i < n})`;
                   `hom_module_action (G:H group) (free_module k {i | i < n})
                     (rb:H->(num->K)->num->K) rb`;
                     `hom_module_action ((Gv:W->E group) v) (free_module (k:K
                     ring) {i:num | i < n}) (\g. (rb:H->(num->K)->num->K)
                     ((iv:W->E->H) v g)) (\g. rb (iv v g))`; `(iv:W->E->H) v`;
                   `(Lt:W->(E->(num->K)->num->K)->bool) v`;
                     `z:(num->H)->(num->K)->num->K`]
      GROUP_CONTINUOUS_RESTRICTION_1_SUBGROUP) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`; `top:H topology`;
                   `(Gv:W->E group) v`; `(topv:W->E topology) v`;
                     `trace_zero_module (k:K ring) (free_module k {i:num | i <
                     n})`;
                   `hom_module_action (G:H group) (free_module k {i | i < n})
                     (rb:H->(num->K)->num->K) rb`;
                     `hom_module_action ((Gv:W->E group) v) (free_module (k:K
                     ring) {i:num | i < n}) (\g. (rb:H->(num->K)->num->K)
                     ((iv:W->E->H) v g)) (\g. rb (iv v g))`; `(iv:W->E->H) v`;
                     `{d | d IN (Lt:W->(E->(num->K)->num->K)->bool) v
                     /\ !g. g IN group_carrier((Gv:W->E group) v)
                     ==> module_trace (k:K ring) (free_module k {i:num | i <
                     n}) (d g) = ring_0 k}`; `z:(num->H)->(num->K)->num->K`]
      GROUP_CONTINUOUS_RESTRICTION_1_SUBGROUP) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN
    MATCH_MP_TAC(TAUT `q ==> (p /\ q <=> p)`) THEN
    X_GEN_TAC `g:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(iv:W->E->H) v g IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_homomorphism; SUBSET; IN_IMAGE]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

let LOCAL_CONDITIONS_SELMER_DET_TRACE_ZERO = prove
 (`!G (top:H topology) n (k:K ring) rb l (pl:L->K) (delta:H->L)
    (Gv:W->E group) topv (iv:W->E->H)
    (Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool)
    (S:W->bool).
        profinite_group G top /\ ~(ring_char k divides n) /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        residue_map (l,k) pl /\
        (!g. g IN group_carrier G ==> delta g IN ring_carrier l) /\
        (!g. g IN group_carrier G
             ==> module_det k (free_module k {i | i < n}) (rb g) =
                 pl(delta g)) /\
        (!v. v IN S
             ==> profinite_group (Gv v) (topv v) /\
                 group_homomorphism(Gv v,G) (iv v) /\
                 continuous_map (topv v,top) (iv v) /\
                 lift_condition_strict (Gv v) n k (\g. rb (iv v g)) (l,pl)
                   (Qv v) /\
                 condition_cocycles (Gv v) n k (\g. rb (iv v g)) pl (Qv v)
                 subgroup_of
                 FST(product_module (group_carrier(Gv v))
                       (\g. hom_module k (free_module k {i | i < n},
                                          free_module k {i | i < n}))) /\
                 principal_crossed_homomorphisms (Gv v)
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action (Gv v) (free_module k {i | i < n})
                      (\g. rb (iv v g)) (\g. rb (iv v g)))
                 SUBSET
                 condition_cocycles (Gv v) n k (\g. rb (iv v g)) pl (Qv v) /\
                 condition_cocycles (Gv v) n k (\g. rb (iv v g)) pl (Qv v)
                 SUBSET
                 continuous_crossed_homomorphisms (Gv v) (topv v)
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action (Gv v) (free_module k {i | i < n})
                      (\g. rb (iv v g)) (\g. rb (iv v g))))
        ==> ?f. BIJ f
                 {y | y IN group_carrier(FST(group_continuous_cohomology G top
                             (trace_zero_module k (free_module k {i | i < n}))
                             (hom_module_action G (free_module k {i | i < n})
                                rb rb) 1)) /\
                      !v. v IN S
                          ==> group_continuous_compatible_cohomology_map
                                (Gv v) (topv v)
                                (trace_zero_module k
                                   (free_module k {i | i < n}))
                                (hom_module_action (Gv v)
                                   (free_module k {i | i < n})
                                   (\g. rb (iv v g)) (\g. rb (iv v g)))
                                1 (iv v) (\x. x) y IN
                              {right_coset
                                (subgroup_generated
                                  (FST(group_cochains (Gv v)
                                     (trace_zero_module k
                                        (free_module k {i | i < n})) 1))
                                  (group_continuous_cocycles (Gv v) (topv v)
                                     (trace_zero_module k
                                        (free_module k {i | i < n}))
                                     (hom_module_action (Gv v)
                                        (free_module k {i | i < n})
                                        (\g. rb (iv v g)) (\g. rb (iv v g)))
                                     1))
                                (group_continuous_coboundaries (Gv v) (topv v)
                                   (trace_zero_module k
                                      (free_module k {i | i < n}))
                                   (hom_module_action (Gv v)
                                      (free_module k {i | i < n})
                                      (\g. rb (iv v g)) (\g. rb (iv v g)))
                                   1)
                                (RESTRICTION (group_tuples (Gv v) 1)
                                   (\t. c(t 0))) |c|
                               c IN {d | d IN condition_cocycles (Gv v) n k
                                 (\g. rb (iv v g)) pl (Qv v) /\
                                         !g. g IN group_carrier(Gv v)
                                             ==> module_trace k
                                                   (free_module k {i | i < n})
                                                   (d g) = ring_0 k}}}
                 (deformations_cond G n k rb
                    (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)
                    (\x rho. fixed_determinant G n delta x rho /\
                             family_condition S
                               (\v. restriction_condition (iv v) (Qv v))
                               x rho /\
                             kernel_condition G n
                               {h | h subgroup_of G /\ open_in top h}
                               x rho)) /\
                !z. z IN group_continuous_cocycles G top
                           (trace_zero_module k (free_module k {i | i < n}))
                           (hom_module_action G (free_module k {i | i < n})
                              rb rb) 1
                    ==> f (right_coset
                            (subgroup_generated
                              (FST(group_cochains G
                                 (trace_zero_module k
                                    (free_module k {i | i < n})) 1))
                              (group_continuous_cocycles G top
                                 (trace_zero_module k
                                    (free_module k {i | i < n}))
                                 (hom_module_action G
                                    (free_module k {i | i < n}) rb rb) 1))
                            (group_continuous_coboundaries G top
                               (trace_zero_module k
                                  (free_module k {i | i < n}))
                               (hom_module_action G
                                  (free_module k {i | i < n}) rb rb) 1) z) =
                        deformation_class G n k rb (dual_numbers_ring k) FST
                          (tangent_lift n k rb
                             (RESTRICTION (group_carrier G)
                                (\g. z(\i. g))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
                 `delta:H->L`; `Gv:W->E group`; `topv:W->E topology`;
                 `iv:W->E->H`;
                 `Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->
                     (E->(num->K#K)->num->K#K)->bool`;
                 `S:W->bool`] LOCAL_CONDITIONS_SELMER_DET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f1:(((num->H)->(num->K)->num->K)->bool)->
       (H->(num->K#K)->num->K#K)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:K ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RESIDUE_MAP_FIELD]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
    `rb:H->(num->K)->num->K`; `Gv:W->E group`; `topv:W->E topology`;
    `iv:W->E->H`;
    `\v. condition_cocycles ((Gv:W->E group) v) n (k:K ring)
           (\g. (rb:H->(num->K)->num->K) ((iv:W->E->H) v g)) (pl:L->K)
           ((Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->
                (E->(num->K#K)->num->K#K)->bool) v)`;
    `S:W->bool`] LOCAL_CONDITIONS_SELMER_TRACE_ZERO)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f2:(((num->H)->(num->K)->num->K)->bool)->
       ((num->H)->(num->K)->num->K)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `(f1:(((num->H)->(num->K)->num->K)->bool)->
        (H->(num->K#K)->num->K#K)->bool) o
    (f2:(((num->H)->(num->K)->num->K)->bool)->
        ((num->H)->(num->K)->num->K)->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(prove
     (`!(f:A->B) (g:B->C) s t u. BIJ f s t /\ BIJ g t u ==> BIJ (g o f) s u`,
      REWRITE_TAC[BIJ; INJ; SURJ; o_THM] THEN MESON_TAC[])) THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `z:(num->H)->(num->K)->num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `z:(num->H)->(num->K)->num->K`]
      GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[o_THM]]);;
