(* ========================================================================= *)
(* Boston-Lenstra-Ribet blocks in the m-torsion of a Hecke module from the   *)
(* Frobenius quadratic relation and Frobenius density. Let (G,e) be a module *)
(* over hecke_alg with an action act                                         *)
(* of a group commuting with the Hecke action and m a maximal ideal. The     *)
(* m-torsion hecke_torsion (G,e) m is a Galois-stable submodule and a        *)
(* module over k = hecke_alg/m by the coset action (coset_action e,          *)
(* modules.ml). If rho is an irreducible odd 2-dimensional representation    *)
(* over k and every element sg satisfies sg^2 - t sg + d = 0 on the          *)
(* m-torsion for lifts t, d of the trace and determinant of rho sg, and      *)
(* the m-torsion is not zero, then k^2 embeds into G equivariantly with      *)
(* image in the m-torsion (EXISTS_EMBEDDING_OF_IRREDUCIBLE_OF_ODD,           *)
(* blrembedding.ml). With the Cayley-Hamilton relation from the Frobenius    *)
(* quadratic relation and density (modcurve_cayleydense.ml) this gives       *)
(* the BLR block theorem. The embedding is a group homomorphism from the     *)
(* additive group of k^2. No new constants.                                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/galois.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/representations.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_cayleydense.ml";;
needs "FLT/blrembedding.ml";;
type_invention_error := true;;

let modcurve_blrblock_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A group module over r whose scalars in the ideal j act trivially is a     *)
(* group module over r/j by the coset action.                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_COSET_ACTION = prove
 (`!r (G:K group) (V:B group) (e:A->B->B) (act:K->B->B) j.
        group_module r G (V,e) act /\ ring_ideal r j /\
        (!a x. a IN j /\ x IN group_carrier V ==> e a x = group_id V)
        ==> group_module (quotient_ring r j) G (V,coset_action e) act`,
  REWRITE_TAC[group_module; FST] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_COSET_ACTION] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COSET_ACTION THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The m-torsion of a Hecke module with a commuting group action: a          *)
(* stable submodule and a group module over hecke_alg/m.                     *)
(* ------------------------------------------------------------------------- *)

let HECKE_TORSION_QUOTIENT_MODULE = prove
 (`!(Gal:K group) (G:B group) (e:((num->num)->int)->B->B) (act:K->B->B) m.
        group_module hecke_alg Gal (G,e) act /\ ring_ideal hecke_alg m
        ==> group_submodule hecke_alg Gal (G,e) act (hecke_torsion (G,e) m) /\
            group_module (quotient_ring hecke_alg m) Gal
              (subgroup_generated G (hecke_torsion (G,e) m),coset_action e)
              act /\
            (!t x. t IN ring_carrier hecke_alg /\
                   x IN hecke_torsion (G,e) m
                   ==> coset_action e (ring_coset hecke_alg m t) x = e t x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. t IN m ==> t IN ring_carrier hecke_alg` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module hecke_alg (G:B group,e) /\
    (!g x. g IN group_carrier (Gal:K group) /\ x IN group_carrier G
           ==> (act:K->B->B) g x IN group_carrier G) /\
    (!g x t. g IN group_carrier Gal /\ x IN group_carrier G /\
             (!t. t IN m ==> e t x = group_id G) /\ t IN m
             ==> e t (act g x) = group_id G)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[FST; SND] o
      MATCH_MP GROUP_MODULE_ACTION) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`g:K`; `t:(num->num)->int`; `x:B`] th)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x t. a IN ring_carrier hecke_alg /\ x IN group_carrier (G:B group) /\
            t IN m
            ==> e t (e a x) = e (ring_mul hecke_alg t a) x`
  ASSUME_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule hecke_alg (Gal:K group) (G,e) (act:K->B->B)
     (hecke_torsion (G:B group,e) m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule; submodule; subgroup_of; hecke_torsion;
                SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC(map (fun th -> MATCH_MP th
      (ASSUME `module hecke_alg (G:B group,e:((num->num)->int)->B->B)`))
      [MODULE_SMUL_ID; MODULE_SMUL_INV; MODULE_SMUL_MUL; MODULE_SMUL] @
     [GROUP_ID; GROUP_INV; GROUP_MUL; GROUP_INV_ID; GROUP_MUL_LID;
      IN_RING_IDEAL_RMUL]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`hecke_alg`; `Gal:K group`;
                 `(G:B group,e:((num->num)->int)->B->B)`; `act:K->B->B`;
                 `hecke_torsion (G:B group,e) m`]
    GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_COSET_ACTION THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN
    SIMP_TAC[hecke_torsion; IN_ELIM_THM];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COSET_ACTION_RING_COSET THEN
    EXISTS_TAC `G:B group` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[hecke_torsion; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An embedding of k^2 into the m-torsion from the Cayley-Hamilton           *)
(* relation on the m-torsion.                                                *)
(* ------------------------------------------------------------------------- *)

let EXISTS_BLR_BLOCK_OF_CAYLEY_HAMILTON_OF_NE_BOT = prove
 (`!(Gal:K group) (G:B group) (e:((num->num)->int)->B->B) (act:K->B->B) m
    (rho:K->(((num->num)->int)->bool)^2^2) c.
        group_module hecke_alg Gal (G,e) act /\ maximal_ideal hecke_alg m /\
        (!g. g IN group_carrier Gal
             ==> ring_matrix (quotient_ring hecke_alg m) (rho g)) /\
        (!s t. s IN group_carrier Gal /\ t IN group_carrier Gal
               ==> rho(group_mul Gal s t) =
                   ring_matrix_mul (quotient_ring hecke_alg m) (rho s)
                     (rho t)) /\
        (!W. submodule (quotient_ring hecke_alg m)
               (ring_vector_module (quotient_ring hecke_alg m)) W /\
             (!g x. g IN group_carrier Gal /\ x IN W
                    ==> ring_matrix_vector_mul (quotient_ring hecke_alg m)
                          (rho g) x IN W)
             ==> W = {group_id(FST(ring_vector_module
                                     (quotient_ring hecke_alg m)))} \/
                 W = group_carrier(FST(ring_vector_module
                                         (quotient_ring hecke_alg m)))) /\
        c IN group_carrier Gal /\
        ring_matrix_mul (quotient_ring hecke_alg m) (rho c) (rho c) =
        ring_matrix_1 (quotient_ring hecke_alg m) /\
        ring_matrix_det (quotient_ring hecke_alg m) (rho c) =
        ring_neg (quotient_ring hecke_alg m)
          (ring_1 (quotient_ring hecke_alg m)) /\
        ~(ring_of_num (quotient_ring hecke_alg m) 2 =
          ring_0 (quotient_ring hecke_alg m)) /\
        (!sg x. sg IN group_carrier Gal /\ x IN hecke_torsion (G,e) m
                ==> !t d. t IN ring_carrier hecke_alg /\
                          d IN ring_carrier hecke_alg /\
                          ring_coset hecke_alg m t =
                          ring_matrix_trace (quotient_ring hecke_alg m)
                            (rho sg) /\
                          ring_coset hecke_alg m d =
                          ring_matrix_det (quotient_ring hecke_alg m)
                            (rho sg)
                          ==> group_mul G
                                (group_div G (act sg (act sg x))
                                   (e t (act sg x)))
                                (e d x) =
                              group_id G) /\
        ~(hecke_torsion (G,e) m = {group_id G})
        ==> ?emb. group_homomorphism
                    (FST(ring_vector_module (quotient_ring hecke_alg m)),G)
                    emb /\
                  (!x y. ring_vector (quotient_ring hecke_alg m) x /\
                         ring_vector (quotient_ring hecke_alg m) y /\
                         emb x = emb y
                         ==> x = y) /\
                  (!g x. g IN group_carrier Gal /\
                         ring_vector (quotient_ring hecke_alg m) x
                         ==> emb(ring_matrix_vector_mul
                                   (quotient_ring hecke_alg m) (rho g) x) =
                             act g (emb x)) /\
                  (!x. ring_vector (quotient_ring hecke_alg m) x
                       ==> emb x IN hecke_torsion (G,e) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `field(quotient_ring hecke_alg m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `module hecke_alg (G:B group,e)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`Gal:K group`; `G:B group`; `e:((num->num)->int)->B->B`;
                 `act:K->B->B`; `m:((num->num)->int)->bool`]
    HECKE_TORSION_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `(!w. w IN hecke_torsion (G:B group,e) m ==> w IN group_carrier G) /\
    (!g w. g IN group_carrier Gal /\ w IN hecke_torsion (G,e) m
           ==> (act:K->B->B) g w IN hecke_torsion (G,e) m)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_submodule]) THEN
    ASM_SIMP_TAC[] THEN SIMP_TAC[hecke_torsion; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u1 u2 u3. u1 IN group_carrier G /\ u2 IN group_carrier G /\
            u3 IN group_carrier G /\
            group_mul G (group_div G u1 u2) u3 = group_id G
            ==> group_mul G u1 u3 = (u2:B)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `group_mul G (group_div G u1 u2) u3 = group_id (G:B group)` THEN
    ASM_SIMP_TAC[GROUP_RULE
     `!G u1 u2 u3:B. u1 IN group_carrier G /\ u2 IN group_carrier G /\
                  u3 IN group_carrier G
                  ==> (group_mul G (group_div G u1 u2) u3 = group_id G <=>
                       group_div G u1 u2 = group_div G (group_id G) u3)`] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ_DIV; GROUP_ID; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g w. g IN group_carrier Gal /\ w IN hecke_torsion (G,e) m
          ==> group_mul G ((act:K->B->B) g (act g w))
                (coset_action e
                  (ring_matrix_det (quotient_ring hecke_alg m)
                     ((rho:K->(((num->num)->int)->bool)^2^2) g)) w) =
              coset_action e
                (ring_matrix_trace (quotient_ring hecke_alg m) (rho g))
                (act g w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_det (quotient_ring hecke_alg m)
        ((rho:K->(((num->num)->int)->bool)^2^2) g) IN
      ring_carrier(quotient_ring hecke_alg m) /\
      ring_matrix_trace (quotient_ring hecke_alg m) (rho g) IN
      ring_carrier(quotient_ring hecke_alg m)`
    MP_TAC THENL
     [REWRITE_TAC[RING_MATRIX_DET; ring_matrix_trace; RING_SUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:(num->num)->int` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `t:(num->num)->int` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:K`; `w:B`] o check
     (fun th -> can (find_term ((=) `group_div:B group->B->B->B`))
                    (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`t:(num->num)->int`; `d:(num->num)->int`]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(act:K->B->B) g w IN hecke_torsion (G,e) m /\
                  w IN group_carrier G /\ act g w IN group_carrier G /\
                  act g (act g w) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
     (ASSUME `module hecke_alg (G:B group,e:((num->num)->int)->B->B)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `?v. v IN hecke_torsion (G:B group,e) m /\ ~(v = group_id G)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    UNDISCH_TAC `~(hecke_torsion (G:B group,e) m = {group_id G})` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring hecke_alg m`; `Gal:K group`;
                 `subgroup_generated (G:B group) (hecke_torsion (G,e) m)`;
                 `coset_action (e:((num->num)->int)->B->B)`; `act:K->B->B`;
                 `rho:K->(((num->num)->int)->bool)^2^2`; `c:K`]
    EXISTS_EMBEDDING_OF_IRREDUCIBLE_OF_ODD) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `emb:(((num->num)->int)->bool)^2->B`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `emb:(((num->num)->int)->bool)^2->B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[ring_vector_module; module_homomorphism]) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ; ring_vector_module] THEN
  SIMP_TAC[FST; RING_VECTOR_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The BLR block theorem: Cayley-Hamilton from the Frobenius quadratic       *)
(* relation and Frobenius density, then the embedding.                       *)
(* ------------------------------------------------------------------------- *)

let EXISTS_BLR_BLOCK_OF_FROBENIUS_QUADRATIC_OF_DENSE = prove
 (`!(K:C ring) (G:B group) (e:((num->num)->int)->B->B) (act:(C->C)->B->B)
    (N:num) (p:num) (m:((num->num)->int)->bool)
    (rho:(C->C)->(((num->num)->int)->bool)^2^2) (s:num->bool) c.
        group_module hecke_alg
          (galois_group(subfield_generated K {},K) I) (G,e) act /\
        maximal_ideal hecke_alg m /\
        ring_of_num hecke_alg p IN m /\
        group_homomorphism
         (galois_group(subfield_generated K {},K) I,
          general_linear_group(quotient_ring hecke_alg m)) rho /\
        (!W. submodule (quotient_ring hecke_alg m)
               (ring_vector_module (quotient_ring hecke_alg m)) W /\
             (!g x. g IN group_carrier
                          (galois_group(subfield_generated K {},K) I) /\
                    x IN W
                    ==> ring_matrix_vector_mul (quotient_ring hecke_alg m)
                          (rho g) x IN W)
             ==> W = {group_id(FST(ring_vector_module
                                     (quotient_ring hecke_alg m)))} \/
                 W = group_carrier(FST(ring_vector_module
                                         (quotient_ring hecke_alg m)))) /\
        c IN group_carrier
               (galois_group(subfield_generated K {},K) I) /\
        ring_matrix_mul (quotient_ring hecke_alg m) (rho c) (rho c) =
        ring_matrix_1 (quotient_ring hecke_alg m) /\
        ring_matrix_det (quotient_ring hecke_alg m) (rho c) =
        ring_neg (quotient_ring hecke_alg m)
          (ring_1 (quotient_ring hecke_alg m)) /\
        ~(ring_of_num (quotient_ring hecke_alg m) 2 =
          ring_0 (quotient_ring hecke_alg m)) /\
        torsion_frobenius_quadratic (subfield_generated K {},K) I N p
          (G,e) act /\
        (!l. prime l /\ ~(l IN s) ==> ~(l divides N * p)) /\
        (!l v w f. prime l /\ ~(l IN s) /\ valuation_lies_over K (v,w) l /\
                   is_frobenius_at (subfield_generated K {},K) I
                     (v,w) l f
                   ==> ring_coset hecke_alg m (hecke_gen l) =
                       ring_matrix_trace (quotient_ring hecke_alg m)
                         (rho f) /\
                       ring_coset hecke_alg m (ring_of_num hecke_alg l) =
                       ring_matrix_det (quotient_ring hecke_alg m)
                         (rho f)) /\
        frobenius_power_dense K s
         {g | g IN group_carrier
                     (galois_group(subfield_generated K {},K) I) /\
              rho g =
              group_id(general_linear_group(quotient_ring hecke_alg m)) /\
              !y. y IN hecke_torsion (G,e) m ==> act g y = y} /\
        ~(hecke_torsion (G,e) m = {group_id G})
        ==> ?emb. group_homomorphism
                    (FST(ring_vector_module (quotient_ring hecke_alg m)),G)
                    emb /\
                  (!x y. ring_vector (quotient_ring hecke_alg m) x /\
                         ring_vector (quotient_ring hecke_alg m) y /\
                         emb x = emb y
                         ==> x = y) /\
                  (!g x. g IN group_carrier
                               (galois_group
                                 (subfield_generated K {},K) I) /\
                         ring_vector (quotient_ring hecke_alg m) x
                         ==> emb(ring_matrix_vector_mul
                                   (quotient_ring hecke_alg m) (rho g) x) =
                             act g (emb x)) /\
                  (!x. ring_vector (quotient_ring hecke_alg m) x
                       ==> emb x IN hecke_torsion (G,e) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier
               (galois_group(subfield_generated K {},K) I)
         ==> ring_matrix (quotient_ring hecke_alg m)
               ((rho:(C->C)->(((num->num)->int)->bool)^2^2) g)) /\
    (!x y. x IN group_carrier
                 (galois_group(subfield_generated K {},K) I) /\
           y IN group_carrier
                 (galois_group(subfield_generated K {},K) I)
           ==> rho(group_mul
                     (galois_group(subfield_generated K {},K) I)
                     x y) =
               ring_matrix_mul (quotient_ring hecke_alg m) (rho x) (rho y))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (can (term_match [] `group_homomorphism (G,H) (f:A->B)`) o
             concl)) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:C ring`; `G:B group`; `e:((num->num)->int)->B->B`;
                 `act:(C->C)->B->B`; `N:num`; `p:num`;
                 `m:((num->num)->int)->bool`;
                 `rho:(C->C)->(((num->num)->int)->bool)^2^2`;
                 `s:num->bool`]
    CAYLEY_HAMILTON_FORALL_OF_FROBENIUS_QUADRATIC_OF_DENSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC EXISTS_BLR_BLOCK_OF_CAYLEY_HAMILTON_OF_NE_BOT THEN
  EXISTS_TAC `c:C->C` THEN ASM_REWRITE_TAC[]);;

prioritize_real();;
the_interface := modcurve_blrblock_saved_interface;;
