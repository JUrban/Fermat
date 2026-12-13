(* ========================================================================== *)
(* Cayley-Hamilton on the m-torsion of a Hecke module from the Frobenius     *)
(* quadratic relation and Frobenius density. Let (G,e) be a module over      *)
(* hecke_alg with an action act of the absolute Galois group commuting       *)
(* with the Hecke action, m an ideal containing p and rho a 2-dimensional    *)
(* representation over hecke_alg/m.                                          *)
(* If every Frobenius element at l outside s satisfies s^2 - T_l s + l = 0    *)
(* on the p-power torsion, rho has trace T_l + m and determinant l + m at     *)
(* these Frobenius elements, and the Frobenius powers are dense for the       *)
(* common kernel of rho and of the action on the m-torsion, then every sg     *)
(* satisfies sg^2 - t sg + d = 0 on the m-torsion for t, d in the trace       *)
(* and determinant cosets of rho sg.                                          *)
(*                                                                            *)
(* The Galois group of K over its prime field is as in frobpowerdense.ml     *)
(* (galois_group(subfield_generated K {},K) I); the module (G,e) with its    *)
(* action act is group_module hecke_alg over that group; the Frobenius       *)
(* quadratic relation is torsion_frobenius_quadratic                         *)
(* (modcurve_specialization.ml); the m-torsion is hecke_torsion              *)
(* (modcurve_eisannihil.ml); rho is a group homomorphism into                *)
(* general_linear_group(quotient_ring hecke_alg m); the common kernel of rho *)
(* and of the action on the m-torsion is the set of g with rho g = 1 that    *)
(* fix the m-torsion pointwise; the valuation ring is the pair (v,w).        *)
(* The proof applies MTORSION_GALOIS_QUADRATIC_OF_FROBENIUS_DENSE             *)
(* (blrfrobenius.ml) with the Frobenius predicate of valuation_lies_over      *)
(* and is_frobenius_at.                                                       *)
(* ========================================================================== *)

let modcurve_cayleydense_saved_interface = !the_interface;;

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
needs "FLT/blrfrobenius.ml";;
needs "FLT/modcurve_specialization.ml";;
needs "FLT/frobpowerdense.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Cayley-Hamilton from the Frobenius quadratic and density.                 *)
(* ------------------------------------------------------------------------- *)
let CAYLEY_HAMILTON_FORALL_OF_FROBENIUS_QUADRATIC_OF_DENSE = prove
 (`!(K:C ring) (G:B group) (e:((num->num)->int)->B->B) (act:(C->C)->B->B)
    (N:num) (p:num) (m:((num->num)->int)->bool)
    (rho:(C->C)->(((num->num)->int)->bool)^2^2) (s:num->bool).
        group_module hecke_alg
          (galois_group(subfield_generated K {},K) I) (G,e) act /\
        ring_ideal hecke_alg m /\ ring_of_num hecke_alg p IN m /\
        group_homomorphism
          (galois_group(subfield_generated K {},K) I,
           general_linear_group(quotient_ring hecke_alg m)) rho /\
        torsion_frobenius_quadratic (subfield_generated K {},K) I
          N p (G,e) act /\
        (!l. prime l /\ ~(l IN s) ==> ~(l divides N * p)) /\
        (!l v w f.
            prime l /\ ~(l IN s) /\ valuation_lies_over K (v,w) l /\
            is_frobenius_at (subfield_generated K {},K) I (v,w) l f
            ==> ring_coset hecke_alg m (hecke_gen l) =
                ring_matrix_trace (quotient_ring hecke_alg m) (rho f) /\
                ring_coset hecke_alg m (ring_of_num hecke_alg l) =
                ring_matrix_det (quotient_ring hecke_alg m) (rho f)) /\
        frobenius_power_dense K s
          {g | g IN group_carrier
                      (galois_group(subfield_generated K {},K) I) /\
               rho g =
               group_id(general_linear_group(quotient_ring hecke_alg m)) /\
               !y. y IN hecke_torsion (G,e) m ==> act g y = y}
        ==> !sg x.
              sg IN group_carrier
                      (galois_group(subfield_generated K {},K) I) /\
              x IN hecke_torsion (G,e) m
              ==> !t d.
                    t IN ring_carrier hecke_alg /\
                    d IN ring_carrier hecke_alg /\
                    ring_coset hecke_alg m t =
                    ring_matrix_trace (quotient_ring hecke_alg m) (rho sg) /\
                    ring_coset hecke_alg m d =
                    ring_matrix_det (quotient_ring hecke_alg m) (rho sg)
                    ==> group_mul G
                          (group_div G (act sg (act sg x)) (e t (act sg x)))
                          (e d x) = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`sg:C->C`; `x:B`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`t:(num->num)->int`; `d:(num->num)->int`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST] o
    GEN_REWRITE_RULE I [group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL
   [`hecke_alg`; `m:((num->num)->int)->bool`;
    `galois_group(subfield_generated K {},K) (I:C->C)`;
    `G:B group`; `e:((num->num)->int)->B->B`; `act:(C->C)->B->B`;
    `rho:(C->C)->(((num->num)->int)->bool)^2^2`;
    `\l:num. if prime l then hecke_gen l else ring_0 hecke_alg`;
    `\(l:num) (f:C->C). ?v w. valuation_lies_over (K:C ring) (v,w) l /\
        is_frobenius_at (subfield_generated K {},K) (I:C->C)
          (v,w) l f`;
    `s:num->bool`; `p:num`] MTORSION_GALOIS_QUADRATIC_OF_FROBENIUS_DENSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
      REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        REWRITE_RULE[torsion_frobenius_quadratic] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
          "torsion_frobenius_quadratic" with Failure _ -> false)) THEN
      ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `f:C->C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `f:C->C` o
        REWRITE_RULE[frobenius_power_dense] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
          "frobenius_power_dense" with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; IN_ELIM_THM; hecke_torsion] THEN
      MAP_EVERY X_GEN_TAC
       [`l:num`; `v:C->bool`; `w:C->bool`; `u:C->C`; `g:C->C`; `n:num`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(u:C->C) IN group_carrier
          (galois_group(subfield_generated K {},K) I)`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [is_frobenius_at] o
          check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
            "is_frobenius_at" with Failure _ -> false)) THEN
        SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`l:num`; `u:C->C`; `g:C->C`; `n:num`;
        `group_mul (galois_group(subfield_generated K {},K) I)
          (group_mul (galois_group(subfield_generated K {},K) I)
            (group_mul (galois_group(subfield_generated K {},K) I)
              (g:C->C)
              (group_pow (galois_group(subfield_generated K {},K) I)
                 (u:C->C) n))
            (group_inv (galois_group(subfield_generated K {},K) I)
              g))
          (group_inv (galois_group(subfield_generated K {},K) I)
            (f:C->C))`] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`sg:C->C`; `x:B`; `t:(num->num)->int`; `d:(num->num)->int`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hecke_torsion; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_RING_COSET_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:(C->C)->B->B) sg x IN group_carrier G /\
    act sg (act sg x) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:((num->num)->int)->B->B) t (act (sg:C->C) x) IN group_carrier G /\
    e d x IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_mul G (act (sg:C->C) (act sg x)) (e d (x:B)))
      (group_inv G ((e:((num->num)->int)->B->B) t (act sg x)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[ABELIAN_GROUP_MUL_AC; GROUP_INV];
    ASM_SIMP_TAC[GROUP_MUL_RINV]]);;

the_interface := modcurve_cayleydense_saved_interface;;
