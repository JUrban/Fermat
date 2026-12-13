(* ========================================================================= *)
(* The residual Galois representation of a weight one eigenform, from the    *)
(* Galois representations attached to eigenforms of weight two.              *)
(*                                                                           *)
(* LT_RESIDUAL_DS_OF_EIGENFORM_GALOIS_REP: for every field qb and every      *)
(* field kf, the statement lt_residual_ds_hyp qb kf of                       *)
(* FLT/ltresidual.ml                                                         *)
(* (a normalized cusp form of weight one on Gamma_1(N) that satisfies the    *)
(* Hecke relations with a Dirichlet character eps at the primes not dividing *)
(* N, with coefficients and character values in a ring R that maps to the    *)
(* finite field kf by ph, has a residual representation over kf, unramified  *)
(* at the primes p not dividing N with p not 0 in kf, with trace             *)
(* ph(qcoefficient (&1) g p) and determinant ph(eps p) at the Frobenius      *)
(* elements there) holds: it follows from the Galois representations of the  *)
(* eigenforms of weight two with values in complete discrete valuation       *)
(* rings (DS_RESIDUAL_REP_OF_WEIGHT_TWO_EIGENFORM).                          *)
(*                                                                           *)
(* The proof joins the two halves of the reduction:                          *)
(* DS_WEIGHT_TWO_EIGENFORM_OF_WEIGHT_ONE of FLT/rds_weightraise.ml           *)
(* gives a level M whose primes are those of N and the characteristic of kf, *)
(* an eigenform f of weight two on Gamma_1(M) with a character eta, and a    *)
(* homomorphism ph' with ph'(qcoefficient (&1) f p) = ph(qcoefficient (&1) g *)
(* p) and ph'(eta p) * p = ph(eps p) at the primes p not dividing M;         *)
(* DS_RESIDUAL_REP_OF_WEIGHT_TWO_EIGENFORM of FLT/rds_residual.ml gives      *)
(* the representation, with trace ph'(qcoefficient (&1) f p) and determinant *)
(* ph'(eta p) * p. The three clauses on eps in lt_residual_ds_hyp are        *)
(* dirichlet_character N eps unfolded.                                       *)
(*                                                                           *)
(* Loading. FLT/rds_residual.ml comes first (its chain is read as in a       *)
(* fresh load of that file), then FLT/rds_weightraise.ml (it sets the        *)
(* priorities for the files that only it needs), then the chain of           *)
(* FLT/ltresidual.ml. Many files of that chain set no numeral                *)
(* priorities of their own; so those of them after which the priorities      *)
(* change are loaded by needs lines of their own, in the order in which      *)
(* FLT/ltresidual.ml reads them, and before each group the priorities        *)
(* are set to the state in which a fresh load of FLT/ltlinesproof.ml         *)
(* (the file of the top theorem, which loads FLT/ltresidual.ml) reads        *)
(* the group: real, num, complex, int (real on top) before                   *)
(* 100/inclusion_exclusion.ml, FLT/measurespace.ml,                          *)
(* FLT/localfield_galois.ml and FLT/mf_weightone.ml; num, real,              *)
(* complex, int before FLT/eigensystem.ml and FLT/cinfinity.ml;              *)
(* real, complex, num, int before FLT/mf_gamma1deplete.ml.                   *)
(* type_invention_error is switched off before every needs line and put      *)
(* back after the last one. For its own text the file calls prioritize_num,  *)
(* _real, _complex (the complex numbers on top) with type_invention_error on *)
(* and restores the interface and the flag at the end.                       *)
(* ========================================================================= *)

let rds_ltresidual_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/rds_residual.ml";;
type_invention_error := false;;
needs "FLT/rds_weightraise.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "100/inclusion_exclusion.ml";;
type_invention_error := false;;
needs "Probability/measure.ml";;
type_invention_error := false;;
needs "Library/rstc.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/measurespace.ml";;
type_invention_error := false;;
needs "FLT/automorphic.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/eigensystem.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_galois.ml";;
type_invention_error := false;;
needs "FLT/idele_frobenius.ml";;
type_invention_error := false;;
needs "FLT/cyclotomic_reciprocity.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/cinfinity.ml";;
type_invention_error := false;;
needs "FLT/adele_l2box.ml";;
type_invention_error := false;;
needs "FLT/ratidele.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/cuspdescent.ml";;
type_invention_error := false;;
needs "FLT/cuspheckedescent.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_weightone.ml";;
type_invention_error := false;;
needs "FLT/ltresidual.ml";;
type_invention_error := rds_ltresidual_saved_tie;;

let rds_ltresidual_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* lt_residual_ds_hyp qb kf, from the Galois representations of the          *)
(* eigenforms of weight two.                                                 *)
(* ------------------------------------------------------------------------- *)

let LT_RESIDUAL_DS_OF_EIGENFORM_GALOIS_REP = prove
 (`!(qb:A ring) (kf:K ring).
    !N (eps:num->complex) (g:complex->complex) (R:complex->bool)
      (phi:complex->K).
      let Q0 = subfield_generated qb {} in
      field qb /\ ring_char qb = 0 /\ algebraically_closed_field qb /\
      algebraic_extension(Q0,qb) I /\
      ~(N = 0) /\
      (!n. eps(n + N) = eps n) /\
      (!n. eps n = Cx(&0) <=> ~coprime(n,N)) /\
      (!m n. eps(m * n) = eps m * eps n) /\
      cusp_form 1 (congruence_subgroup_1 N) g /\
          qcoefficient (&1) g 1 = Cx(&1) /\
      (!p n. prime p /\ ~(p divides N)
             ==> qcoefficient (&1) g (p * n) +
                 eps p * (if p divides n then qcoefficient (&1) g (n DIV p)
                          else Cx(&0)) =
                 qcoefficient (&1) g p * qcoefficient (&1) g n) /\
      R subring_of complex_ring /\
      (!p. prime p /\ ~(p divides N) ==> qcoefficient (&1) g p IN R) /\
      (!n. eps n IN R) /\
      field kf /\ FINITE(ring_carrier kf) /\
      ring_homomorphism(subring_generated complex_ring R,kf) phi
      ==> ?r:(A->A)->K^2^2.
            residual_galois_rep (Q0,qb) I kf r /\
            !p. prime p /\ ~(p divides N) /\
                ~(ring_of_num kf p = ring_0 kf)
                ==> galois_rep_unramified_at (Q0,qb) I
                      (general_linear_group kf) r p /\
                    !v m f. valuation_lies_over qb (v,m) p /\
                            is_frobenius_at (Q0,qb) I (v,m) p f
                            ==> ring_matrix_trace kf (r f) =
                                phi(qcoefficient (&1) g p) /\
                                ring_matrix_det kf (r f) = phi(eps p)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`N:num`; `eps:num->complex`; `gw:complex->complex`; `R:complex->bool`;
    `ph:complex->K`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `dirichlet_character N eps` ASSUME_TAC THENL
   [REWRITE_TAC[dirichlet_character] THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `eps:num->complex`; `gw:complex->complex`; `R:complex->bool`;
    `kf:K ring`; `ph:complex->K`]
   DS_WEIGHT_TWO_EIGENFORM_OF_WEIGHT_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `chi:num->complex`
   (X_CHOOSE_THEN `f:complex->complex` (X_CHOOSE_THEN `R':complex->bool`
     (X_CHOOSE_THEN `ph':complex->K` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `kf:K ring`; `M:num`; `chi:num->complex`;
    `f:complex->complex`; `R':complex->bool`; `ph':complex->K`]
   DS_RESIDUAL_REP_OF_WEIGHT_TWO_EIGENFORM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:(A->A)->K^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fr")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p divides M)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "fr" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := rds_ltresidual_saved_interface;;
type_invention_error := rds_ltresidual_saved_tie;;
