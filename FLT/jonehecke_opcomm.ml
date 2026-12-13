(* ========================================================================== *)
(* Hecke operators at two primes commute on J_1(M) over a field k with a map *)
(* from Q: the divisor-level Hecke maps along coprime l and l' commute, by a *)
(* generic lemma on divisor correspondences along two commuting field        *)
(* endomorphisms (roof composita in a common top field, the                  *)
(* pullback-pushforward exchange and equal roof degrees from                 *)
(* FLT/jonehecke_comm.ml), applied to the q-expansion maps on the            *)
(* base-changed function fields of X_1(M) and X_1(M) INTER X_0(M l l').      *)
(*                                                                            *)
(* Theorem:                                                                  *)
(*   HECKE_OPERATOR_ONE_BAR_COMM                                             *)
(*                                                                            *)
(* General lemmas and helpers (top-level): FRAG_CMUL_LCANCEL,                *)
(* CURVE_CORRESPONDENCE_COMM_OF_ROOFS, HECKE_PIC0_ONE_BAR_HOMOMORPHISM,      *)
(* HECKE_OPERATOR_ONE_BAR_COMM_OF_DIV_COMM,                                  *)
(* EXTENSION_DEGREE_EQ_OF_EQ_TOWERS, CURVE_DIVISOR_PULLBACK_BASE_CONG,       *)
(* FIELD_EXTENSION_SUBFIELD_GENERATED_HOMOMORPHISM,                          *)
(* FIELD_EXTENSION_SUBFIELD_HOMOMORPHISM,                                    *)
(* SUBSET_RING_CARRIER_SUBFIELD_GENERATED,                                   *)
(* SUBFIELD_GENERATED_FIXED_UNION_IMAGE, MULT_EQ_OF_CANCEL_PAIRS,            *)
(* SUBFIELD_GENERATED_ROOF_CARRIER, SL2Z_COSET_REPS_OF_FINITE_COSETS,        *)
(* QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE,                              *)
(* FUNCTION_FIELD_INTERMEDIATE_FINITE,                                       *)
(* CURVE_DIVISOR_PULLBACK_PUSHFORWARD_EXCHANGE_TRANSCENDENTAL,               *)
(* CURVE_DIVISOR_PULLBACK_PUSHFORWARD_EXCHANGE_FUNCTION_FIELDS,              *)
(* CURVE_CORRESPONDENCE_FACTOR_FINRANK_TRANSCENDENTAL,                       *)
(* CURVE_CORRESPONDENCE_COMM_OF_COMMUTING_ENDOMORPHISMS,                     *)
(* GAMMA1_INTER_GAMMA0_STRETCH_INTER, GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0,     *)
(* HECKE_DIV_ONE_BAR_COMM. No new definitions.                               *)
(* ========================================================================== *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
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
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/isum.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/hensel.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/numfield.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/integrality.ml";;
needs "ANT/different.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/cyclotomic_subfield_split.ml";;
needs "Library/jacobi.ml";;
needs "ANT/gauss_sum.ml";;
needs "ANT/cyclotomic_quadratic_split.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/complex_conjugation.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/sunits.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/inertia_generators.ml";;
needs "ANT/discriminant_compositum.ml";;
needs "ANT/hermite.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/roots_of_unity.ml";;
needs "ANT/quadratic_units.ml";;
needs "ANT/stickelberger.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/sunit_rank.ml";;
needs "ANT/valuation_rank_one.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/hilbert_formula.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/frobenius_density.ml";;
needs "ANT/make.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Library/rational_field.ml";;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/algebra.ml";;
needs "Elliptic/ecgroup.ml";;
needs "Elliptic/polytop.ml";;
needs "Elliptic/ratheight.ml";;
needs "Elliptic/echeight.ml";;
needs "Elliptic/ecmorph.ml";;
needs "Elliptic/hasse.ml";;
needs "Elliptic/eccomp.ml";;
needs "Elliptic/ecend.ml";;
needs "Elliptic/qheight.ml";;
needs "Elliptic/ecqheight.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "100/green.ml";;
needs "FLT/curvecorrdegree.ml";;
needs "FLT/jonetatecomm.ml";;
needs "FLT/curvebcdegree.ml";;
needs "FLT/jonetorsion.ml";;
needs "FLT/jonehecke_comm.ml";;

let jonehecke_opcomm_saved_interface = !the_interface;;
prioritize_real();;

(* Left cancellation of a nonzero integer multiple in a free abelian group.   *)

let FRAG_CMUL_LCANCEL = prove
 (`!n (a:A frag) b. ~(n:int = &0) ==> (frag_cmul n a = frag_cmul n b <=> a =
     b)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[FRAG_EQ] THEN
  REWRITE_TAC[DEST_FRAG_CMUL; FUN_EQ_THM] THEN
      ASM_SIMP_TAC[INT_EQ_MUL_LCANCEL]);;

(* Two divisor correspondences commute when their roofs are compatible.       *)

let CURVE_CORRESPONDENCE_COMM_OF_ROOFS = prove
 (`!k K T1 T2 R1 R2 RR (h:A->C) (a1:C->C) (b1:C->C) (a2:C->C) (b2:C->C)
    (u1:C->C) (v1:C->C) (u2:C->C) (v2:C->C) (j1:C->C) (j2:C->C) n.
     field_extension (k,K) h /\
     finite_extension (K,T1) b1 /\ algebraic_extension (K,T1) a1 /\
     finite_extension (K,T2) b2 /\ algebraic_extension (K,T2) a2 /\
     algebraic_extension (T1,R1) u1 /\ finite_extension (T2,R1) v1 /\
     algebraic_extension (T2,R2) u2 /\ finite_extension (T1,R2) v2 /\
     (!c. c IN ring_carrier k
          ==> u1(a1(h c)) = v1(b2(h c)) /\ u2(a2(h c)) = v2(b1(h c))) /\
     (!D. D IN group_carrier
             (free_abelian_group {w | curve_place (k,T2) (b2 o h) w})
          ==> curve_divisor_pullback (k,K,T1) h b1
                (curve_divisor_pushforward (K,T2) a2 D) =
              curve_divisor_pushforward (T1,R1) u1
                (curve_divisor_pullback (k,T2,R1) (b2 o h) v1 D)) /\
     (!D. D IN group_carrier
             (free_abelian_group {w | curve_place (k,T1) (b1 o h) w})
          ==> curve_divisor_pullback (k,K,T2) h b2
                (curve_divisor_pushforward (K,T1) a1 D) =
              curve_divisor_pushforward (T2,R2) u2
                (curve_divisor_pullback (k,T1,R2) (b1 o h) v2 D)) /\
     (!d. d IN group_carrier(free_abelian_group {v | curve_place (k,K) h v})
          ==> curve_divisor_pushforward (K,RR) (j1 o u1 o a1)
                (curve_divisor_pullback (k,K,RR) h (j1 o v1 o b2) d) =
              frag_cmul (&n) (curve_divisor_pushforward (K,R1) (u1 o a1)
                (curve_divisor_pullback (k,K,R1) h (v1 o b2) d))) /\
     (!d. d IN group_carrier(free_abelian_group {v | curve_place (k,K) h v})
          ==> curve_divisor_pushforward (K,RR) (j2 o u2 o a2)
                (curve_divisor_pullback (k,K,RR) h (j2 o v2 o b1) d) =
              frag_cmul (&n) (curve_divisor_pushforward (K,R2) (u2 o a2)
                (curve_divisor_pullback (k,K,R2) h (v2 o b1) d))) /\
     (!x. x IN ring_carrier K
          ==> j1(v1(b2 x)) = j2(v2(b1 x)) /\ j1(u1(a1 x)) = j2(u2(a2 x))) /\
     ~(n = 0)
     ==> !d. d IN group_carrier(free_abelian_group {v | curve_place (k,K) h v})
             ==> curve_divisor_pushforward (K,T1) a1
                   (curve_divisor_pullback (k,K,T1) h b1
                     (curve_divisor_pushforward (K,T2) a2
                       (curve_divisor_pullback (k,K,T2) h b2 d))) =
                 curve_divisor_pushforward (K,T2) a2
                   (curve_divisor_pullback (k,K,T2) h b2
                     (curve_divisor_pushforward (K,T1) a1
                       (curve_divisor_pullback (k,K,T1) h b1 d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `d:(C->bool)frag` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `finite_extension (K,R1) ((v1:C->C) o (b2:C->C)) /\
    finite_extension (K,R2) ((v2:C->C) o (b1:C->C))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_EXTENSION_TRANS THENL
     [EXISTS_TAC `T2:C ring`; EXISTS_TAC `T1:C ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK; CURVE_DIVISOR_PULLBACK_TRANS] THEN
  MP_TAC(ISPECL [`k:A ring`; `K:C ring`; `T1:C ring`; `R1:C ring`; `h:A->C`;
    `a1:C->C`; `u1:C->C`;
    `curve_divisor_pullback (k,K,R1) (h:A->C) ((v1:C->C) o (b2:C->C)) d`]
    CURVE_DIVISOR_PUSHFORWARD_TRANS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `curve_place (k,R1) ((u1:C->C) o (a1:C->C) o (h:A->C)) =
      curve_place (k,R1) (((v1:C->C) o (b2:C->C)) o h)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `R1:C ring`;
        `(u1:C->C) o (a1:C->C) o (h:A->C)`;
        `((v1:C->C) o (b2:C->C)) o (h:A->C)`] CURVE_PLACE_CONG) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; SIMP_TAC[]];
      ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `K:C ring`; `T2:C ring`; `R2:C ring`; `h:A->C`;
    `a2:C->C`; `u2:C->C`;
    `curve_divisor_pullback (k,K,R2) (h:A->C) ((v2:C->C) o (b1:C->C)) d`]
    CURVE_DIVISOR_PUSHFORWARD_TRANS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `curve_place (k,R2) ((u2:C->C) o (a2:C->C) o (h:A->C)) =
      curve_place (k,R2) (((v2:C->C) o (b1:C->C)) o h)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `R2:C ring`;
        `(u2:C->C) o (a2:C->C) o (h:A->C)`;
        `((v2:C->C) o (b1:C->C)) o (h:A->C)`] CURVE_PLACE_CONG) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; SIMP_TAC[]];
      ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`&n:int`;
    `curve_divisor_pushforward (K,R1) ((u1:C->C) o (a1:C->C))
       (curve_divisor_pullback (k,K,R1) (h:A->C) ((v1:C->C) o (b2:C->C)) d)`;
    `curve_divisor_pushforward (K,R2) ((u2:C->C) o (a2:C->C))
       (curve_divisor_pullback (k,K,R2) (h:A->C) ((v2:C->C) o (b1:C->C)) d)`]
    FRAG_CMUL_LCANCEL) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `curve_divisor_pushforward (K,RR) ((j1:C->C) o (u1:C->C) o (a1:C->C))
      (curve_divisor_pullback (k,K,RR) (h:A->C)
         (j1 o (v1:C->C) o (b2:C->C)) d)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `curve_divisor_pushforward (K,RR) ((j2:C->C) o (u2:C->C) o (a2:C->C))
      (curve_divisor_pullback (k,K,RR) (h:A->C)
         (j2 o (v2:C->C) o (b1:C->C)) d)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `curve_divisor_pullback (k,K,RR) (h:A->C)
      ((j1:C->C) o (v1:C->C) o (b2:C->C)) d =
    curve_divisor_pullback (k,K,RR) h ((j2:C->C) o (v2:C->C) o (b1:C->C)) d`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_CONG THEN ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_DIVISOR_PUSHFORWARD_CONG THEN ASM_SIMP_TAC[o_THM]);;

(* The Hecke map on degree-zero divisor classes of X_1(M) is a homomorphism.  *)

let HECKE_PIC0_ONE_BAR_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M l.
     hecke_inputs_one_along k h M l
     ==> group_homomorphism(jone k h M,jone k h M) (hecke_pic0_one_bar k h M
         l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_inputs_one_along] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[hecke_pic0_one_bar; hecke_div_one_bar; jone] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[x1_function_field_bar]) THEN
  REWRITE_TAC[x1_function_field_bar] THEN
  MP_TAC(ISPECL [`k:B ring`;
    `laurent_base_change (rational_field,k) (h:real->B) (x1_function_field M)`;
    `laurent_base_change (rational_field,k) (h:real->B)
       (x1x0_function_field_c rational_field M (M * l))`;
    `laurent_const (k:B ring)`; `hecke_beta_one_bar (k:B ring) M l`;
    `hecke_alpha_one_bar (k:B ring) M l`] CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[hecke_alpha_one_bar; hecke_beta_one_bar; hecke_beta_one_bar_of;
                hecke_beta_one_bar_ring_hom_of] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* Hecke operators on J_1(M) commute once the divisor-level maps commute.     *)

let HECKE_OPERATOR_ONE_BAR_COMM_OF_DIV_COMM = prove
 (`!(k:B ring) (h:real->B) M l l'.
     (l = l' \/ coprime(l,l')) /\
     (coprime(l,l') /\ hecke_inputs_one_along k h M l /\
      hecke_inputs_one_along k h M l'
      ==> !d. d IN group_carrier(free_abelian_group
                {v | curve_place (k,x1_function_field_bar k h M)
                                 (laurent_const k) v})
              ==> hecke_div_one_bar k h M l (hecke_div_one_bar k h M l' d) =
                  hecke_div_one_bar k h M l' (hecke_div_one_bar k h M l d))
     ==> !x. x IN group_carrier(jone k h M)
             ==> hecke_operator_one_bar k h M l
                   (hecke_operator_one_bar k h M l' x) =
                 hecke_operator_one_bar k h M l'
                   (hecke_operator_one_bar k h M l x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[hecke_operator_one_bar] THEN
  SUBGOAL_THEN
   `!n. hecke_inputs_one_along (k:B ring) h M n
        ==> hecke_pic0_one_bar k h M n (group_id(jone k h M)) =
            group_id(jone k h M)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HECKE_PIC0_ONE_BAR_HOMOMORPHISM) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  ASM_CASES_TAC `hecke_inputs_one_along (k:B ring) h M l` THEN
  ASM_CASES_TAC `hecke_inputs_one_along (k:B ring) h M l'` THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_ONE_ALONG_EQ; HECKE_OPERATOR_ONE_ALONG_OF_NOT]
      THEN
  MAP_EVERY (MP_TAC o REWRITE_RULE[hecke_inputs_one_along] o ASSUME)
   [`hecke_inputs_one_along (k:B ring) h M l`;
    `hecke_inputs_one_along (k:B ring) h M l'`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `x IN group_carrier(jone (k:B ring) h M)` THEN
  REWRITE_TAC[jone; hecke_pic0_one_bar] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hecke_div_one_bar; x1_function_field_bar]) THEN
  REWRITE_TAC[x1_function_field_bar] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`;
    `laurent_base_change (rational_field,k) (h:real->B) (x1_function_field M)`;
    `laurent_base_change (rational_field,k) (h:real->B)
       (x1x0_function_field_c rational_field M (M * l))`;
    `laurent_base_change (rational_field,k) (h:real->B)
       (x1x0_function_field_c rational_field M (M * l'))`;
    `laurent_const (k:B ring)`;
    `hecke_beta_one_bar (k:B ring) M l`; `hecke_alpha_one_bar (k:B ring) M l`;
    `hecke_beta_one_bar (k:B ring) M l'`; `hecke_alpha_one_bar (k:B ring) M l'`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
    CURVE_PIC0_CORRESPONDENCE_COMM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[hecke_alpha_one_bar; hecke_beta_one_bar; hecke_beta_one_bar_of;
                hecke_beta_one_bar_ring_hom_of] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    REWRITE_TAC[hecke_div_one_bar]]);;

(* Equal extension degrees from two towers with a common top and equal        *)
(* products.                                                                  *)

let EXTENSION_DEGREE_EQ_OF_EQ_TOWERS = prove
 (`!(k:A ring) (r1:B ring) (r2:C ring) (rr:D ring)
    (f1:A->B) (f2:A->C) (g1:B->D) (g2:C->D).
     field_extension (k,r1) f1 /\ field_extension (k,r2) f2 /\
     field_extension (r1,rr) g1 /\ field_extension (r2,rr) g2 /\
     g1 o f1 = g2 o f2 /\
     extension_degree (k,r1) f1 = extension_degree (k,r2) f2 /\
     ~(extension_degree (k,r1) f1 = 0)
     ==> extension_degree (r1,rr) g1 = extension_degree (r2,rr) g2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f1:A->B`; `g1:B->D`; `k:A ring`; `r1:B ring`; `rr:D ring`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  MP_TAC(ISPECL [`f2:A->C`; `g2:C->D`; `k:A ring`; `r2:C ring`; `rr:D ring`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EQ_MULT_LCANCEL] THEN ASM_MESON_TAC[]);;

(* Divisor pullback only depends on the base map on the constants.            *)

let CURVE_DIVISOR_PULLBACK_BASE_CONG = prove
 (`!k l l' (h1:A->B) h2 (j:B->C) d.
     (!c. c IN ring_carrier k ==> j(h1 c) = j(h2 c))
     ==> curve_divisor_pullback (k,l,l') h1 j d =
         curve_divisor_pullback (k,l,l') h2 j d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_divisor_pullback] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h1:A->B)`;
                 `(j:B->C) o (h2:A->B)`] CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[o_THM] THEN SIMP_TAC[]);;

(* A field extension along a homomorphism into a generated subfield.          *)

let FIELD_EXTENSION_SUBFIELD_GENERATED_HOMOMORPHISM = prove
 (`!(l:A ring) f s t.
     field l /\ ring_homomorphism(l,l) f /\
     IMAGE f (ring_carrier(subfield_generated l s)) SUBSET
     ring_carrier(subfield_generated l t)
     ==> field_extension (subfield_generated l s,subfield_generated l t) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[field_extension] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_IMP_NONTRIVIAL_RING] THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
  ASM_REWRITE_TAC[]);;

(* A field extension along a homomorphism into a subfield.                    *)

let FIELD_EXTENSION_SUBFIELD_HOMOMORPHISM = prove
 (`!(LF:A ring) a b f.
     field LF /\ subfield_generated LF (ring_carrier a) = a /\
     subfield_generated LF (ring_carrier b) = b /\
     ring_homomorphism(LF,LF) f /\
     IMAGE f (ring_carrier a) SUBSET ring_carrier b
     ==> field_extension (a,b) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`LF:A ring`; `f:A->A`; `ring_carrier(a:A ring)`;
                 `ring_carrier(b:A ring)`]
    FIELD_EXTENSION_SUBFIELD_GENERATED_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[]);;

(* Carriers of generated subfields are monotone.                              *)

let SUBSET_RING_CARRIER_SUBFIELD_GENERATED = prove
 (`!(r:A ring) s t.
     t SUBSET ring_carrier r /\ t SUBSET s
     ==> t SUBSET ring_carrier(subfield_generated r s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`] SUBFIELD_GENERATED_SUBSET_CARRIER)
      THEN
  ASM SET_TAC[]);;

(* The subfield generated by fixed constants and an image.                    *)

let SUBFIELD_GENERATED_FIXED_UNION_IMAGE = prove
 (`!(LF:B ring) (K:B ring) (f:B->B) (k:A ring) (h:A->B).
     field LF /\ ring_homomorphism(LF,LF) f /\
     subfield_generated LF (ring_carrier K) = K /\
     IMAGE h (ring_carrier k) SUBSET ring_carrier K /\
     (!c. c IN ring_carrier k ==> f(h c) = h c)
     ==> ring_carrier(subfield_generated LF
           (IMAGE h (ring_carrier k) UNION IMAGE f (ring_carrier K))) =
         IMAGE f (ring_carrier K)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) UNION IMAGE (f:B->B) (ring_carrier K) =
    IMAGE f (ring_carrier K)`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
  MATCH_MP_TAC SUBFIELD_OF_MONOMORPHIC_IMAGE THEN EXISTS_TAC `LF:B ring` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    UNDISCH_TAC `subfield_generated LF (ring_carrier K) = (K:B ring)` THEN
    DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[SUBFIELD_SUBFIELD_GENERATED_EQ] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]]);;

(* Cancellation of equal products of positive factors.                        *)

let MULT_EQ_OF_CANCEL_PAIRS = prove
 (`!a b c d e f:num.
     ~(a = 0) /\ ~(b = 0) /\ c * a = a * d /\ e * b = b * f
     ==> e * d = c * f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(d:num) = c /\ (f:num) = e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[EQ_MULT_LCANCEL; MULT_SYM]; ASM_REWRITE_TAC[MULT_SYM]]);;

(* The carrier of a roof subfield.                                            *)

let SUBFIELD_GENERATED_ROOF_CARRIER = prove
 (`!(r:A ring) t u v.
     field r /\ u SUBSET t /\ t SUBSET ring_carrier r /\
     v SUBSET ring_carrier r
     ==> ring_carrier(subfield_generated r
           (t UNION ring_carrier(subfield_generated r (u UNION v)))) =
         ring_carrier(subfield_generated r (v UNION t))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED_EQ; FIELD_SUBFIELD_GENERATED;
               UNION_SUBSET] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM SET_TAC[]) THEN
  MATCH_MP_TAC SUBSET_RING_CARRIER_SUBFIELD_GENERATED THEN
  ASM_REWRITE_TAC[SUBSET_UNION] THEN
  MATCH_MP_TAC(SET_RULE `(v:A->bool) SUBSET b ==> v SUBSET a UNION b`) THEN
  MATCH_MP_TAC SUBSET_RING_CARRIER_SUBFIELD_GENERATED THEN
  ASM_REWRITE_TAC[SUBSET_UNION]);;

(* Finite coset representatives of a subgroup of SL2(Z) of finite index.      *)

let SL2Z_COSET_REPS_OF_FINITE_COSETS = prove
 (`!G. G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
       ==> ?s. FINITE s /\ s SUBSET group_carrier modular_group /\
               !g. g IN group_carrier modular_group
                   ==> ?x. x IN s /\
                       ring_matrix_mul integer_ring g (mat2_adj x) IN G`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (sl2z_coset_rep G) (group_cosets modular_group G)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_GROUP_COSETS] THEN
    ASM_MESON_TAC[SL2Z_COSET_REP_COSET];
    ALL_TAC] THEN
  X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
  EXISTS_TAC `sl2z_coset_rep G (right_coset modular_group G g)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `g:mat2`] SL2Z_COSET_REP_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`sl2z_coset_rep G (right_coset modular_group G g)`,`r:mat2`) THEN
  X_GEN_TAC `r:mat2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (X_CHOOSE_THEN `k:mat2` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_RIGHT;
               INTEGER_MATRIX_MUL_RID]);;

(* The q-expansion function field of a congruence group is a function field.  *)

let QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE = prove
 (`!(k:B ring) (h:real->B) G N.
     field k /\ ring_homomorphism(rational_field,k) h /\
     G subgroup_of modular_group /\ ~(N = 0) /\
         principal_congruence_subgroup N SUBSET G /\
     sl2_t IN G
     ==> ?x. transcendental_over (k,qexp_function_field_c k G)
               (laurent_const k) x /\
             finite_extension
              (subfield_generated (qexp_function_field_c k G)
                 (x INSERT IMAGE (laurent_const k) (ring_carrier k)),
               qexp_function_field_c k G) I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    JONE_ES_EXISTS_TRANSCENDENTAL_FINITE_DIMENSIONAL_LAURENT_BASE_CHANGE) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SL2Z_COSET_REPS_OF_FINITE_COSETS THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_SL2Z_COSETS_OF_GAMMAN_SUBSET THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]);;

(* Intermediate fields of a function field extension are function fields.     *)

let FUNCTION_FIELD_INTERMEDIATE_FINITE = prove
 (`!(k:A ring) (f:B ring) a b (h:A->B) x y.
     field_extension (k,f) h /\ field_extension (f,a) I /\
     field_extension (a,b) I /\
     transcendental_over (k,f) h x /\
     finite_extension
      (subfield_generated f (x INSERT IMAGE h (ring_carrier k)),f) I /\
     transcendental_over (k,b) h y /\
     finite_extension
      (subfield_generated b (y INSERT IMAGE h (ring_carrier k)),b) I
     ==> finite_extension (f,a) I /\
         transcendental_over (k,a) h x /\
         finite_extension
          (subfield_generated a (x INSERT IMAGE h (ring_carrier k)),a) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (f:B ring,b) I` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_TRANS_I]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,b:B ring) h` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`; `f:B ring`; `b:B ring`]
      FIELD_EXTENSION_TRANS) THEN ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (f:B ring,b) I` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_MAP_FINITE_OF_TRANSCENDENTAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `h:A->B`] THEN
    ASM_REWRITE_TAC[I_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (f:B ring,a) I` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `f:B ring`; `a:B ring`; `b:B ring`]
      FINITE_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `a:B ring`; `h:A->B`; `I:B->B`;
                 `x:B`] TRANSCENDENTAL_FINITE_EXTENSION_TOWER) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM] THEN SIMP_TAC[]);;

(* Pullback and pushforward of divisors exchange (transcendental form).       *)

let CURVE_DIVISOR_PULLBACK_PUSHFORWARD_EXCHANGE_TRANSCENDENTAL = prove
 (`!k l la lb e (h:A->B) (ja:B->C) (jb:B->D) (ja':C->E) (jb':D->E) d.
     ring_char k = 0 /\
     field_extension (k,l) h /\ field_extension (l,la) ja /\
     field_extension (l,lb) jb /\ field_extension (la,e) ja' /\
     field_extension (lb,e) jb' /\
     (?x. transcendental_over (k,l) h x) /\
     (?x. transcendental_over (k,la) (ja o h) x /\
          finite_extension
           (subfield_generated la (x INSERT IMAGE (ja o h) (ring_carrier k)),
            la) I) /\
     (?x. transcendental_over (k,lb) (jb o h) x /\
          finite_extension
           (subfield_generated lb (x INSERT IMAGE (jb o h) (ring_carrier k)),
            lb) I) /\
     (?x. transcendental_over (k,e) (ja' o ja o h) x /\
          finite_extension
           (subfield_generated e
             (x INSERT IMAGE (ja' o ja o h) (ring_carrier k)),e) I) /\
     (!y. y IN ring_carrier l ==> jb'(jb y) = ja'(ja y)) /\
     ring_carrier
      (subfield_generated e
        (IMAGE ja' (ring_carrier la) UNION IMAGE jb' (ring_carrier lb))) =
     ring_carrier e /\
     extension_degree (l,e) (ja' o ja) =
     extension_degree (l,la) ja * extension_degree (l,lb) jb /\
     d IN group_carrier
           (free_abelian_group {w | curve_place (k,la) (ja o h) w})
     ==> curve_divisor_pullback (k,l,lb) h jb
          (curve_divisor_pushforward (l,la) ja d) =
         curve_divisor_pushforward (lb,e) jb'
          (curve_divisor_pullback (k,la,e) (ja o h) ja' d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (k:A ring,la:C ring) (ja o h) /\
    field_extension (k,lb:D ring) (jb o h) /\
    field_extension (k,e:E ring) (ja' o ja o h) /\
    field_extension (l:B ring,e) (ja' o ja)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
    SIMP_TAC[field_extension; ring_monomorphism; ring_homomorphism;
             SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (l:B ring,la:C ring) ja /\
    finite_extension (l,lb:D ring) jb /\
    finite_extension (la,e:E ring) ja' /\
    finite_extension (lb,e) jb' /\
    finite_extension (l,e) (ja' o ja)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CURVE_MAP_FINITE_OF_TRANSCENDENTAL THEN
    EXISTS_TAC `k:A ring` THENL
     [MAP_EVERY EXISTS_TAC [`h:A->B`; `(ja:B->C) o (h:A->B)`];
      MAP_EVERY EXISTS_TAC [`h:A->B`; `(jb:B->D) o (h:A->B)`];
      MAP_EVERY EXISTS_TAC [`(ja:B->C) o (h:A->B)`;
                            `(ja':C->E) o (ja:B->C) o (h:A->B)`];
      MAP_EVERY EXISTS_TAC [`(jb:B->D) o (h:A->B)`;
                            `(ja':C->E) o (ja:B->C) o (h:A->B)`];
      MAP_EVERY EXISTS_TAC [`h:A->B`;
                            `(ja':C->E) o (ja:B->C) o (h:A->B)`]] THEN
    ASM_SIMP_TAC[o_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_PUSHFORWARD_EXCHANGE THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[CURVE_HAS_PRINCIPAL_DIVISORS_TRANSCENDENTAL];
    ASM_SMT_TAC[CURVE_HAS_PRINCIPAL_DIVISORS_TRANSCENDENTAL];
    MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subring_generated (e:E ring)
     (IMAGE (ja':C->E) (ring_carrier la) UNION
      IMAGE (jb':D->E) (ring_carrier lb)))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[UNION_COMM] THEN
    MATCH_MP_TAC FIELD_ALGEBRAIC_EXTENSION THEN
    MP_TAC(ISPECL [`jb':D->E`; `lb:D ring`; `e:E ring`]
      FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    ASM_REWRITE_TAC[algebraic_extension] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `z:C` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `field_extension (la:C ring,e:E ring) ja'` THEN
    REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[SUBRING_EQ_SUBFIELD_GENERATED]]);;

(* Pullback and pushforward of divisors exchange for function fields.         *)

let CURVE_DIVISOR_PULLBACK_PUSHFORWARD_EXCHANGE_FUNCTION_FIELDS = prove
 (`!k l la lb e (h:A->B) (ja:B->C) (jb:B->D) (ja':C->E) (jb':D->E)
    (h1:A->C) (ha:A->C) (hb:A->D) (he:A->E) d.
     ring_char k = 0 /\
     field_extension (k,l) h /\ field_extension (l,la) ja /\
     field_extension (l,lb) jb /\ field_extension (la,e) ja' /\
     field_extension (lb,e) jb' /\ field_extension (k,la) ha /\
     field_extension (k,lb) hb /\ field_extension (k,e) he /\
     (?x. transcendental_over (k,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I) /\
     (?x. transcendental_over (k,la) ha x /\
          finite_extension
           (subfield_generated la (x INSERT IMAGE ha (ring_carrier k)),la) I) /\
     (?x. transcendental_over (k,lb) hb x /\
          finite_extension
           (subfield_generated lb (x INSERT IMAGE hb (ring_carrier k)),lb) I) /\
     (?x. transcendental_over (k,e) he x /\
          finite_extension
           (subfield_generated e (x INSERT IMAGE he (ring_carrier k)),e) I) /\
     (!c. c IN ring_carrier k
          ==> ja(h c) = ha c /\ jb(h c) = hb c /\ ja'(ja(h c)) = he c /\
              ja(h c) = h1 c) /\
     (!y. y IN ring_carrier l ==> jb'(jb y) = ja'(ja y)) /\
     ring_carrier
      (subfield_generated e
        (IMAGE ja' (ring_carrier la) UNION IMAGE jb' (ring_carrier lb))) =
     ring_carrier e /\
     extension_degree (l,e) (ja' o ja) =
     extension_degree (l,la) ja * extension_degree (l,lb) jb /\
     d IN group_carrier (free_abelian_group {w | curve_place (k,la) h1 w})
     ==> curve_divisor_pullback (k,l,lb) h jb
          (curve_divisor_pushforward (l,la) ja d) =
         curve_divisor_pushforward (lb,e) jb'
          (curve_divisor_pullback (k,la,e) h1 ja' d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l:B ring,e:E ring) ((ja':C->E) o (ja:B->C))`
  ASSUME_TAC
  THENL [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (l:B ring,la:C ring) ja /\
    finite_extension (l,lb:D ring) jb /\
    finite_extension (l,e:E ring) ((ja':C->E) o ja)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CURVE_MAP_FINITE_OF_TRANSCENDENTAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THENL
     [EXISTS_TAC `ha:A->C`; EXISTS_TAC `hb:A->D`; EXISTS_TAC `he:A->E`] THEN
    ASM_SIMP_TAC[o_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `la:C ring`; `h:A->B`; `ja:B->C`;
                 `x:B`] TRANSCENDENTAL_FINITE_EXTENSION_TOWER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `lb:D ring`; `h:A->B`; `jb:B->D`;
                 `x:B`] TRANSCENDENTAL_FINITE_EXTENSION_TOWER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `e:E ring`; `h:A->B`;
                 `(ja':C->E) o (ja:B->C)`; `x:B`]
    TRANSCENDENTAL_FINITE_EXTENSION_TOWER) THEN
  ASM_REWRITE_TAC[GSYM o_ASSOC] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `la:C ring`; `h1:A->C`; `(ja:B->C) o (h:A->B)`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `curve_divisor_pullback (k,la,e) (h1:A->C) (ja':C->E) d =
    curve_divisor_pullback (k,la,e) ((ja:B->C) o (h:A->B)) ja' d`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_BASE_CONG THEN ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_PUSHFORWARD_EXCHANGE_TRANSCENDENTAL THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `d IN group_carrier (free_abelian_group
      {w | curve_place (k:A ring,la:C ring) (h1:A->C) w})` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY(EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(ASM_SMT_TAC[FIELD_EXTENSION_TRANS]) THEN
  ASM_MESON_TAC[]);;

(* A correspondence factors through the finite rank of its roof.              *)

let CURVE_CORRESPONDENCE_FACTOR_FINRANK_TRANSCENDENTAL = prove
 (`!k l0 e l (h0:A->B) (he:A->C) (hl:A->D) (f0:B->D) (f1:B->D) (g0:B->C)
   (g1:B->C) (u:C->D) d.
     field k /\ ring_char k = 0 /\
     field_extension (k,l0) h0 /\ field_extension (k,e) he /\
     field_extension (k,l) hl /\
     field_extension (l0,l) f0 /\ field_extension (l0,l) f1 /\
     field_extension (l0,e) g0 /\ field_extension (l0,e) g1 /\
     field_extension (e,l) u /\
     (?x. transcendental_over (k,l0) h0 x) /\
     (?x. transcendental_over (k,e) he x /\
          finite_extension
           (subfield_generated e (x INSERT IMAGE he (ring_carrier k)),e) I) /\
     (?x. transcendental_over (k,l) hl x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE hl (ring_carrier k)),l) I) /\
     (!c. c IN ring_carrier k
          ==> f0(h0 c) = hl c /\ f1(h0 c) = hl c /\
              g0(h0 c) = he c /\ g1(h0 c) = he c /\ u(he c) = hl c) /\
     (!x. x IN ring_carrier l0 ==> u(g0 x) = f0 x) /\
     (!x. x IN ring_carrier l0 ==> u(g1 x) = f1 x) /\
     d IN group_carrier(free_abelian_group {v | curve_place (k,l0) h0 v})
     ==> curve_divisor_pushforward (l0,l) f1
          (curve_divisor_pullback (k,l0,l) h0 f0 d) =
         frag_cmul (&(extension_degree (e,l) u))
          (curve_divisor_pushforward (l0,e) g1
            (curve_divisor_pullback (k,l0,e) h0 g0 d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (l0:B ring,l:D ring) f0 /\
    finite_extension (l0,l) f1 /\
    finite_extension (l0,e:C ring) g0 /\
    finite_extension (l0,e) g1 /\
    finite_extension (e,l) u`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CURVE_MAP_FINITE_OF_TRANSCENDENTAL THEN
    EXISTS_TAC `k:A ring` THENL
     [MAP_EVERY EXISTS_TAC [`h0:A->B`; `hl:A->D`];
      MAP_EVERY EXISTS_TAC [`h0:A->B`; `hl:A->D`];
      MAP_EVERY EXISTS_TAC [`h0:A->B`; `he:A->C`];
      MAP_EVERY EXISTS_TAC [`h0:A->B`; `he:A->C`];
      MAP_EVERY EXISTS_TAC [`he:A->C`; `hl:A->D`]] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_CORRESPONDENCE_FACTOR_FINRANK THEN
  MAP_EVERY EXISTS_TAC [`he:A->C`; `hl:A->D`] THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[CURVE_OVER_TRANSCENDENTAL_PERFECT];
    ASM_SMT_TAC[CURVE_OVER_TRANSCENDENTAL_PERFECT];
    MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; field_extension]]);;

(* Divisor correspondences along commuting endomorphisms of a field commute.  *)

let CURVE_CORRESPONDENCE_COMM_OF_COMMUTING_ENDOMORPHISMS = prove
 (`!(k:A ring) (LF:B ring) (h:A->B) (q1:B->B) (q2:B->B) K T1 T2 BB R1 R2 RR.
     field k /\ ring_char k = 0 /\ field LF /\
     ring_homomorphism (LF,LF) q1 /\ ring_homomorphism (LF,LF) q2 /\
     (!x. x IN ring_carrier LF ==> q1(q2 x) = q2(q1 x)) /\
     (!c. c IN ring_carrier k ==> q1(h c) = h c /\ q2(h c) = h c) /\
     field_extension (k,K) h /\
     subfield_generated LF (ring_carrier K) = K /\
     subfield_generated LF (ring_carrier T1) = T1 /\
     subfield_generated LF (ring_carrier T2) = T2 /\
     subfield_generated LF (ring_carrier BB) = BB /\
     ring_carrier K SUBSET ring_carrier T1 /\
     ring_carrier K SUBSET ring_carrier T2 /\
     ring_carrier T1 SUBSET ring_carrier BB /\
     ring_carrier T2 SUBSET ring_carrier BB /\
     IMAGE q1 (ring_carrier K) SUBSET ring_carrier T1 /\
     IMAGE q2 (ring_carrier K) SUBSET ring_carrier T2 /\
     IMAGE q1 (ring_carrier T2) SUBSET ring_carrier BB /\
     IMAGE q2 (ring_carrier T1) SUBSET ring_carrier BB /\
     (?x. transcendental_over (k,K) h x /\
          finite_extension
           (subfield_generated K (x INSERT IMAGE h (ring_carrier k)),K) I) /\
     (?x. transcendental_over (k,BB) h x /\
          finite_extension
           (subfield_generated BB (x INSERT IMAGE h (ring_carrier k)),BB) I) /\
     subfield_generated LF
      (ring_carrier T1 UNION
       ring_carrier(subfield_generated LF
         (IMAGE h (ring_carrier k) UNION IMAGE q1 (ring_carrier T2)))) = R1 /\
     subfield_generated LF
      (ring_carrier T2 UNION
       ring_carrier(subfield_generated LF
         (IMAGE h (ring_carrier k) UNION IMAGE q2 (ring_carrier T1)))) = R2 /\
     subfield_generated LF (ring_carrier R1 UNION ring_carrier R2) = RR /\
     extension_degree
      (subfield_generated LF
        (IMAGE h (ring_carrier k) UNION IMAGE q1 (ring_carrier K)),R1) I =
     extension_degree (K,T2) I *
     extension_degree
      (subfield_generated LF
        (IMAGE h (ring_carrier k) UNION IMAGE q1 (ring_carrier K)),T1) I /\
     extension_degree
      (subfield_generated LF
        (IMAGE h (ring_carrier k) UNION IMAGE q2 (ring_carrier K)),R2) I =
     extension_degree (K,T1) I *
     extension_degree
      (subfield_generated LF
        (IMAGE h (ring_carrier k) UNION IMAGE q2 (ring_carrier K)),T2) I
     ==> !d. d IN group_carrier(free_abelian_group
                                 {v | curve_place (k,K) h v})
             ==> curve_divisor_pushforward (K,T1) I
                  (curve_divisor_pullback (k,K,T1) h q1
                    (curve_divisor_pushforward (K,T2) I
                      (curve_divisor_pullback (k,K,T2) h q2 d))) =
                 curve_divisor_pushforward (K,T2) I
                  (curve_divisor_pullback (k,K,T2) h q2
                    (curve_divisor_pushforward (K,T1) I
                      (curve_divisor_pullback (k,K,T1) h q1 d)))`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `(!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier K) /\
    ring_carrier K SUBSET ring_carrier (LF:B ring) /\
    ring_carrier T1 SUBSET ring_carrier LF /\ ring_carrier T2 SUBSET
        ring_carrier LF /\
    ring_carrier BB SUBSET ring_carrier LF /\ ring_carrier R1 SUBSET
        ring_carrier LF /\
    ring_carrier R2 SUBSET ring_carrier LF /\ ring_carrier RR SUBSET
        ring_carrier LF`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `field_extension (k:A ring,K:B ring) h` THEN
      SIMP_TAC[field_extension; ring_monomorphism; ring_homomorphism;
               SUBSET; FORALL_IN_IMAGE];
      ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier K /\
   IMAGE (q1:B->B) (ring_carrier T2) SUBSET ring_carrier (LF:B ring) /\
   IMAGE (q2:B->B) (ring_carrier T1) SUBSET ring_carrier LF`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ASM_SMT_TAC[ring_homomorphism; IMAGE_SUBSET; SUBSET_TRANS];
      ASM_SMT_TAC[ring_homomorphism; IMAGE_SUBSET; SUBSET_TRANS]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `ring_carrier T1 SUBSET ring_carrier R1 /\
   ring_carrier T2 SUBSET ring_carrier R2 /\
   IMAGE q1 (ring_carrier T2) SUBSET ring_carrier R1 /\
   IMAGE q2 (ring_carrier T1) SUBSET ring_carrier R2 /\
   ring_carrier R1 SUBSET ring_carrier RR /\
   ring_carrier R2 SUBSET ring_carrier (RR:B ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["RR"; "R1"; "R2"] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC SUBSET_RING_CARRIER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET_UNION] THEN
    MATCH_MP_TAC(SET_RULE `(t:B->bool) SUBSET b ==> t SUBSET a UNION b`) THEN
    MATCH_MP_TAC SUBSET_RING_CARRIER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[SUBSET_UNION];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_carrier BB subfield_of (LF:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "BB" THEN REWRITE_TAC[SUBFIELD_SUBFIELD_GENERATED_EQ] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `ring_carrier R1 SUBSET ring_carrier BB /\
   ring_carrier R2 SUBSET ring_carrier (BB:B ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "R1"; EXPAND_TAC "R2"] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_carrier RR SUBSET ring_carrier (BB:B ring)` ASSUME_TAC
  THENL
   [EXPAND_TAC "RR" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[UNION_SUBSET];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `subfield_generated LF (ring_carrier R1) = R1 /\
   subfield_generated LF (ring_carrier R2) = R2 /\
   subfield_generated (LF:B ring) (ring_carrier RR) = RR`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["RR"; "R1"; "R2"] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `ring_homomorphism (LF:B ring,LF) ((q1:B->B) o (q2:B->B)) /\
   ring_homomorphism (LF,LF) (q2 o q1) /\ ring_homomorphism (LF,LF) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_I];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `field_extension (K:B ring,T1) I /\ field_extension (K,T1) (q1:B->B) /\
   field_extension (K,T2) I /\ field_extension (K,T2) (q2:B->B) /\
   field_extension (T1,R1) I /\ field_extension (T2,R1) q1 /\
   field_extension (T2,R2) I /\ field_extension (T1,R2) q2 /\
   field_extension (K,R1) I /\ field_extension (K,R2) I /\
   field_extension (K,RR) I /\ field_extension (K,R1) (q1 o q2) /\
   field_extension (K,R2) (q2 o q1) /\ field_extension (K,RR) (q1 o q2) /\
   field_extension (K,RR) (q2 o q1) /\
   field_extension (R1,RR) I /\ field_extension (R2,RR) I /\
   field_extension (T1,BB) I /\ field_extension (T2,BB) I /\
   field_extension (R1,BB) I /\ field_extension (R2,BB) I /\
   field_extension (RR,BB) I /\ field_extension (K,BB) I`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_HOMOMORPHISM THEN
    EXISTS_TAC `LF:B ring` THEN ASM_REWRITE_TAC[IMAGE_I; IMAGE_o] THEN
    ASM_MESON_TAC[SUBSET_TRANS; IMAGE_SUBSET];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!Fd. field_extension (K,Fd) I /\ field_extension (Fd,BB) I
        ==> field_extension (k,Fd) (h:A->B) /\
            finite_extension (K,Fd) I /\
            transcendental_over (k,Fd) h x /\
            finite_extension
             (subfield_generated Fd (x INSERT IMAGE h (ring_carrier k)),Fd) I`
  ASSUME_TAC THENL
   [X_GEN_TAC `Fd:B ring` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`; `K:B ring`; `Fd:B ring`]
        FIELD_EXTENSION_TRANS) THEN ASM_REWRITE_TAC[I_O_ID];
      MATCH_MP_TAC FUNCTION_FIELD_INTERMEDIATE_FINITE THEN
      MAP_EVERY EXISTS_TAC [`BB:B ring`; `x':B`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (FIRST_ASSUM(fun th -> MAP_EVERY (fun t -> MP_TAC(SPEC t th) THEN
     ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC])
   [`T1:B ring`; `T2:B ring`; `R1:B ring`; `R2:B ring`; `RR:B ring`])) THEN
  (SUBGOAL_THEN
  `field_extension (K:B ring,R1) (q1:B->B) /\
   field_extension (K,R2) (q2:B->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_HOMOMORPHISM THEN
    EXISTS_TAC `LF:B ring` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET_TRANS];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `finite_extension (K:B ring,T1) (q1:B->B) /\
   finite_extension (K,T2) (q2:B->B) /\
   finite_extension (K,R1) q1 /\ finite_extension (K,R2) q2 /\
   finite_extension (T2,R1) q1 /\ finite_extension (T1,R2) q2 /\
   finite_extension (R1,RR) I /\ finite_extension (R2,RR) I /\
   finite_extension (T1,R1) I /\ finite_extension (T2,R2) I`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CURVE_MAP_FINITE_OF_TRANSCENDENTAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `h:A->B`] THEN
    ASM_SIMP_TAC[I_THM] THEN ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `ring_carrier(subfield_generated (LF:B ring) (IMAGE (h:A->B) (ring_carrier
      k) UNION IMAGE (q1:B->B) (ring_carrier K))) = IMAGE q1 (ring_carrier K) /\
   ring_carrier(subfield_generated (LF:B ring) (IMAGE (h:A->B) (ring_carrier
       k) UNION IMAGE (q2:B->B) (ring_carrier K))) = IMAGE q2 (ring_carrier K)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_FIXED_UNION_IMAGE THEN
    ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!Ad. extension_degree (K,Ad) q1 = extension_degree (subfield_generated
      (LF:B ring) (IMAGE (h:A->B) (ring_carrier k) UNION IMAGE (q1:B->B)
      (ring_carrier K)),Ad) I /\
        extension_degree (K,Ad) q2 = extension_degree (subfield_generated
            (LF:B ring) (IMAGE (h:A->B) (ring_carrier k) UNION IMAGE (q2:B->B)
            (ring_carrier K)),Ad) I`
  (LABEL_TAC "imdeg") THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `extension_degree (K,R1) ((q1:B->B) o I) =
   extension_degree (K,T2) I * extension_degree (K,T1) q1 /\
   extension_degree (K,R2) ((q2:B->B) o I) =
   extension_degree (K,T1) I * extension_degree (K,T2) q2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[I_O_ID] THEN USE_THEN "imdeg" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `~(extension_degree (subfield_generated (LF:B ring) (IMAGE (h:A->B)
      (ring_carrier k) UNION IMAGE (q1:B->B) (ring_carrier K)),T1) I = 0) /\
      ~(extension_degree (subfield_generated (LF:B ring) (IMAGE (h:A->B)
      (ring_carrier k) UNION IMAGE (q2:B->B) (ring_carrier K)),T2) I = 0) /\
   field_extension (subfield_generated (LF:B ring) (IMAGE (h:A->B)
       (ring_carrier k) UNION IMAGE (q1:B->B) (ring_carrier K)),T1) I /\
       field_extension (subfield_generated (LF:B ring) (IMAGE (h:A->B)
       (ring_carrier k) UNION IMAGE (q2:B->B) (ring_carrier K)),T2) I`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "imdeg" (fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0];
      USE_THEN "imdeg" (fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0];
      ALL_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_HOMOMORPHISM THEN
    EXISTS_TAC `LF:B ring` THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
  `extension_degree (K:B ring,R1) I = extension_degree (K,R2) I /\
   ~(extension_degree (K,R1) I = 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0]] THEN
    MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `subfield_generated (LF:B ring) (IMAGE
        (h:A->B) (ring_carrier k) UNION IMAGE (q1:B->B) (ring_carrier K))`;
        `T1:B ring`; `R1:B ring`]
      EXTENSION_DEGREE_TOWER_LAW) THEN
    MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `subfield_generated (LF:B ring) (IMAGE
        (h:A->B) (ring_carrier k) UNION IMAGE (q2:B->B) (ring_carrier K))`;
        `T2:B ring`; `R2:B ring`]
      EXTENSION_DEGREE_TOWER_LAW) THEN
    MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `K:B ring`; `T1:B ring`; `R1:B ring`]
      EXTENSION_DEGREE_TOWER_LAW) THEN
    MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `K:B ring`; `T2:B ring`; `R2:B ring`]
      EXTENSION_DEGREE_TOWER_LAW) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MULT_EQ_OF_CANCEL_PAIRS THEN
    MAP_EVERY EXISTS_TAC
     [`extension_degree (subfield_generated (LF:B ring) (IMAGE (h:A->B)
         (ring_carrier k) UNION IMAGE (q1:B->B) (ring_carrier K)),T1) I`;
         `extension_degree (subfield_generated (LF:B ring) (IMAGE (h:A->B)
         (ring_carrier k) UNION IMAGE (q2:B->B) (ring_carrier K)),T2) I`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `K:B ring`; `T1:B ring`; `T2:B ring`;
   `R1:B ring`; `R2:B ring`; `RR:B ring`; `h:A->B`; `I:B->B`; `q1:B->B`;
   `I:B->B`; `q2:B->B`; `I:B->B`; `q1:B->B`; `I:B->B`; `q2:B->B`;
   `I:B->B`; `I:B->B`; `extension_degree (R1:B ring,RR) I`]
   CURVE_CORRESPONDENCE_COMM_OF_ROOFS) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]]) THEN
  (REWRITE_TAC[I_O_ID; I_THM] THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]) THEN
  (REPEAT CONJ_TAC THENL
  [
    X_GEN_TAC `D:(B->bool)frag` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_PUSHFORWARD_EXCHANGE_FUNCTION_FIELDS
        THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `h:A->B`; `h:A->B`] THEN
    ASM_SIMP_TAC[I_THM; o_THM; IMAGE_I] THEN
    REPEAT CONJ_TAC THEN TRY(EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
        NO_TAC) THEN
    MP_TAC(ISPECL [`LF:B ring`;
      `IMAGE (q1:B->B) (ring_carrier T2) UNION ring_carrier T1`;
      `ring_carrier(R1:B ring)`] SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`LF:B ring`; `ring_carrier(T1:B ring)`;
      `IMAGE (h:A->B) (ring_carrier k)`; `IMAGE (q1:B->B) (ring_carrier T2)`]
      SUBFIELD_GENERATED_ROOF_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[SUBSET_TRANS]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    X_GEN_TAC `D:(B->bool)frag` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_PUSHFORWARD_EXCHANGE_FUNCTION_FIELDS
        THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `h:A->B`; `h:A->B`] THEN
    ASM_SIMP_TAC[I_THM; o_THM; IMAGE_I] THEN
    REPEAT CONJ_TAC THEN TRY(EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
        NO_TAC) THEN
    MP_TAC(ISPECL [`LF:B ring`;
      `IMAGE (q2:B->B) (ring_carrier T1) UNION ring_carrier T2`;
      `ring_carrier(R2:B ring)`] SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`LF:B ring`; `ring_carrier(T2:B ring)`;
      `IMAGE (h:A->B) (ring_carrier k)`; `IMAGE (q2:B->B) (ring_carrier T1)`]
      SUBFIELD_GENERATED_ROOF_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[SUBSET_TRANS]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    X_GEN_TAC `d0:(B->bool)frag` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_CORRESPONDENCE_FACTOR_FINRANK_TRANSCENDENTAL THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `h:A->B`] THEN
    ASM_SIMP_TAC[I_THM; o_THM] THEN
    REPEAT CONJ_TAC THEN TRY(EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
        NO_TAC);
    SUBGOAL_THEN `extension_degree (R1:B ring,RR) I = extension_degree (R2,RR)
        I`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`K:B ring`; `R1:B ring`; `R2:B ring`; `RR:B ring`;
        `I:B->B`; `I:B->B`; `I:B->B`; `I:B->B`]
        EXTENSION_DEGREE_EQ_OF_EQ_TOWERS) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `d0:(B->bool)frag` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_CORRESPONDENCE_FACTOR_FINRANK_TRANSCENDENTAL THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `h:A->B`] THEN
    ASM_SIMP_TAC[I_THM; o_THM] THEN
    REPEAT CONJ_TAC THEN TRY(EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
        NO_TAC);
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[SUBSET];
    ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0]]));;

(* Stretching a matrix of Gamma1(M) INTER Gamma0(Mmn) into Gamma1(M) INTER    *)
(* Gamma0(Mn).                                                                *)

let GAMMA1_INTER_GAMMA0_STRETCH_INTER = prove
 (`!M m n A. ~(m = 0) /\
  A IN congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m * n)
             ==> ?B. B IN
                 congruence_subgroup_1 M INTER congruence_subgroup_0 (M * n) /\
                     B$1$1 = A$1$1 /\
                     B$1$2 = &m * A$1$2 /\ &m * B$2$1 = A$2$1 /\
                     B$2$2 = A$2$2`,
  REPEAT GEN_TAC THEN SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_INTER; IN_GAMMA1; IN_CONGRUENCE_SUBGROUP_0_MAT2]
  THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN UNDISCH_TAC `&(M * m * n) divides (c:int)` THEN
  REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` SUBST_ALL_TAC) THEN
  EXISTS_TAC `(ring_mat2 a (&m * b) (&M * &n * e) d:mat2)` THEN
  REWRITE_TAC[IN_INTER; IN_GAMMA1; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT;
              int_divides; GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> not(is_neg(concl th))))) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC);;

(* Gamma(Mt) lies in Gamma1(M) INTER Gamma0(Mt).                              *)

let GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0 = prove
 (`!M t. principal_congruence_subgroup (M * t) SUBSET
  congruence_subgroup_1 M INTER congruence_subgroup_0 (M * t)`,
  REWRITE_TAC[SUBSET; FORALL_MAT2; IN_INTER; IN_GAMMAN; IN_GAMMA1;
              IN_CONGRUENCE_SUBGROUP_0_MAT2]
      THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN INTEGER_TAC);;

(* The divisor-level Hecke maps on X_1(M) along coprime l and l' commute.     *)

let HECKE_DIV_ONE_BAR_COMM = prove
 (`!(k:B ring) (h:real->B) M l l'.
     ~(M = 0) /\ coprime(l,l') /\
     hecke_inputs_one_along k h M l /\ hecke_inputs_one_along k h M l'
     ==> !d. d IN group_carrier(free_abelian_group
                {v | curve_place (k,x1_function_field_bar k h M)
                                 (laurent_const k) v})
             ==> hecke_div_one_bar k h M l (hecke_div_one_bar k h M l' d) =
                 hecke_div_one_bar k h M l' (hecke_div_one_bar k h M l d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke_beta_one_defined M l /\ hecke_beta_one_defined M l' /\
    field_extension (k,x1_function_field_bar k h M) (laurent_const k) /\
    ring_homomorphism(rational_field,k) (h:real->B) /\ ~(l = 0) /\ ~(l' = 0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (MP_TAC o REWRITE_RULE[hecke_inputs_one_along] o ASSUME)
     [`hecke_inputs_one_along (k:B ring) h M l`;
      `hecke_inputs_one_along (k:B ring) h M l'`] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!G. laurent_base_change (rational_field,k) h
          (qexp_function_field_c rational_field G) =
        qexp_function_field_c (k:B ring) G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C]; ALL_TAC] THEN
  REWRITE_TAC[hecke_div_one_bar] THEN
  SUBGOAL_THEN `!m. hecke_alpha_one_bar (k:B ring) M m = I`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; hecke_alpha_one_bar; I_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. hecke_beta_one_defined M m
        ==> hecke_beta_one_bar (k:B ring) M m = laurent_qexpand k m`
   (fun th -> ASM_SIMP_TAC[th]) THENL
   [SIMP_TAC[FUN_EQ_THM; hecke_beta_one_bar; hecke_beta_one_bar_of;
             hecke_beta_one_bar_ring_hom_of];
    ALL_TAC] THEN
  UNDISCH_TAC
   `field_extension (k,x1_function_field_bar k h M) (laurent_const (k:B
       ring))` THEN
  ASM_REWRITE_TAC[x1_function_field_bar; x1_function_field;
                  x1_function_field_c; x1x0_function_field_c] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:B ring`; `laurent_field (k:B ring)`; `laurent_const (k:B ring)`;
    `laurent_qexpand (k:B ring) l`; `laurent_qexpand (k:B ring) l'`;
    `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l))`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l'))`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l * l'))`;
    `subfield_generated (laurent_field (k:B ring))
      (ring_carrier(qexp_function_field_c k
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * l)))
          UNION
       ring_carrier(subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION
         IMAGE (laurent_qexpand k l)
          (ring_carrier(qexp_function_field_c k
                        (congruence_subgroup_1 M INTER
                         congruence_subgroup_0 (M *
              l')))))))`;
    `subfield_generated (laurent_field (k:B ring))
      (ring_carrier(qexp_function_field_c k
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * l')))
          UNION
       ring_carrier(subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION
         IMAGE (laurent_qexpand k l')
          (ring_carrier(qexp_function_field_c k
                        (congruence_subgroup_1 M INTER
                         congruence_subgroup_0 (M *
              l)))))))`;
    `subfield_generated (laurent_field (k:B ring))
      (ring_carrier(subfield_generated (laurent_field (k:B ring))
      (ring_carrier(qexp_function_field_c k
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * l)))
          UNION
       ring_carrier(subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION
         IMAGE (laurent_qexpand k l)
          (ring_carrier(qexp_function_field_c k
                        (congruence_subgroup_1 M INTER
                         congruence_subgroup_0 (M *
              l')))))))) UNION
       ring_carrier(subfield_generated (laurent_field (k:B ring))
      (ring_carrier(qexp_function_field_c k
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * l')))
          UNION
       ring_carrier(subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION
         IMAGE (laurent_qexpand k l')
          (ring_carrier(qexp_function_field_c k
                        (congruence_subgroup_1 M INTER
                         congruence_subgroup_0 (M *
              l)))))))))`]
   CURVE_CORRESPONDENCE_COMM_OF_COMMUTING_ENDOMORPHISMS) THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN
    REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
       SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
       SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
       SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
       SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
    MATCH_MP_TAC(SET_RULE `(t:mat2->bool) SUBSET u ==> (s:mat2->bool) INTER t
        SUBSET s INTER u`) THEN
    MATCH_MP_TAC GAMMA0_MONO THEN
    SIMP_TAC[MULT_ASSOC; DIVIDES_RMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
    MATCH_MP_TAC(SET_RULE `(t:mat2->bool) SUBSET u ==> (s:mat2->bool) INTER t
        SUBSET s INTER u`) THEN
    MATCH_MP_TAC GAMMA0_MONO THEN
    ONCE_REWRITE_TAC[ARITH_RULE `(M:num) * l * l' = (M * l') * l`] THEN
    SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    REPEAT CONJ_TAC THEN
    TRY(REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                    CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
        NO_TAC) THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `congruence_subgroup_1 M` THEN
        REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z] THEN NO_TAC) THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN MATCH_MP_TAC
        GAMMA1_INTER_GAMMA0_STRETCH THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    REPEAT CONJ_TAC THEN
    TRY(REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                    CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
        NO_TAC) THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `congruence_subgroup_1 M` THEN
        REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z] THEN NO_TAC) THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN MATCH_MP_TAC
        GAMMA1_INTER_GAMMA0_STRETCH THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    REPEAT CONJ_TAC THEN
    TRY(REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                    CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
        NO_TAC) THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `congruence_subgroup_1 M` THEN
        REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z] THEN NO_TAC) THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN MATCH_MP_TAC
        GAMMA1_INTER_GAMMA0_STRETCH_INTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    REPEAT CONJ_TAC THEN
    TRY(REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                    CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
        NO_TAC) THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `congruence_subgroup_1 M` THEN
        REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z] THEN NO_TAC) THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN MATCH_MP_TAC
        GAMMA1_INTER_GAMMA0_STRETCH_INTER THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(M:num) * (l':num) * (l:num) = M * l * l'` SUBST1_TAC THENL
     [ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE THEN
    MAP_EVERY EXISTS_TAC [`h:real->B`; `M:num`] THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMAN_SUBSET_GAMMA1;
                    GSYM MAT2_TPOW_1;
                    CONGRUENCE_SUBGROUP_1_TRANSLATION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE THEN
    MAP_EVERY EXISTS_TAC [`h:real->B`; `(M:num) * (l:num) * (l':num)`] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0; MULT_EQ_0; IN_INTER;
                 GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                 CONGRUENCE_SUBGROUP_0_TRANSLATION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`; `l':num`]
      RELFINRANK_X1_HECKE_COMPOSITUM_EQ_MUL) THEN
    ASM_REWRITE_TAC[x1_function_field; x1_function_field_c;
                    x1x0_function_field_c] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l':num`; `l:num`]
    RELFINRANK_X1_HECKE_COMPOSITUM_EQ_MUL) THEN
  ASM_REWRITE_TAC[x1_function_field; x1_function_field_c;
                  x1x0_function_field_c] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; DISCH_THEN ACCEPT_TAC]);;

(* Hecke operators on J_1(M) at two primes commute.                           *)

let HECKE_OPERATOR_ONE_BAR_COMM = prove
 (`!(k:B ring) (h:real->B) M l l'.
     ~(M = 0) /\ prime l /\ prime l'
     ==> !x. x IN group_carrier(jone k h M)
             ==> hecke_operator_one_bar k h M l
                   (hecke_operator_one_bar k h M l' x) =
                 hecke_operator_one_bar k h M l'
                   (hecke_operator_one_bar k h M l x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_OPERATOR_ONE_BAR_COMM_OF_DIV_COMM THEN
  CONJ_TAC THENL [ASM_MESON_TAC[COPRIME_PRIME_PRIME]; ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC HECKE_DIV_ONE_BAR_COMM THEN
  ASM_REWRITE_TAC[]);;

the_interface := jonehecke_opcomm_saved_interface;;
