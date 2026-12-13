(* ========================================================================= *)
(* Frobenius's density theorem in galrep.ml's consumers. galrep.ml states    *)
(* its Chebotarev-type theorems under the named hypothesis                   *)
(* frobenius_density, for the finite Galois subfields of k (its section on   *)
(* Frobenius's density theorem). frobdensity.ml proves the hypothesis for    *)
(* every finite Galois subfield of a field of characteristic 0               *)
(* (FINITE_GALOIS_SUBFIELD_FROBENIUS_DENSITY), so it holds outright          *)
(* (FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS, folding the definition; and   *)
(* for every number field Galois over Q, FROBENIUS_DENSITY_NUMBER_FIELD).    *)
(* This file gives the 13 consequences without the hypothesis, each under    *)
(* galrep's name with the suffix _UNCOND and galrep's statement minus the    *)
(* frobenius_density conjunct. galrep.ml keeps the conditional forms, which  *)
(* need no analytic number theory, so users that do not need the             *)
(* unconditional forms avoid frobdensity.ml's closure                        *)
(* (Multivariate/realanalysis.ml and the Dedekind zeta function); those that *)
(* do (twprimes.ml's choice of Taylor-Wiles primes) load this file. Two last *)
(* sections use the density theorem directly: Frobenius elements at primes   *)
(* congruent to 1 modulo N that are not unipotent, for absolutely            *)
(* irreducible residual representations; Frobenius elements in the cosets of *)
(* an open subgroup; and the unipotent local type of adic representations    *)
(* with the same characteristic polynomials at Frobenius elements.           *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 23 theorems of this file are kept.  *)

needs "FLT/galrep.ml";;
needs "FLT/frobdensity.ml";;
needs "FLT/galrepcond.ml";;

(* ------------------------------------------------------------------------- *)
(* The folds. FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS is frobdensity.ml's  *)
(* FINITE_GALOIS_SUBFIELD_FROBENIUS_DENSITY with galrep.ml's definition      *)
(* folded, in the hypothesis form of galrep's consumers;                     *)
(* FROBENIUS_DENSITY_NUMBER_FIELD is the same for a number field Galois over *)
(* Q (NUMBER_FIELD_FROBENIUS_PRIME_EXISTS).                                  *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS = prove
 (`!(k:A ring) e.
        ring_char k = 0 /\
        e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> frobenius_density(subfield_generated k e)`,
  REWRITE_TAC[frobenius_density] THEN
  MATCH_ACCEPT_TAC FINITE_GALOIS_SUBFIELD_FROBENIUS_DENSITY);;

(* ------------------------------------------------------------------------- *)
(* The unconditional forms, in galrep.ml's order: the Frobenius elements     *)
(* over k (FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ_UNCOND,                   *)
(* FROBENIUS_DENSITY_GALOIS_GROUP_UNCOND); characters and characteristic     *)
(* polynomials determined at Frobenius elements, at finite level and adic    *)
(* (GALOIS_CHARACTER_EQ_OF_FROBENIUS_UNCOND to                               *)
(* GALOIS_REP_CHARPOLY_EQ_MAP_OF_FROBENIUS_UNCOND); unipotent Frobenius and  *)
(* equivalence by characteristic polynomials                                 *)
(* (GALOIS_REP_NOT_ABSOLUTELY_IRREDUCIBLE_OF_UNIPOTENT_FROBENIUS_UNCOND,     *)
(* GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND,                            *)
(* GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND); determinants and the *)
(* cyclotomic character (GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS_UNCOND, *)
(* GALOIS_REP_DET_CYCLOTOMIC_POW_OF_FROBENIUS_UNCOND). Each follows from     *)
(* galrep's theorem and the fold; the last gives det r(g) = b^d whenever g   *)
(* acts on the p-th roots of unity as x |-> x^b, by CYCLOTOMIC_CHARACTER     *)
(* (GALOIS_REP_DET_POW_OF_FROBENIUS_ROOTS_OF_UNITY).                         *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ_UNCOND = prove
 (`!(k:A ring) e s t.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        s IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        FINITE t
        ==> ?p v m f c j.
              prime p /\ ~(p IN t) /\ valuation_lies_over k (v,m) p /\
              is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
              c IN group_carrier
                    (galois_group(subfield_generated k {},k) I) /\
              (!x. x IN e
                   ==> s x =
                       group_conjugation
                        (galois_group(subfield_generated k {},k) I) c
                        (group_pow
                          (galois_group(subfield_generated k {},k) I)
                          f j) x) /\
              (?i. !x. x IN e
                       ==> group_pow
                            (galois_group(subfield_generated k {},k) I)
                            s i x =
                           group_conjugation
                            (galois_group(subfield_generated k {},k) I)
                            c f x) /\
              (!v' m'. valuation_lies_over k (v',m') p
                       ==> group_carrier
                            (inertia_group(subfield_generated k {},
                                           subfield_generated k e) I
                              (ring_of_integers(subfield_generated k e))
                              (m' INTER
                               ring_carrier(ring_of_integers
                                             (subfield_generated k e)))) =
                           {I})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS]);;

let FROBENIUS_DENSITY_GALOIS_GROUP_UNCOND = prove
 (`!(k:A ring) e s t.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        s IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        FINITE t
        ==> ?p v m f c j.
              prime p /\ ~(p IN t) /\ valuation_lies_over k (v,m) p /\
              is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
              c IN group_carrier
                    (galois_group(subfield_generated k {},k) I) /\
              (!x. x IN e
                   ==> s x =
                       group_conjugation
                        (galois_group(subfield_generated k {},k) I) c
                        (group_pow
                          (galois_group(subfield_generated k {},k) I)
                          f j) x) /\
              (!v' m'. valuation_lies_over k (v',m') p
                       ==> group_carrier
                            (inertia_group(subfield_generated k {},
                                           subfield_generated k e) I
                              (ring_of_integers(subfield_generated k e))
                              (m' INTER
                               ring_carrier(ring_of_integers
                                             (subfield_generated k e)))) =
                           {I})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL FROBENIUS_DENSITY_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS]);;

let GALOIS_REP_ADIC_CHARPOLY_EQ_OF_FROBENIUS_UNCOND = prove
 (`!(k:A ring) (a:R ring) j (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_adic (subfield_generated k {},k) I a j r1 /\
        galois_rep_adic (subfield_generated k {},k) I a j r2 /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_charpoly a (r1 f) = ring_matrix_charpoly a (r2 f))
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_charpoly a (r1 g) =
                    ring_matrix_charpoly a (r2 g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GALOIS_REP_ADIC_CHARPOLY_EQ_OF_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS]);;

let GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS_UNCOND = prove
 (`!(k:A ring) (a:R ring) (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r1 /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r2 /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r1 /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r2 /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace a (r1 f) = ring_matrix_trace a (r2 f) /\
                ring_matrix_det a (r1 f) = ring_matrix_det a (r2 f))
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_charpoly a (r1 g) =
                    ring_matrix_charpoly a (r2 g) /\
                    ring_matrix_trace a (r1 g) = ring_matrix_trace a (r2 g) /\
                    ring_matrix_det a (r1 g) = ring_matrix_det a (r2 g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS]);;

let GALOIS_REP_ADIC_TRACE_DET_EQ_OF_FROBENIUS_UNCOND = prove
 (`!(k:A ring) (a:R ring) j (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_adic (subfield_generated k {},k) I a j r1 /\
        galois_rep_adic (subfield_generated k {},k) I a j r2 /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace a (r1 f) = ring_matrix_trace a (r2 f) /\
                ring_matrix_det a (r1 f) = ring_matrix_det a (r2 f))
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_charpoly a (r1 g) =
                    ring_matrix_charpoly a (r2 g) /\
                    ring_matrix_trace a (r1 g) = ring_matrix_trace a (r2 g) /\
                    ring_matrix_det a (r1 g) = ring_matrix_det a (r2 g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GALOIS_REP_ADIC_TRACE_DET_EQ_OF_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS]);;

let GALOIS_REP_NOT_ABSOLUTELY_IRREDUCIBLE_OF_UNIPOTENT_FROBENIUS_UNCOND = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2) N s S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        field a /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r /\
        N normal_subgroup_of
          galois_group(subfield_generated k {},k) I /\
        FINITE s /\ s SUBSET ring_carrier k /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I) /\
             (!x. x IN s ==> g x = x)
             ==> g IN N) /\
        (!x y. x IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               y IN group_carrier
                     (galois_group(subfield_generated k {},k) I)
               ==> group_mul (galois_group(subfield_generated k {},k) I)
                    (group_mul
                      (galois_group(subfield_generated k {},k) I) x y)
                    (group_inv
                      (galois_group(subfield_generated k {},k) I)
                      (group_mul
                        (galois_group(subfield_generated k {},k) I)
                        y x)) IN N) /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
            f IN N
            ==> ring_matrix_trace a (r f) = ring_add a (ring_1 a) (ring_1 a) /\
                ring_matrix_det a (r f) = ring_1 a)
        ==> ~galois_rep_absolutely_irreducible
              (subfield_generated k {},k) I a r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL
    GALOIS_REP_NOT_ABSOLUTELY_IRREDUCIBLE_OF_UNIPOTENT_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS]);;

let GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND = prove
 (`!(k:A ring) (a:R ring) (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        field a /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r1 /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r2 /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r1 /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r2 /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          a r1 /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_charpoly a (r1 f) = ring_matrix_charpoly a (r2 f))
        ==> galois_rep_equiv (subfield_generated k {},k) I a r1 r2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS]);;

let GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND = prove
 (`!(k:A ring) (a:R ring) j (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        local_ring a /\ noetherian_ring a /\ maximal_ideal a j /\
        galois_rep_adic (subfield_generated k {},k) I a j r1 /\
        galois_rep_adic (subfield_generated k {},k) I a j r2 /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring a j) (\g. ring_matrix_map (ring_coset a j) (r1 g)) /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_charpoly a (r1 f) = ring_matrix_charpoly a (r2 f))
        ==> galois_rep_equiv (subfield_generated k {},k) I a r1 r2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS]);;

let GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS_UNCOND = prove
 (`!(k:A ring) (a:R ring) j (r:(A->A)->R^N^N) p S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = p EXP n) /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_adic (subfield_generated k {},k) I a j r /\
        prime p /\ ring_of_num a p IN j /\ FINITE S /\
        (!q v m f.
            prime q /\ ~(q IN S) /\ valuation_lies_over k (v,m) q /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) q f
            ==> ring_matrix_det a (r f) = ring_of_num a q)
        ==> galois_rep_det_cyclotomic (subfield_generated k {},k) I
              a j r p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius elements at primes congruent to 1 modulo N.                     *)
(* Let k be an algebraic closure of Q and r an absolutely irreducible        *)
(* residual representation of Gal(k/Q) of rank 2. For N <> 0 and a finite    *)
(* set S, some Frobenius element f at a prime l outside S with l == 1 (mod   *)
(* N) has det r(f) = 1 and tr r(f) <> 2                                      *)
(* (GALOIS_REP_FROBENIUS_CONG_1_NONUNIPOTENT). Otherwise every Frobenius     *)
(* element at a prime outside S and the divisors of N would be unipotent if  *)
(* it lay in the kernel of g |-> (chi_N(g), det r(g)), a normal subgroup     *)
(* with abelian quotient containing the subgroup that fixes the level of r   *)
(* and a primitive N-th root of unity (CYCLOTOMIC_CHARACTER_KERNEL_Q; such a *)
(* Frobenius element has chi_N(f) = l mod N, QBAR_CYCLOTOMIC_FROBENIUS),     *)
(* against                                                                   *)
(* GALOIS_REP_NOT_ABSOLUTELY_IRREDUCIBLE_OF_UNIPOTENT_FROBENIUS_UNCOND. The  *)
(* characteristic polynomial of a 2 x 2 matrix m takes the value x^2 - tr(m) *)
(* x + det(m) at x (RING_MATRIX_CHARPOLY_EVAL_2), so that of r(f) does not   *)
(* vanish at 1, with l prime to a given M <> 0                               *)
(* (GALOIS_REP_FROBENIUS_CONG_1_CHARPOLY_1_NONZERO).                         *)
(* Over a field of prime characteristic p, N p in place of N gives tr r(f)   *)
(* <> l + 1 with l outside S and prime to N                                  *)
(* (GALOIS_REP_FROBENIUS_CONG_1_TRACE_NE).                                   *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_FROBENIUS_CONG_1_NONUNIPOTENT = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2) N S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        residual_galois_rep (subfield_generated k {},k) I a r /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          a r /\
        ~(N = 0) /\ FINITE S
        ==> ?p v m f. prime p /\ ~(p IN S) /\ (p == 1) (mod N) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f /\
                      ring_matrix_det a (r f) = ring_1 a /\
                      ~(ring_matrix_trace a (r f) =
                        ring_add a (ring_1 a) (ring_1 a))`,
  let lemma = prove
   (`!(G:K group) (H:L group) (f:K->L) x y.
          group_homomorphism(G,H) f /\ abelian_group H /\
          x IN group_carrier G /\ y IN group_carrier G
          ==> group_mul G (group_mul G x y) (group_inv G (group_mul G y x)) IN
              group_kernel(G,H) f`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
    SUBGOAL_THEN `(f:K->L) x IN group_carrier H /\ f y IN group_carrier H`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G:K group,H:L group) f` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `abelian_group(H:L group)` THEN REWRITE_TAC[abelian_group] THEN
    DISCH_THEN(MP_TAC o SPECL [`(f:K->L) x`; `(f:K->L) y`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated (k:A ring) {},k) I`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z:A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s0:A->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [galois_rep_finite_level]) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated (k:A ring) {},k) I,
      unit_group(integer_mod_ring N)) (cyclotomic_character k N) /\
    group_homomorphism
     (galois_group(subfield_generated (k:A ring) {},k) I,
      unit_group(a:R ring)) (\g. ring_matrix_det a ((r:(A->A)->R^2^2) g))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_HOMOMORPHISM THEN
      EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group(a:R ring):(R^2^2)group` THEN
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_DET]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
    TAUT `~(a /\ b /\ c /\ d /\ e /\ f /\ ~g) <=>
          a /\ b /\ c /\ d /\ e /\ f ==> g`]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a:R ring`; `r:(A->A)->R^2^2`;
    `group_kernel
      (galois_group(subfield_generated (k:A ring) {},k) I,
       unit_group(integer_mod_ring N)) (cyclotomic_character k N) INTER
     group_kernel
      (galois_group(subfield_generated (k:A ring) {},k) I,
       unit_group(a:R ring)) (\g. ring_matrix_det a ((r:(A->A)->R^2^2) g))`;
    `(z:A) INSERT s0`; `{q:num | q divides N} UNION S`]
   GALOIS_REP_NOT_ABSOLUTELY_IRREDUCIBLE_OF_UNIPOTENT_FROBENIUS_UNCOND) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET; FINITE_UNION] THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_OF_INTER; NORMAL_SUBGROUP_GROUP_KERNEL;
               FINITE_DIVISORS; IN_INTER] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`; `z:A`]
      CYCLOTOMIC_CHARACTER_KERNEL_Q) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED; IN_SING;
                 NOT_IN_EMPTY] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `(g:A->A) IN group_carrier
          (galois_group(subfield_generated (k:A ring) {},k) I)` THEN
      ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED] THEN SIMP_TAC[] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[group_kernel; IN_ELIM_THM; UNIT_GROUP] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `s0:A->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM; group_kernel;
              UNIT_GROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`; `m:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `N:num`;
                 `z:A`; `f:A->A`] QBAR_CYCLOTOMIC_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_REM_EQ; num_congruent] THEN
  MESON_TAC[INT_CONG_SYM]);;

let GALOIS_REP_FROBENIUS_CONG_1_TRACE_NE = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2) p N S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        residual_galois_rep (subfield_generated k {},k) I a r /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          a r /\
        prime p /\ ring_char a = p /\ ~(N = 0) /\ FINITE S
        ==> ?l v m f. prime l /\ ~(l IN S) /\ ~(l divides N) /\
                      (l == 1) (mod N) /\
                      valuation_lies_over k (v,m) l /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) l f /\
                      ~(ring_matrix_trace a (r f) =
                        ring_add a (ring_of_num a l) (ring_1 a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:R ring`; `r:(A->A)->R^2^2`; `N * p:num`;
                 `{q:num | q divides N} UNION S`]
    GALOIS_REP_FROBENIUS_CONG_1_NONUNIPOTENT) THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; FINITE_UNION; MULT_EQ_0; PRIME_IMP_NZ] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:num` THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(l == 1) (mod N) /\ (l == 1) (mod p)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(l == 1) (mod (N * p))` THEN CONV_TAC NUMBER_RULE;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_of_num a l = ring_1 (a:R ring)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Open subgroups and local types. For an open subgroup H of G = Gal(k/Q), s *)
(* in G and M <> 0, there are a Frobenius element f at a prime p not         *)
(* dividing M, c in G and n with c f^n c^-1 s^-1 in H, and j with c f c^-1   *)
(* (s^j)^-1 in H (GALOIS_GROUP_OPEN_SUBGROUP_FROBENIUS_CONJ_POW):            *)
(* H contains the fixing group of a finite Galois subfield e                 *)
(* (OPEN_IN_KRULL_TOPOLOGY_SUBGROUP, FINITE_GALOIS_SUBFIELDS_FINITE), a      *)
(* normal subgroup (GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL), and w     *)
(* s^-1 lies in it when w agrees with s on e                                 *)
(* (FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ_UNCOND gives such w). Adic       *)
(* representations over a local Noetherian ring with the same characteristic *)
(* polynomials at the Frobenius elements outside a finite set have the same  *)
(* ones everywhere (GALOIS_REP_ADIC_CHARPOLY_EQ_OF_FROBENIUS_UNCOND), so     *)
(* they are unipotent on inertia at the same primes                          *)
(* (GALOIS_REP_ADIC_UNIPOTENT_ON_INERTIA_AT_OF_FROBENIUS; galrepcond.ml's    *)
(* GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_CHARPOLY_EQ).                          *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ADIC_UNIPOTENT_ON_INERTIA_AT_OF_FROBENIUS = prove
 (`!(k:A ring) (a:R ring) j (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_adic (subfield_generated k {},k) I a j r1 /\
        galois_rep_adic (subfield_generated k {},k) I a j r2 /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_charpoly a (r1 f) = ring_matrix_charpoly a (r2 f))
        ==> (!q. galois_rep_unipotent_on_inertia_at
                   (subfield_generated k {},k) I a r1 q <=>
                 galois_rep_unipotent_on_inertia_at
                   (subfield_generated k {},k) I a r2 q) /\
            (!q v m f.
                valuation_lies_over k (v,m) q /\
                is_frobenius_at (subfield_generated k {},k) I (v,m) q f
                ==> ring_matrix_charpoly a (r1 f) =
                    ring_matrix_charpoly a (r2 f))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GALOIS_REP_ADIC_CHARPOLY_EQ_OF_FROBENIUS_UNCOND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_CHARPOLY_EQ THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC
     `is_frobenius_at (subfield_generated (k:A ring) {},k) I
        (v,m) q (f:A->A)` THEN
    REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]]);;
