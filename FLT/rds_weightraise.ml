(* ========================================================================= *)
(* The lemma of Deligne and Serre on raising the weight from one to two.     *)
(*                                                                           *)
(* DS_WEIGHT_TWO_EIGENFORM_OF_WEIGHT_ONE: let g be a cusp form of weight one *)
(* on Gamma_1(N) with qcoefficient (&1) g 1 = Cx(&1) that satisfies the      *)
(* Hecke relations with a Dirichlet character eps modulo N at the primes p   *)
(* not dividing N, let R be a subring of the complex numbers that contains   *)
(* the values of eps and the coefficients qcoefficient (&1) g p at these     *)
(* primes, and let ph be a ring homomorphism from R to a finite field kf.    *)
(* Then there are a level M whose prime divisors are those of N and the      *)
(* characteristic of kf, a Dirichlet character eta modulo M, a normalized    *)
(* eigenform f of weight two with character eta on Gamma_1(M)                *)
(* (gamma1_eigenform_with: an eigenform of all the operators T_p, p not      *)
(* dividing M, and U_p, p dividing M), and a homomorphism ph' from a subring *)
(* R' to kf such that for the primes p not dividing M                        *)
(*     ph'(qcoefficient (&1) f p) = ph(qcoefficient (&1) g p),  ph'(eta p) * *)
(*     p = ph(eps p).                                                        *)
(* This is the first half of the reduction of lt_residual_ds_hyp (the        *)
(* residual representation of a weight one form, FLT/ltresidual.ml) to       *)
(* the Galois representations of eigenforms of weight two; no Galois theory  *)
(* is used here.                                                             *)
(*                                                                           *)
(* The proof, with p the characteristic of kf (Deligne and Serre, Formes     *)
(* modulaires de poids 1, section 6; the multiplier is the Eisenstein series *)
(* of weight one and conductor p instead of one of level one and weight      *)
(* p - 1, so that the weight stays two):                                     *)
(*                                                                           *)
(*  1. g has nebentypus eps (GAMMA1_HAS_NEBENTYPUS_OF_QCOEFF_HECKE_EIGEN,    *)
(*     from GAMMA1_DIAMOND_PRIME_EQ_OF_QCOEFF_RELATION and                   *)
(*     GAMMA1_HAS_NEBENTYPUS_OF_PRIME_DIAMOND of FLT/mf_nebeneigen.ml).      *)
(*  2. The depleted form g1 of level N * N EXP 2 (GAMMA1_NEBENTYPUS_         *)
(*     DEPLETION, FLT/mf_nebentypus.ml) has the character eps, ALL its       *)
(*     coefficients in R (HECKE_RELATION_QCOEFF_IN_SUBRING: induction on n   *)
(*     with a prime factor) and the relations with the eigenvalues of g      *)
(*     (GAMMA1_NEBENTYPUS_DEPLETION_QCOEFF_IN_SUBRING).                      *)
(*  3. For p odd let z be a root of unity of order p - 1. The homomorphism   *)
(*     ph extends to ph1 on R1 = R[z]                                        *)
(*     (RING_HOMOMORPHISM_EXTEND_ROOT_OF_UNITY of FLT/rds_algebra.ml).       *)
(*     ph1(z) has order p - 1 in kf (RING_ORDER_HOMOMORPHIC_IMAGE: a ring    *)
(*     homomorphism of an integral domain keeps the order of a root of unity *)
(*     whose order is not 0 in the target), so every (p - 1)-th root of      *)
(*     unity of kf is a power of ph1(z) (ROOTS_OF_UNITY_RING_ORDER), and     *)
(*     chi a = z pow e(a) with ph1(z) pow e(a) = 1 / a in kf is a Dirichlet  *)
(*     character modulo p with ph1(chi a) * a = 1                            *)
(*     (DS_CHARACTER_CONGRUENT_INVERSE). It is odd                           *)
(*     (DS_CHARACTER_CONGRUENT_INVERSE_ODD), not principal, hence primitive  *)
(*     (PRIMCHAR_PRIME), and the sum of a * chi a over a < p maps to p - 1,  *)
(*     which is not 0 in kf (DS_CHARACTER_CONGRUENT_INVERSE_VSUM).           *)
(*  4. gm = -2 p E, E the Eisenstein series of weight one of chi             *)
(*     (WEIGHT_ONE_EISENSTEIN_PRIMITIVE_ODD_FULL, FLT/mf_w1cards.ml),        *)
(*     has its coefficients in R1; under ph1 the constant term is not 0 and  *)
(*     the others are 0 (DS_EISENSTEIN_MULTIPLE_CONGRUENT). For p = 2 the    *)
(*     same with chi4 modulo 4, R1 = R and gm = 4 E                          *)
(*     (DS_WEIGHT_ONE_FORM_CONGRUENT_CONSTANT has both cases).               *)
(*  5. hh = gm * g1 is a cusp form of weight two on Gamma_1((N * N EXP 2) *  *)
(*     q), q = p or 4, with nebentypus chi * eps                             *)
(*     (MODULAR_FORM_CHAR_MUL_GAMMA1_NEBENTYPUS), and its coefficients are   *)
(*     congruent to those of g1 times the constant term of gm                *)
(*     (DS_CAUCHY_PRODUCT_CONGRUENT).                                        *)
(*  6. Since ph1(chi p) * p = 1, the Hecke operators of weight two and       *)
(*     character chi * eps act on hh modulo the kernel of ph1 as those of    *)
(*     weight one and character eps act on g1: hh is an eigenvector modulo   *)
(*     the kernel with the eigenvalues of g (DS_HECKE_CONGRUENT_OF_PRODUCT). *)
(*  7. The lifting theorem of Deligne and Serre (Lemme 6.11) in the form     *)
(*     with the operators at all primes (EXISTS_HECKE_UOP_EIGEN_REDUCTION_   *)
(*     EQ_OF_QCOEFF_HECKE_CONGR: the proof of EXISTS_HECKE_EIGEN_REDUCTION_  *)
(*     EQ_OF_QCOEFF_HECKE_CONGR of FLT/dsreseigen.ml with the family of      *)
(*     all primes) and GAMMA1_EIGENFORM_WITH_NORMALIZE                       *)
(*     (FLT/mf_eigennormal.ml) give the eigenform f                          *)
(*     (EXISTS_EIGENFORM_REDUCTION_EQ_OF_QCOEFF_HECKE_CONGR).                *)
(*                                                                           *)
(* Loading. The closure is that of the five files dsreseigen.ml,             *)
(* mf_nebeneigen.ml, mf_eigennormal.ml, mf_w1cards.ml and mf_sixsq.ml of     *)
(* FLT, and FLT/rds_algebra.ml with the six files that only it               *)
(* needs. dsreseigen.ml comes first, from the state in which                 *)
(* this file is entered. Three of the other files have no priority calls of  *)
(* their own (gamma1heckediag.ml, mf_nebeneigen.ml, mf_eigennormal.ml of     *)
(* FLT) and would be read with the complex numbers on top, a state they      *)
(* have in no fresh load of a file of the tree. So the files before each of  *)
(* them are loaded by needs lines of their own, and the numeral priorities   *)
(* of a fresh load of FLT/mf_nebeneigen.ml (the calls prioritize_num,        *)
(* _real, _complex, _int in this order: int on top) are set before           *)
(* FLT/mf_g0ptrace.ml and before each of the three.                          *)
(* FLT/rds_algebra.ml comes last, after the calls prioritize_complex,        *)
(* _int, _real, _num (num on top, the complex numbers last): the six files   *)
(* that only it needs (Algebra/integral.ml, ANT/local_fields.ml and          *)
(* dvrextension.ml, localfield_hensel.ml, localfield_units.ml,               *)
(* localfield_ext.ml of FLT) are then read under the priorities of a         *)
(* fresh load of FLT/rds_algebra.ml, in which the complex numbers are        *)
(* not loaded yet.                                                           *)
(* type_invention_error is switched off before every needs line and put      *)
(* back after the last one. For its own text the file calls                  *)
(* prioritize_complex, _int, _real, _num (num on top: the state in which the *)
(* text of FLT/dsreseigen.ml is read) and restores the interface at the      *)
(* end; the types are annotated wherever the reading of a quoted term could  *)
(* depend on the priorities.                                                 *)
(* ========================================================================= *)

let rds_weightraise_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/dsreseigen.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_g0ptrace.ml";;
type_invention_error := false;;
needs "FLT/mf_primperiod.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/gamma1heckediag.ml";;
type_invention_error := false;;
needs "FLT/mf_gammahhecke.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_nebeneigen.ml";;
type_invention_error := false;;
needs "FLT/mf_primitiveform.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_eigennormal.ml";;
type_invention_error := false;;
needs "FLT/mf_w1cards.ml";;
type_invention_error := false;;
needs "FLT/mf_sixsq.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/rds_algebra.ml";;
type_invention_error := rds_weightraise_saved_tie;;

let rds_weightraise_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism from an integral domain is injective on the n-th      *)
(* roots of unity when n is not 0 in the target (ROOTS_OF_UNITY_EQ_MOD_IDEAL *)
(* for the kernel), hence it keeps the multiplicative order of an element    *)
(* whose order is not 0 in the target (RING_ORDER_MONOMORPHIC_IMAGE is the   *)
(* case of a monomorphism).                                                  *)
(* ------------------------------------------------------------------------- *)

let ROOTS_OF_UNITY_EQ_RING_HOMOMORPHISM = prove
 (`!(r:A ring) (s:B ring) (f:A->B) n x y.
        integral_domain r /\ ring_homomorphism(r,s) f /\
        ~(ring_of_num s n = ring_0 s) /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_pow r x n = ring_1 r /\ ring_pow r y n = ring_1 r /\
        f x = f y
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_kernel(r,s) (f:A->B)`; `n:num`; `x:A`; `y:A`]
   ROOTS_OF_UNITY_EQ_MOD_IDEAL) THEN
  ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL; IN_RING_KERNEL_SUB] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
  FIRST_ASSUM(fun th ->
    ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]));;

let RING_ORDER_HOMOMORPHIC_IMAGE = prove
 (`!(r:A ring) (s:B ring) (f:A->B) z.
        integral_domain r /\ ring_homomorphism(r,s) f /\
        z IN ring_carrier r /\
        ~(ring_of_num s (ring_order r z) = ring_0 s)
        ==> ring_order s (f z) = ring_order r z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = ring_order r (z:A)` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num (s:B ring) 0 = ring_0 s)` THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->B) z IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow r (z:A) n = ring_1 r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ORDER_EQ_LEAST] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z:A`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `f:A->B`; `n:num`; `ring_pow r (z:A) d`;
    `ring_1 r:A`] ROOTS_OF_UNITY_EQ_RING_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_1; RING_POW_ONE] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW_POW; RING_POW_EQ_1] THEN CONV_TAC NUMBER_RULE;
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                     MATCH_MP RING_HOMOMORPHISM_1 th])];
    ASM_SIMP_TAC[RING_POW_EQ_1] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Subrings of the complex numbers with a homomorphism to a ring: closure    *)
(* and homomorphism clauses in the complex notation, in the form the         *)
(* simplifier uses below. (Baker/lemmas.ml has the closure clauses as        *)
(* COMPLEX_SUBRING_CLOSED and COMPLEX_SUBRING_VSUM; that file is not in the  *)
(* closure of this one.)                                                     *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_SUBRING_CLAUSES = prove
 (`!(R:complex->bool).
        R subring_of complex_ring
        ==> (!x y. x IN R /\ y IN R ==> x + y IN R) /\
            (!x y. x IN R /\ y IN R ==> x * y IN R) /\
            (!x. x IN R ==> --x IN R) /\
            (!m. Cx(&m) IN R) /\
            (!x m. x IN R ==> x pow m IN R)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `R:complex->bool`] IN_SUBRING_POW) THEN
  MP_TAC(ISPECL [`complex_ring`; `R:complex->bool`] IN_SUBRING_NUM) THEN
  MP_TAC(ISPECL [`complex_ring`; `R:complex->bool`] IN_SUBRING_NEG) THEN
  MP_TAC(ISPECL [`complex_ring`; `R:complex->bool`] IN_SUBRING_MUL) THEN
  MP_TAC(ISPECL [`complex_ring`; `R:complex->bool`] IN_SUBRING_ADD) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM;
                  COMPLEX_RING_POW] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let COMPLEX_SUBRING_HOMOMORPHISM_CLAUSES = prove
 (`!(R:complex->bool) (kf:K ring) (ph:complex->K).
        R subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring R,kf) ph
        ==> (!x y. x IN R /\ y IN R ==> x + y IN R) /\
            (!x y. x IN R /\ y IN R ==> x * y IN R) /\
            (!x. x IN R ==> --x IN R) /\
            (!m. Cx(&m) IN R) /\
            (!x m. x IN R ==> x pow m IN R) /\
            (!x. x IN R ==> ph x IN ring_carrier kf) /\
            (!x y. x IN R /\ y IN R
                   ==> ph(x + y) = ring_add kf (ph x) (ph y)) /\
            (!x y. x IN R /\ y IN R
                   ==> ph(x * y) = ring_mul kf (ph x) (ph y)) /\
            (!x. x IN R ==> ph(--x) = ring_neg kf (ph x)) /\
            (!m. ph(Cx(&m)) = ring_of_num kf m) /\
            (!x m. x IN R ==> ph(x pow m) = ring_pow kf (ph x) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_SUBRING_CLAUSES) THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring R`; `kf:K ring`; `ph:complex->K`]
   RING_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring R`; `kf:K ring`; `ph:complex->K`]
   RING_HOMOMORPHISM_RING_OF_NUM) THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring R`; `kf:K ring`; `ph:complex->K`]
   RING_HOMOMORPHISM_NEG) THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring R`; `kf:K ring`; `ph:complex->K`]
   RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring R`; `kf:K ring`; `ph:complex->K`]
   RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring R`; `kf:K ring`; `ph:complex->K`]
   RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
               RING_OF_NUM_SUBRING_GENERATED; COMPLEX_RING_CLAUSES;
               COMPLEX_RING_OF_NUM; COMPLEX_RING_POW] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let COMPLEX_SUBRING_HOMOMORPHISM_VSUM_ZERO = prove
 (`!(R:complex->bool) (kf:K ring) (ph:complex->K) (f:A->complex) s.
        R subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring R,kf) ph /\
        FINITE s /\
        (!i. i IN s ==> f i IN R /\ ph(f i) = ring_0 kf)
        ==> vsum s f IN R /\ ph(vsum s f) = ring_0 kf`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`R:complex->bool`; `kf:K ring`; `ph:complex->K`]
    COMPLEX_SUBRING_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; RING_OF_NUM_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; RING_ADD_LZERO; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* The nebentypus from the Hecke relations at the primes not dividing the    *)
(* level, written with qcoefficient (&1) g (p * n).                          *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_HAS_NEBENTYPUS_OF_QCOEFF_HECKE_EIGEN = prove
 (`!N k (eps:num->complex) (g:complex->complex).
        ~(N = 0) /\ 1 <= k /\ cusp_form k (congruence_subgroup_1 N) g /\
        dirichlet_character N eps /\
        (!p. prime p /\ ~(p divides N)
             ==> ?lam. !n. qcoefficient (&1) g (p * n) +
                           eps p * Cx(&p) pow (k - 1) *
                           (if p divides n then qcoefficient (&1) g (n DIV p)
                            else Cx(&0)) =
                           lam * qcoefficient (&1) g n)
        ==> gamma1_has_nebentypus N k eps g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GAMMA1_HAS_NEBENTYPUS_OF_PRIME_DIAMOND THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `lam:complex`) THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `g:complex->complex`;
                `(eps:num->complex) p`; `p:num`; `lam:complex`]
    GAMMA1_DIAMOND_PRIME_EQ_OF_QCOEFF_RELATION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A sequence with a(1) in a subring R that satisfies the Hecke relations    *)
(* at the primes not dividing N, with eigenvalues and character values in    *)
(* R, has a(n) in R for the n prime to N.                                    *)
(* ------------------------------------------------------------------------- *)

let HECKE_RELATION_QCOEFF_IN_SUBRING = prove
 (`!N k (eps:num->complex) (lam:num->complex) (a:num->complex)
    (R:complex->bool).
        R subring_of complex_ring /\ a 1 IN R /\
        (!p. prime p /\ ~(p divides N) ==> lam p IN R /\ eps p IN R) /\
        (!p n. prime p /\ ~(p divides N)
               ==> a(p * n) +
                   eps p * Cx(&p) pow (k - 1) *
                   (if p divides n then a(n DIV p) else Cx(&0)) =
                   lam p * a n)
        ==> !n. ~(n = 0) /\ coprime(n,N) ==> a n IN R`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "L") (LABEL_TAC "T")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_SUBRING_CLAUSES) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN STRIP_TAC THEN
  ASM_CASES_TAC `(n:num) = 1` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN
   `~(p = 0) /\ ~(m = 0) /\ coprime(p:num,N) /\ coprime(m:num,N)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(p * m:num,N)` THEN
    UNDISCH_TAC `~((p:num) * m = 0)` THEN
    REWRITE_TAC[MULT_EQ_0; COPRIME_LMUL] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:num) divides N)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_REWRITE_TAC[GSYM(MATCH_MP PRIME_COPRIME_EQ th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= (p:num)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_GE_2); ALL_TAC] THEN
  SUBGOAL_THEN `(m:num) < p * m` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `(m:num) < p * m <=> 1 * m < p * m`] THEN
    REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:num->complex) m IN R` ASSUME_TAC THENL
   [REMOVE_THEN "IH" (MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(if p divides m then (a:num->complex)(m DIV p) else Cx(&0)) IN R`
  ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    SUBGOAL_THEN `~(d = 0) /\ coprime(d:num,N)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `coprime(p * d:num,N)` THEN
      UNDISCH_TAC `~((p:num) * d = 0)` THEN
      REWRITE_TAC[MULT_EQ_0; COPRIME_LMUL] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN `(d:num) < p * d` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[ARITH_RULE `(d:num) < p * d <=> 1 * d < p * d`] THEN
      REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(d:num) < p * p * d` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `p * d:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "IH" (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "L" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `Cx(&p) pow (k - 1) IN R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&p) pow (k - 1) *
    (if p divides m then (a:num->complex)(m DIV p) else Cx(&0)) IN R`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(eps:num->complex) p * Cx(&p) pow (k - 1) *
    (if p divides m then (a:num->complex)(m DIV p) else Cx(&0)) IN R`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "T" (MP_TAC o SPECL [`p:num`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (COMPLEX_RING
   `(x:complex) + y = z ==> x = z + --y`)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The depleted form of level N * N EXP 2 keeps the character, has all its   *)
(* coefficients in R and satisfies the relations with the eigenvalues of the *)
(* given form.                                                               *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_NEBENTYPUS_DEPLETION_QCOEFF_IN_SUBRING = prove
 (`!N k (eps:num->complex) (g:complex->complex) (R:complex->bool).
        ~(N = 0) /\ 1 <= k /\ dirichlet_character N eps /\
        gamma1_has_nebentypus N k eps g /\
        qcoefficient (&1) g 1 = Cx(&1) /\
        (!p n. prime p /\ ~(p divides N)
               ==> qcoefficient (&1) g (p * n) +
                   eps p * Cx(&p) pow (k - 1) *
                   (if p divides n then qcoefficient (&1) g (n DIV p)
                    else Cx(&0)) =
                   qcoefficient (&1) g p * qcoefficient (&1) g n) /\
        R subring_of complex_ring /\
        (!p. prime p /\ ~(p divides N) ==> qcoefficient (&1) g p IN R) /\
        (!n. eps n IN R)
        ==> ?g1. dirichlet_character (N * N EXP 2) eps /\
                 gamma1_has_nebentypus (N * N EXP 2) k eps g1 /\
                 (!n. qcoefficient (&1) g1 n =
                      if coprime(n,N) then qcoefficient (&1) g n else Cx(&0))
                          /\
                 (!n. qcoefficient (&1) g1 n IN R) /\
                 (!p n. prime p /\ ~(p divides N)
                        ==> qcoefficient (&1) g1 (p * n) +
                            eps p * Cx(&p) pow (k - 1) *
                            (if p divides n then qcoefficient (&1) g1 (n DIV p)
                             else Cx(&0)) =
                            qcoefficient (&1) g p * qcoefficient (&1) g1 n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "H")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "P")
          ASSUME_TAC)))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_SUBRING_CLAUSES) THEN
  SUBGOAL_THEN `cusp_form k (congruence_subgroup_1 N) (g:complex->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `gamma1_has_nebentypus N k eps (g:complex->complex)` THEN
    SIMP_TAC[gamma1_has_nebentypus];
    ALL_TAC] THEN
  SUBGOAL_THEN `dirichlet_character (N * N EXP 2) eps` ASSUME_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_SAME_PRIMES THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [CONV_TAC NUMBER_RULE; MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a. if coprime(a,N * N EXP 2) then (eps:num->complex) a else Cx(&0)) =
    eps`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:num` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`N * N EXP 2`; `eps:num->complex`; `a:num`]
      DIRICHLET_CHARACTER_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `N:num`; `k:num`; `eps:num->complex`;
                 `g:complex->complex`] GAMMA1_NEBENTYPUS_DEPLETION) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g1:complex->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "C")) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(n:num) = 0` THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `qcoefficient (&1) (g:complex->complex) 0 = Cx(&0)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC CUSP_FORM_GAMMA1_QCOEFF_0 THEN
        MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`N:num`; `k:num`; `eps:num->complex`;
        `qcoefficient (&1) (g:complex->complex)`;
        `qcoefficient (&1) (g:complex->complex)`; `R:complex->bool`]
       HECKE_RELATION_QCOEFF_IN_SUBRING) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `n:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(p:num,N)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_REWRITE_TAC[MATCH_MP PRIME_COPRIME_EQ th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COPRIME_LMUL] THEN
  ASM_CASES_TAC `coprime(n:num,N)` THEN ASM_REWRITE_TAC[] THENL
   [REMOVE_THEN "H" (MP_TAC o SPECL [`p:num`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(n DIV p,N)` (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    UNDISCH_TAC `coprime(p * d:num,N)` THEN
    ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ; COPRIME_LMUL];
    SUBGOAL_THEN
     `(if p divides n
       then (if coprime(n DIV p,N)
             then qcoefficient (&1) (g:complex->complex) (n DIV p) else Cx(&0))
       else Cx(&0)) = Cx(&0)`
    SUBST1_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `~coprime(n:num,N)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [divides]) THEN
      UNDISCH_TAC `coprime((p * d) DIV p,N)` THEN
      ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ; COPRIME_LMUL];
      CONV_TAC COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* For a finite field kf of characteristic p and a homomorphism ph to kf     *)
(* from a subring R of the complex numbers that contains a root of unity z   *)
(* of order p - 1, there is a Dirichlet character chi modulo p with values   *)
(* in R such that ph(chi a) * a = 1 in kf for a prime to p (the inverse of   *)
(* the Teichmueller character of kf, written with z).                        *)
(* ------------------------------------------------------------------------- *)

let DS_CHARACTER_CONGRUENT_INVERSE = prove
 (`!(R:complex->bool) (kf:K ring) (ph:complex->K) z.
        R subring_of complex_ring /\ field kf /\ FINITE(ring_carrier kf) /\
        ring_homomorphism(subring_generated complex_ring R,kf) ph /\
        z IN R /\ ring_order complex_ring z = ring_char kf - 1
        ==> ?chi. dirichlet_character (ring_char kf) chi /\
                  (!a. chi a IN R) /\
                  (!a. coprime(a,ring_char kf)
                       ==> ring_mul kf (ph(chi a)) (ring_of_num kf a) =
                           ring_1 kf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = ring_char(kf:K ring)` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:num) = 0) /\ ~(p - 1 = 0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (kf:K ring) p = ring_0 kf` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:complex->bool`; `kf:K ring`; `ph:complex->K`]
    COMPLEX_SUBRING_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `u = (ph:complex->K) z` THEN
  SUBGOAL_THEN `(u:K) IN ring_carrier kf` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_order kf (u:K) = p - 1` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated complex_ring R`; `kf:K ring`; `ph:complex->K`;
      `z:complex`] RING_ORDER_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED;
                 INTEGRAL_DOMAIN_COMPLEX_RING;
                 CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_ORDER_SUBRING_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `z pow (p - 1) = Cx(&1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `z:complex`] RING_POW_RING_ORDER) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `Cx(&0) pow (p - 1) = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. ring_pow kf (u:K) i = ring_pow kf u j
          ==> (z:complex) pow i = z pow j`
  (LABEL_TAC "B2") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`kf:K ring`; `u:K`; `i:num`; `j:num`]
      RING_POW_EQ_GEN) THEN
    MP_TAC(ISPECL [`complex_ring`; `z:complex`; `i:num`; `j:num`]
      RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:K. x IN ring_carrier kf /\ ring_pow kf x (p - 1) = ring_1 kf
          ==> ?j. ring_pow kf u j = x`
  (LABEL_TAC "B3") THENL
   [MP_TAC(ISPECL [`kf:K ring`; `u:K`; `(p:num) - 1`]
      ROOTS_OF_UNITY_RING_ORDER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. coprime(a,p)
        ==> ring_pow kf (ring_of_num (kf:K ring) a) (p - 1) = ring_1 kf`
  (LABEL_TAC "FE") THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EXP] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_OF_NUM_1] THEN
    REWRITE_TAC[RING_OF_NUM_EQ] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FERMAT_LITTLE_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. coprime(a,p) ==> ~(ring_of_num (kf:K ring) a = ring_0 kf)`
  (LABEL_TAC "NZ") THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP PRIME_COPRIME_EQ th)]) THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. !a. coprime(a,p)
            ==> ring_pow kf (u:K) (e a) = ring_inv kf (ring_of_num kf a)`
  (X_CHOOSE_THEN `e:num->num` (LABEL_TAC "E")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    USE_THEN "B3" MATCH_MP_TAC THEN
    SIMP_TAC[RING_INV; RING_OF_NUM; GSYM RING_INV_POW] THEN
    ASM_SIMP_TAC[RING_INV_1];
    ALL_TAC] THEN
  EXISTS_TAC
   `\a:num. if coprime(a,p) then (z:complex) pow ((e:num->num) a)
            else Cx(&0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[dirichlet_character] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `a:num` THEN
      REWRITE_TAC[NUMBER_RULE `coprime(a + p:num,p) <=> coprime(a,p)`] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "B2" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[NUMBER_RULE `coprime(a + p:num,p) <=> coprime(a,p)`;
                   RING_OF_NUM_ADD; RING_ADD_RZERO; RING_OF_NUM];
      X_GEN_TAC `a:num` THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_POW_EQ_0];
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
      REWRITE_TAC[COPRIME_LMUL] THEN
      ASM_CASES_TAC `coprime(a:num,p)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      ASM_CASES_TAC `coprime(b:num,p)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN
      USE_THEN "B2" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_POW_ADD; COPRIME_LMUL; RING_OF_NUM_MUL;
                   RING_INV_MUL; RING_OF_NUM]];
    X_GEN_TAC `a:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_SIMP_TAC[RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* Such a character is odd when the characteristic is not 2.                 *)
(* ------------------------------------------------------------------------- *)

let DS_CHARACTER_CONGRUENT_INVERSE_ODD =
  let lemma = prove
   (`!p:num. (p - 1 == 1) (mod p) /\ 2 <= p ==> p = 2`,
    GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `r:num` SUBST1_TAC)) THEN
    REWRITE_TAC[ARITH_RULE `(2 + r) - 1 = r + 1`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
     `((r:num) + 1 == 1) (mod n) ==> n divides r`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ARITH_TAC) in
  prove
 (`!(R:complex->bool) (kf:K ring) (ph:complex->K) (chi:num->complex).
        R subring_of complex_ring /\ field kf /\ FINITE(ring_carrier kf) /\
        ring_homomorphism(subring_generated complex_ring R,kf) ph /\
        ~(ring_char kf = 2) /\
        dirichlet_character (ring_char kf) chi /\
        (!a. coprime(a,ring_char kf)
             ==> ring_mul kf (ph(chi a)) (ring_of_num kf a) = ring_1 kf)
        ==> chi(ring_char kf - 1) = --Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = ring_char(kf:K ring)` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:complex->bool`; `kf:K ring`; `ph:complex->K`]
    COMPLEX_SUBRING_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime((p:num) - 1,p)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `chi:num->complex`] CHARACTER_NEG1_SQUARE) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_RING
   `c * c = Cx(&1) ==> c = Cx(&1) \/ c = --Cx(&1)`)) THEN
  MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(p:num) - 1` o check (fun th ->
    is_forall(concl th) && free_in `chi:num->complex` (concl th))) THEN
  ASM_REWRITE_TAC[GSYM RING_OF_NUM_MUL; RING_OF_NUM_EQ; MULT_CLAUSES] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM RING_OF_NUM_1] THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ] THEN DISCH_TAC THEN
  MP_TAC(SPEC `p:num` lemma) THEN ASM_SIMP_TAC[PRIME_GE_2]);;

(* ------------------------------------------------------------------------- *)
(* The sum of a * chi(a) over a < p maps to p - 1 in kf.                     *)
(* ------------------------------------------------------------------------- *)

let DS_CHARACTER_CONGRUENT_INVERSE_VSUM = prove
 (`!(R:complex->bool) (kf:K ring) (ph:complex->K) (chi:num->complex).
        R subring_of complex_ring /\ field kf /\ FINITE(ring_carrier kf) /\
        ring_homomorphism(subring_generated complex_ring R,kf) ph /\
        (!a. chi a IN R) /\
        (!a. coprime(a,ring_char kf)
             ==> ring_mul kf (ph(chi a)) (ring_of_num kf a) = ring_1 kf)
        ==> vsum {a | a < ring_char kf} (\a. Cx(&a) * chi a) IN R /\
            ph(vsum {a | a < ring_char kf} (\a. Cx(&a) * chi a)) =
            ring_of_num kf (ring_char kf - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = ring_char(kf:K ring)` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:complex->bool`; `kf:K ring`; `ph:complex->K`]
    COMPLEX_SUBRING_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. m < p
        ==> vsum {a | a < SUC m} (\a. Cx(&a) * (chi:num->complex) a) IN R /\
            (ph:complex->K)
              (vsum {a | a < SUC m} (\a. Cx(&a) * chi a)) =
            ring_of_num kf m`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN
      REWRITE_TAC[NUMSEG_CLAUSES_LT; VSUM_SING; COMPLEX_MUL_LZERO] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `(m:num) < p` ASSUME_TAC THENL
       [UNDISCH_TAC `SUC m < p` THEN ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `coprime(SUC m,p)` ASSUME_TAC THENL
       [MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[LT_0];
        ALL_TAC] THEN
      ONCE_REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
      SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
      SUBGOAL_THEN
       `Cx(&(SUC m)) * (chi:num->complex)(SUC m) =
        chi(SUC m) * Cx(&(SUC m))`
      SUBST1_TAC THENL [MATCH_ACCEPT_TAC COMPLEX_MUL_SYM; ALL_TAC] THEN
      SUBGOAL_THEN `(chi:num->complex)(SUC m) * Cx(&(SUC m)) IN R`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_ADD] THEN
      AP_TERM_TAC THEN ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `(p:num) - 1`) THEN
    SUBGOAL_THEN `SUC((p:num) - 1) = p` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A multiple c * E of the weight one Eisenstein series of a character chi   *)
(* with values in R, where ph c = 0 and ph(c * a_0(E)) is not 0, has all its *)
(* coefficients in R, its constant term is not 0 under ph and the other      *)
(* coefficients are.                                                         *)
(* ------------------------------------------------------------------------- *)

let DS_EISENSTEIN_MULTIPLE_CONGRUENT = prove
 (`!q (chi:num->complex) (E:complex->complex) c (R:complex->bool)
    (kf:K ring) (ph:complex->K).
        ~(q = 0) /\ dirichlet_character q chi /\
        modular_form_char 1 q chi E /\
        (!n. 1 <= n ==> qcoefficient (&1) E n = vsum {d | d divides n} chi) /\
        R subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring R,kf) ph /\
        (!a. chi a IN R) /\ c IN R /\ ph c = ring_0 kf /\
        c * qcoefficient (&1) E 0 IN R /\
        ~(ph(c * qcoefficient (&1) E 0) = ring_0 kf)
        ==> modular_form_char 1 q chi (\z. c * E z) /\
            (!n. qcoefficient (&1) (\z. c * E z) n IN R) /\
            ~(ph(qcoefficient (&1) (\z. c * E z) 0) = ring_0 kf) /\
            (!n. ~(n = 0)
             ==> ph(qcoefficient (&1) (\z. c * E z) n) = ring_0 kf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:complex->bool`; `kf:K ring`; `ph:complex->K`]
    COMPLEX_SUBRING_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. c * (E:complex->complex) z) =
    (\n. c * qcoefficient (&1) E n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_CMUL_QEXP1 THEN MATCH_MP_TAC QEXP1_CHAR THEN
    MAP_EVERY EXISTS_TAC [`1`; `q:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0) ==> vsum {d | d divides n} (chi:num->complex) IN R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `R:complex->bool`; `chi:num->complex`;
                   `{d:num | d divides n}`] IN_SUBRING_SUM) THEN
    ASM_SIMP_TAC[COMPLEX_RING_SUM; FINITE_DIVISORS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_CHAR_MULT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_CMUL THEN
    ASM_REWRITE_TAC[GSYM MODULAR_FORM_CHAR_MULT];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `n:num` THENL
   [ASM_CASES_TAC `(n:num) = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LE_1];
    DISCH_TAC THEN
    SUBGOAL_THEN `vsum {d | d divides n} (chi:num->complex) IN R`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LE_1; RING_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* For a homomorphism ph from a subring R of the complex numbers to a finite *)
(* field kf there are a modulus q whose prime divisors are the primes that   *)
(* are 0 in kf, a character chi modulo q, a form gm of weight one with       *)
(* character chi, and an extension ph1 of ph to a subring R1 such that       *)
(* ph1(chi a) * a = 1 for a prime to q, the coefficients of gm are in R1,    *)
(* and under ph1 the constant term of gm is not 0 and the others are. Odd    *)
(* characteristic p: q = p, chi of the previous theorems on R with a root of *)
(* unity of order p - 1 adjoined (the extension of ph is                     *)
(* RING_HOMOMORPHISM_EXTEND_ROOT_OF_UNITY), and gm = -2 p E_1(chi).          *)
(* Characteristic 2: q = 4, chi4, R1 = R, gm = 4 E_1(chi4).                  *)
(* ------------------------------------------------------------------------- *)

let DS_WEIGHT_ONE_FORM_CONGRUENT_CONSTANT = prove
 (`!(R:complex->bool) (kf:K ring) (ph:complex->K).
        R subring_of complex_ring /\ field kf /\ FINITE(ring_carrier kf) /\
        ring_homomorphism(subring_generated complex_ring R,kf) ph
        ==> ?q (chi:num->complex) (gm:complex->complex) (R1:complex->bool)
             (ph1:complex->K).
              ~(q = 0) /\
              (!l. prime l
                   ==> (l divides q <=> ring_of_num kf l = ring_0 kf)) /\
              dirichlet_character q chi /\ modular_form_char 1 q chi gm /\
              R1 subring_of complex_ring /\ R SUBSET R1 /\
              ring_homomorphism(subring_generated complex_ring R1,kf) ph1 /\
              (!x. x IN R ==> ph1 x = ph x) /\
              (!a. chi a IN R1) /\
              (!a. coprime(a,q)
                   ==> ring_mul kf (ph1(chi a)) (ring_of_num kf a) =
                       ring_1 kf) /\
              (!n. qcoefficient (&1) gm n IN R1) /\
              ~(ph1(qcoefficient (&1) gm 0) = ring_0 kf) /\
              (!n. ~(n = 0) ==> ph1(qcoefficient (&1) gm n) = ring_0 kf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = ring_char(kf:K ring)` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:num) = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`R:complex->bool`; `kf:K ring`; `ph:complex->K`]
      COMPLEX_SUBRING_HOMOMORPHISM_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`4`; `chi4`] WEIGHT_ONE_EISENSTEIN_PRIMITIVE_ODD_FULL) THEN
    REWRITE_TAC[CHI4_PRIMCHAR; ARITH_RULE `4 - 1 = 3`; CHI4_VALUES] THEN
    DISCH_THEN(X_CHOOSE_THEN `E:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "E0") ASSUME_TAC))) THEN
    REMOVE_THEN "E0" (fun th ->
      SUBGOAL_THEN `Cx(&4) * qcoefficient (&1) (E:complex->complex) 0 = Cx(&1)`
      ASSUME_TAC THENL
       [SUBST1_TAC th THEN
        SUBGOAL_THEN `{a:num | a < 4} = {0,1,2,3}` SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
          ARITH_TAC;
          ALL_TAC] THEN
        SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
        REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
        REWRITE_TAC[CHI4_VALUES; COMPLEX_VEC_0] THEN
        CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_FIELD;
        ALL_TAC]) THEN
    SUBGOAL_THEN `ring_neg kf (ring_1 kf) = ring_1 (kf:K ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`kf:K ring`; `ring_1 kf:K`; `ring_1 kf:K`]
        RING_ADD_EQ_0) THEN
      REWRITE_TAC[RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_ADD] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num (kf:K ring) 4 = ring_0 kf` ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[divides] THEN EXISTS_TAC `2` THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!l. prime l
          ==> (l divides 4 <=> ring_of_num (kf:K ring) l = ring_0 kf)`
    ASSUME_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      SUBST1_TAC(ARITH_RULE `4 = 2 EXP 2`) THEN
      ASM_SIMP_TAC[PRIME_DIVEXP_EQ; ARITH_EQ; DIVIDES_PRIME_PRIME;
                   PRIME_2] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a. chi4 a IN R` ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[chi4] THEN
      REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. coprime(a,4)
          ==> ring_mul kf ((ph:complex->K)(chi4 a)) (ring_of_num kf a) =
              ring_1 kf`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:num` THEN REWRITE_TAC[COPRIME_4] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_of_num (kf:K ring) a = ring_1 kf` SUBST1_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM RING_OF_NUM_1] THEN
        REWRITE_TAC[RING_OF_NUM_EQ] THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
          GEN_REWRITE_RULE I [ODD_EXISTS]) THEN
        REWRITE_TAC[ADD1] THEN CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN `(ph:complex->K)(chi4 a) = ring_1 kf` SUBST1_TAC THENL
       [FIRST_X_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I [ODD_MOD_4]) THEN
        ASM_SIMP_TAC[chi4; ARITH_EQ; RING_OF_NUM_1];
        SIMP_TAC[RING_MUL_LID; RING_1]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`4`; `chi4`; `E:complex->complex`; `Cx(&4)`; `R:complex->bool`;
      `kf:K ring`; `ph:complex->K`] DS_EISENSTEIN_MULTIPLE_CONGRUENT) THEN
    ASM_REWRITE_TAC[CHI4_DIRICHLET; ARITH_EQ; RING_OF_NUM_1] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`4`; `chi4`; `\z. Cx(&4) * (E:complex->complex) z`;
      `R:complex->bool`; `ph:complex->K`] THEN
    ASM_REWRITE_TAC[CHI4_DIRICHLET; SUBSET_REFL; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:num) = 0) /\ ~(p - 1 = 0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `z = cexp(Cx(&2 * pi) * ii / Cx(&(p - 1)))` THEN
  SUBGOAL_THEN `ring_order complex_ring z = p - 1` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC RING_ORDER_COMPLEX_ROOT_OF_UNITY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `z pow (p - 1) = Cx(&1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `z:complex`] RING_POW_RING_ORDER) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:complex->bool`; `kf:K ring`; `ph:complex->K`; `z:complex`;
    `(p:num) - 1`]
   RING_HOMOMORPHISM_EXTEND_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph1:complex->K` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `R1 = ring_carrier(subring_generated complex_ring (z INSERT R))` THEN
  SUBGOAL_THEN `R1 subring_of complex_ring` ASSUME_TAC THENL
   [EXPAND_TAC "R1" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated complex_ring R1,kf)
      (ph1:complex->K)`
  ASSUME_TAC THENL
   [EXPAND_TAC "R1" THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:complex) IN R1 /\ R SUBSET R1` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `(z:complex) INSERT R`]
      SUBRING_GENERATED_SUBSET_CARRIER_SUBSET) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; INSERT_SUBSET;
                    IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R1:complex->bool`; `kf:K ring`; `ph1:complex->K`]
    COMPLEX_SUBRING_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R1:complex->bool`; `kf:K ring`; `ph1:complex->K`; `z:complex`]
   DS_CHARACTER_CONGRUENT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(chi:num->complex)(p - 1) = --Cx(&1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`R1:complex->bool`; `kf:K ring`; `ph1:complex->K`;
      `chi:num->complex`] DS_CHARACTER_CONGRUENT_INVERSE_ODD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `primchar p chi` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIMCHAR_PRIME THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `(p:num) - 1`) THEN
    ASM_REWRITE_TAC[chi_0] THEN
    COND_CASES_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `chi:num->complex`]
    WEIGHT_ONE_EISENSTEIN_PRIMITIVE_ODD_FULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "E0") ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`R1:complex->bool`; `kf:K ring`; `ph1:complex->K`; `chi:num->complex`]
   DS_CHARACTER_CONGRUENT_INVERSE_VSUM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `sm = vsum {a | a < p} (\a. Cx(&a) * (chi:num->complex) a)` THEN
  STRIP_TAC THEN
  REMOVE_THEN "E0" (fun th ->
    SUBGOAL_THEN
     `--Cx(&(2 * p)) * qcoefficient (&1) (E:complex->complex) 0 = sm`
    ASSUME_TAC THENL
     [SUBST1_TAC th THEN
      SUBGOAL_THEN `~(Cx(&(2 * p)) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; MULT_EQ_0; ARITH_EQ];
        CONV_TAC COMPLEX_FIELD];
      ALL_TAC]) THEN
  SUBGOAL_THEN `ring_of_num (kf:K ring) (2 * p) = ring_0 kf` ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (kf:K ring) (p - 1) = ring_0 kf)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `~((p:num) - 1 = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l
        ==> (l divides p <=> ring_of_num (kf:K ring) l = ring_0 kf)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `chi:num->complex`; `E:complex->complex`; `--Cx(&(2 * p))`;
    `R1:complex->bool`; `kf:K ring`; `ph1:complex->K`]
   DS_EISENSTEIN_MULTIPLE_CONGRUENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_0]; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `chi:num->complex`;
    `\z. --Cx(&(2 * p)) * (E:complex->complex) z`;
    `R1:complex->bool`; `ph1:complex->K`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product of a modular form with character chi modulo q and a cusp      *)
(* form on Gamma_1(N) with nebentypus eps is a cusp form on Gamma_1(N * q)   *)
(* with nebentypus chi * eps, and its q-expansion is the Cauchy product.     *)
(* (The product of the characters is DIRICHLET_CHARACTER_MUL_MOD of          *)
(* Sieve/lfun.ml, which is not in the closure of this file.)                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_CHAR_MUL_GAMMA1_NEBENTYPUS = prove
 (`!k l N q (chi:num->complex) (eps:num->complex) (f:complex->complex)
    (g:complex->complex).
        ~(N = 0) /\ ~(q = 0) /\
        dirichlet_character q chi /\ dirichlet_character N eps /\
        modular_form_char k q chi f /\ gamma1_has_nebentypus N l eps g
        ==> dirichlet_character (N * q) (\m. chi m * eps m) /\
            gamma1_has_nebentypus (N * q) (k + l) (\m. chi m * eps m)
              (\z. f z * g z) /\
            qcoefficient (&1) (\z. f z * g z) =
            (\n. vsum (0..n)
             (\i. qcoefficient (&1) f i * qcoefficient (&1) g (n - i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dirichlet_character (N * q) (\m. (chi:num->complex) m * eps m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[dirichlet_character] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN BINOP_TAC THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THENL
       [EXISTS_TAC `q:num`; EXISTS_TAC `N:num`] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      X_GEN_TAC `j:num` THEN REWRITE_TAC[COMPLEX_ENTIRE; COPRIME_RMUL] THEN
      MP_TAC(ISPECL [`q:num`; `chi:num->complex`; `j:num`]
        DIRICHLET_CHARACTER_EQ_0) THEN
      MP_TAC(ISPECL [`N:num`; `eps:num->complex`; `j:num`]
        DIRICHLET_CHARACTER_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      CONV_TAC TAUT;
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
      MP_TAC(ISPECL [`q:num`; `chi:num->complex`; `i:num`; `j:num`]
        DIRICHLET_CHARACTER_MUL) THEN
      MP_TAC(ISPECL [`N:num`; `eps:num->complex`; `i:num`; `j:num`]
        DIRICHLET_CHARACTER_MUL) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:num) divides N * q /\ q divides N * q`
  STRIP_ASSUME_TAC THENL
   [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form_char l N eps (g:complex->complex)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `l:num`; `eps:num->complex`;
                   `g:complex->complex`] GAMMA1_HAS_NEBENTYPUS_IFF_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form_char k (N * q)
      (\a. if coprime(a,N * q) then (chi:num->complex) a else Cx(&0)) f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:num`; `q:num`; `(N:num) * q`; `1`; `chi:num->complex`;
      `\a. if coprime(a,N * q) then (chi:num->complex) a else Cx(&0)`;
      `f:complex->complex`] MODULAR_FORM_CHAR_DILATE_LIFT) THEN
    ASM_SIMP_TAC[MULT_EQ_0; MULT_CLAUSES; ARITH_EQ; COMPLEX_MUL_LID;
                 ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cusp_form_char l (N * q)
      (\a. if coprime(a,N * q) then (eps:num->complex) a else Cx(&0)) g`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_CHAR_EXTEND THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. (if coprime(r,N * q) then (chi:num->complex) r else Cx(&0)) *
        (if coprime(r,N * q) then (eps:num->complex) r else Cx(&0)) =
        chi r * eps r`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:num` THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`(N:num) * q`; `\m. (chi:num->complex) m * eps m`; `r:num`]
      DIRICHLET_CHARACTER_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR; MULT_EQ_0] THEN
    MP_TAC(ISPECL
     [`k:num`; `l:num`; `congruence_subgroup_0 (N * q)`;
      `\(A:int^2^2). if coprime((num_of_int ((A$2$2) rem &(N * q))),N * q) then
          (chi:num->complex) (num_of_int ((A$2$2) rem &(N * q)))
                  else Cx(&0)`;
      `\(A:int^2^2). if coprime((num_of_int ((A$2$2) rem &(N * q))),N * q) then
          (eps:num->complex) (num_of_int ((A$2$2) rem &(N * q)))
                  else Cx(&0)`;
      `f:complex->complex`; `g:complex->complex`]
     CUSP_MODULAR_FORM_MULT_PRODUCT) THEN
    ASM_REWRITE_TAC[GSYM MODULAR_FORM_CHAR_MULT; GSYM CUSP_FORM_CHAR_MULT] THEN
    REWRITE_TAC[CUSP_FORM_CHAR_MULT] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`]
      QEXP1_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC QEXP1_CHAR THEN
        MAP_EVERY EXISTS_TAC [`k:num`; `q:num`; `chi:num->complex`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC QEXP1_CUSP_CHAR THEN
        MAP_EVERY EXISTS_TAC [`l:num`; `N:num`; `eps:num->complex`] THEN
        ASM_REWRITE_TAC[]];
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* If ph(a n) = 0 for n > 0 then the Cauchy product of a and b is            *)
(* congruent to a(0) * b.                                                    *)
(* ------------------------------------------------------------------------- *)

let DS_CAUCHY_PRODUCT_CONGRUENT = prove
 (`!(R:complex->bool) (kf:K ring) (ph:complex->K) (a:num->complex)
    (b:num->complex).
        R subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring R,kf) ph /\
        (!n. a n IN R) /\ (!n. b n IN R) /\
        (!n. ~(n = 0) ==> ph(a n) = ring_0 kf)
        ==> !n. vsum (0..n) (\i. a i * b(n - i)) IN R /\
                ph(vsum (0..n) (\i. a i * b(n - i))) =
                ring_mul kf (ph(a 0)) (ph(b n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`R:complex->bool`; `kf:K ring`; `ph:complex->K`]
    COMPLEX_SUBRING_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `vsum (0..n) (\i. (a:num->complex) i * b(n - i)) =
    a 0 * b n + vsum (0 + 1..n) (\i. a i * b(n - i))`
  SUBST1_TAC THENL
   [SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; SUB_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:complex->bool`; `kf:K ring`; `ph:complex->K`;
    `\i. (a:num->complex) i * b(n - i)`; `0 + 1..n`]
   COMPLEX_SUBRING_HOMOMORPHISM_VSUM_ZERO) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((i:num) = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `0 + 1 <= (i:num)` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(ph:complex->K)((b:num->complex)(n - i)) IN ring_carrier kf`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(ph:complex->K)((a:num->complex) 0) IN ring_carrier kf /\
      ph((b:num->complex) n) IN ring_carrier kf`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator of weight two with character chi * eps at p, applied   *)
(* to a sequence h that is congruent to c0 * b, is congruent to lam times h  *)
(* when ph(chi p) * p = 1 and b satisfies the relation of weight one with    *)
(* character eps and eigenvalue lam at p.                                    *)
(* ------------------------------------------------------------------------- *)

let DS_HECKE_CONGRUENT_OF_PRODUCT = prove
 (`!(R:complex->bool) (kf:K ring) (ph:complex->K) (h:num->complex)
    (b:num->complex) c0 (eps:num->complex) (chi:num->complex) lam p.
        R subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring R,kf) ph /\
        (!n. h n IN R) /\ (!n. b n IN R) /\ c0 IN R /\
        eps p IN R /\ chi p IN R /\ lam IN R /\
        (!n. ph(h n) = ring_mul kf (ph c0) (ph(b n))) /\
        ring_mul kf (ph(chi p)) (ring_of_num kf p) = ring_1 kf /\
        (!n. b(p * n) +
             eps p * (if p divides n then b(n DIV p) else Cx(&0)) =
             lam * b n)
        ==> !n. h(p * n) +
                (chi p * eps p) * Cx(&p) *
                (if p divides n then h(n DIV p) else Cx(&0)) IN R /\
                ph(h(p * n) +
                   (chi p * eps p) * Cx(&p) *
                   (if p divides n then h(n DIV p) else Cx(&0))) =
                ring_mul kf (ph lam) (ph(h n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`R:complex->bool`; `kf:K ring`; `ph:complex->K`]
    COMPLEX_SUBRING_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `wh = if p divides n then (h:num->complex)(n DIV p) else Cx(&0)` THEN
  ABBREV_TAC
   `w = if p divides n then (b:num->complex)(n DIV p) else Cx(&0)` THEN
  SUBGOAL_THEN
   `wh IN R /\ w IN R /\
    (ph:complex->K) wh = ring_mul kf (ph c0) (ph w)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["wh"; "w"] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_OF_NUM_0; RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(chi:num->complex) p * Cx(&p) IN R /\
    (eps:num->complex) p * wh IN R /\ c0 * w IN R /\
    c0 * (b:num->complex)(p * n) IN R /\ c0 * b n IN R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:complex->K)((eps:num->complex) p) IN ring_carrier kf /\
    ph c0 IN ring_carrier kf /\ ph w IN ring_carrier kf`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:num->complex)(p * n) + (chi p * eps p) * Cx(&p) * wh =
    h(p * n) + ((chi:num->complex) p * Cx(&p)) * ((eps:num->complex) p * wh)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(ph:complex->K)
      (c0 * (b:num->complex)(p * n) + (eps:num->complex) p * (c0 * w))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_LID; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `c0 * (b:num->complex)(p * n) + (eps:num->complex) p * (c0 * w) =
    lam * (c0 * b n)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      is_forall(concl th) && free_in `lam:complex` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lifting theorem of Deligne and Serre for forms with character, with   *)
(* the operators at ALL primes: the statement and the proof are those of     *)
(* EXISTS_HECKE_EIGEN_REDUCTION_EQ_OF_QCOEFF_HECKE_CONGR                     *)
(* (FLT/dsreseigen.ml), with the family of all primes in                     *)
(* SEQUENCE_SUBMODULE_RESIDUAL_EIGEN_LIFT; at a prime p dividing the level   *)
(* the operator heckewcoeff eps p w is c |-> (n |-> c(p * n)), the           *)
(* coefficients of uop p w. The new form is an eigenvector of the operators  *)
(* at the primes dividing N too, and ph' extends ph.                         *)
(* ------------------------------------------------------------------------- *)

let EXISTS_HECKE_UOP_EIGEN_REDUCTION_EQ_OF_QCOEFF_HECKE_CONGR = prove
 (`!N w (eps:num->complex) (h:complex->complex) (R:complex->bool)
    (kf:K ring) (ph:complex->K) (alpha:num->complex).
     ~(N = 0) /\ dirichlet_character N eps /\
     gamma1_has_nebentypus N w eps h /\
     R subring_of complex_ring /\ (!n. qcoefficient (&1) h n IN R) /\
     (!x. eps x IN R) /\ field kf /\
     ring_homomorphism(subring_generated complex_ring R,kf) ph /\
     (?n. ~(ph(qcoefficient (&1) h n) = ring_0 kf)) /\
     (!p. alpha p IN R) /\
     (!p. prime p /\ ~(p divides N) /\ ~(ring_of_num kf p = ring_0 kf)
          ==> !n. qcoefficient (&1) h (p * n) + eps p * Cx(&p) pow (w - 1) *
                  (if p divides
                   n then qcoefficient (&1) h (n DIV p) else Cx(&0))
                  IN R /\
                  ph(qcoefficient (&1) h (p * n) + eps p * Cx(&p) pow (w - 1) *
                      (if p divides n then qcoefficient (&1) h (n DIV p)
                       else Cx(&0))) =
                  ring_mul kf (ph(alpha p)) (ph(qcoefficient (&1) h n)))
     ==> ?g b. (?n. ~(qcoefficient (&1) g n = Cx(&0))) /\
               gamma1_has_nebentypus N w eps g /\
               (!p n. prime p /\ ~(p divides N)
                      ==> qcoefficient (&1) g (p * n) +
                          eps p * Cx(&p) pow (w - 1) *
                          (if p divides n then qcoefficient (&1) g (n DIV p)
                           else Cx(&0)) =
                          b p * qcoefficient (&1) g n) /\
               (!p n. prime p /\ p divides N
                      ==> qcoefficient (&1) g (p * n) =
                          b p * qcoefficient (&1) g n) /\
               ?R' ph'. R' subring_of complex_ring /\
                         ring_homomorphism
                          (subring_generated complex_ring R',kf) ph' /\
                         (!z. z IN R ==> z IN R' /\ ph' z = ph z) /\
                         !p. prime p /\ ~(p divides N) /\
                             ~(ring_of_num kf p = ring_0 kf)
                             ==> b p IN R' /\ ph'(b p) = ph(alpha p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ph:complex->K)(Cx(&0)) = ring_0 kf` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated complex_ring R`; `kf:K ring`;
                   `ph:complex->K`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_CASES_TAC `w = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`N:num`; `eps:num->complex`; `h:complex->complex`]
      GAMMA1_NEBENTYPUS_WEIGHT_ZERO_QCOEFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      free_in `ph:complex->K` (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= w` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!a b. (eps:num->complex)(a * b) = eps a * eps b`
  ASSUME_TAC THENL [ASM_SMT_TAC[dirichlet_character]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN R /\ y IN R ==> x + y IN R) /\
    (!x y. x IN R /\ y IN R ==> x * y IN R) /\
    (!m. Cx(&m) IN R)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `R:complex->bool`; `x:complex`;
                     `y:complex`] IN_SUBRING_ADD);
      MP_TAC(ISPECL [`complex_ring`; `R:complex->bool`; `x:complex`;
                     `y:complex`] IN_SUBRING_MUL);
      MP_TAC(ISPECL [`complex_ring`; `R:complex->bool`; `m:num`]
        IN_SUBRING_NUM)] THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN R ==> (ph:complex->K) a IN ring_carrier kf`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> free_in `ph:complex->K` (concl th) &&
                       is_comb (concl th))) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a b. a IN R /\ b IN R /\ (ph:complex->K) b = ring_0 kf
           ==> ph(a * b) = ring_0 kf) /\
    (!a b. a IN R /\ b IN R /\ ph a = ring_0 kf /\ ph b = ring_0 kf
           ==> ph(a + b) = ring_0 kf)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated complex_ring R`; `kf:K ring`;
                   `ph:complex->K`] RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`subring_generated complex_ring R`; `kf:K ring`;
                   `ph:complex->K`] RING_HOMOMORPHISM_ADD) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p (f:complex->complex). prime p /\
       gamma1_has_nebentypus N w (eps:num->complex) f
       ==> ?f'. gamma1_has_nebentypus N w eps f' /\
                heckewcoeff eps p w (qcoefficient (&1) f) =
                    qcoefficient (&1) f'`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((p:num) = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
    ASM_CASES_TAC `(p:num) divides N` THENL
     [EXISTS_TAC `uop p w (f:complex->complex)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GAMMA1_NEBENTYPUS_UOP THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`N:num`; `p:num`; `w:num`; `f:complex->complex`]
        GAMMA1_UOP_QCOEFF) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN
        UNDISCH_TAC
         `gamma1_has_nebentypus N w eps (f:complex->complex)` THEN
        SIMP_TAC[gamma1_has_nebentypus];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
      MP_TAC(ISPECL [`N:num`; `eps:num->complex`; `p:num`; `w:num`;
                     `qcoefficient (&1) (f:complex->complex)`; `m:num`]
        HECKEWCOEFF_PRIME_FORMULA) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `(eps:num->complex) p = Cx(&0)` SUBST1_TAC THENL
       [MP_TAC(ISPECL [`N:num`; `eps:num->complex`; `p:num`]
          DIRICHLET_CHARACTER_EQ_0) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        FIRST_ASSUM(fun th ->
          ASM_REWRITE_TAC[MATCH_MP PRIME_COPRIME_EQ th]);
        REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]];
      EXISTS_TAC `heckeg1 N p w (f:complex->complex)` THEN
      SUBGOAL_THEN `coprime(p:num,N)` ASSUME_TAC THENL
       [FIRST_ASSUM(fun th ->
          ASM_REWRITE_TAC[MATCH_MP PRIME_COPRIME_EQ th]);
        ALL_TAC] THEN
      ASM_SIMP_TAC[GAMMA1_NEBENTYPUS_HECKE] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GAMMA1_NEBENTYPUS_QCOEFF_HECKE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p (x:num->complex) y. prime p
      ==> heckewcoeff (eps:num->complex) p w (\n. x n + y n) =
          (\n. heckewcoeff eps p w x n + heckewcoeff eps p w y n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`eps:num->complex`; `p:num`; `w:num`; `Cx(&1)`;
                   `Cx(&1)`; `x:num->complex`; `y:num->complex`; `m:num`]
      HECKEWCOEFF_LINEAR) THEN
    SIMP_TAC[PRIME_IMP_NZ; COMPLEX_MUL_LID; ASSUME `prime p`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p a (x:num->complex). prime p
      ==> heckewcoeff (eps:num->complex) p w (\n. a * x n) =
          (\n. a * heckewcoeff eps p w x n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`eps:num->complex`; `p:num`; `w:num`; `a:complex`;
                   `Cx(&0)`; `x:num->complex`; `x:num->complex`; `m:num`]
      HECKEWCOEFF_LINEAR) THEN
    SIMP_TAC[PRIME_IMP_NZ; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
             ASSUME `prime p`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q (x:num->complex). prime p /\ prime q
      ==> heckewcoeff (eps:num->complex) p w (heckewcoeff eps q w x) =
          heckewcoeff eps q w (heckewcoeff eps p w x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `p:num = q` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(p:num,q) /\ coprime(q:num,p)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[DISTINCT_PRIME_COPRIME]; ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`eps:num->complex`; `p:num`; `q:num`; `w:num`;
                   `x:num->complex`; `m:num`] HECKEWCOEFF_MUL_COPRIME) THEN
    MP_TAC(ISPECL [`eps:num->complex`; `q:num`; `p:num`; `w:num`;
                   `x:num->complex`; `m:num`] HECKEWCOEFF_MUL_COPRIME) THEN
    SIMP_TAC[PRIME_IMP_NZ; ASSUME `prime p`; ASSUME `prime q`;
             ASSUME `coprime(p:num,q)`; ASSUME `coprime(q:num,p)`;
             ASSUME `!a b. (eps:num->complex)(a * b) = eps a * eps b`] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p (x:num->complex) n. prime p
      ==> heckewcoeff (eps:num->complex) p w x n =
          x(p * n) + eps p * Cx(&p) pow (w - 1) *
          (if p divides n then x(n DIV p) else Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKEWCOEFF_PRIME_FORMULA THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p (x:num->complex) n. prime p /\ (!n. x n IN R)
      ==> heckewcoeff (eps:num->complex) p w x n IN R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM CX_POW; REAL_OF_NUM_POW] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p (x:num->complex) n.
      prime p /\ (!n. x n IN R) /\ (!n. (ph:complex->K)(x n) = ring_0 kf)
      ==> ph(heckewcoeff (eps:num->complex) p w x n) = ring_0 kf`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM CX_POW; REAL_OF_NUM_POW] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p n. prime p /\ ~(p divides N) /\
          ~(ring_of_num (kf:K ring) p = ring_0 kf)
          ==> (ph:complex->K)
               (heckewcoeff (eps:num->complex) p w (qcoefficient (&1) h) n) =
              ring_mul kf (ph(alpha p)) (ph(qcoefficient (&1) h n))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `m:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `eps:num->complex`; `p:num`; `w:num`;
                   `qcoefficient (&1) (h:complex->complex)`; `m:num`]
      HECKEWCOEFF_PRIME_FORMULA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:num` o check (fun th ->
      can (find_term ((=) `ring_mul:K ring->K->K->K`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(SPEC `m:num` th)])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{qcoefficient (&1) f | gamma1_has_nebentypus N w (eps:num->complex) f}`;
    `\p:num. heckewcoeff (eps:num->complex) p w`;
    `{p:num | prime p}`;
    `{p:num | prime p /\ ~(p divides N) /\
              ~(ring_of_num (kf:K ring) p = ring_0 kf)}`;
    `R:complex->bool`; `kf:K ring`; `ph:complex->K`;
    `qcoefficient (&1) (h:complex->complex)`; `alpha:num->complex`]
   SEQUENCE_SUBMODULE_RESIDUAL_EIGEN_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GAMMA1_NEBENTYPUS_QCOEFF_SUBMODULE;
                 GAMMA1_NEBENTYPUS_QCOEFF_FINITELY_GENERATED] THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN
    REPEAT CONJ_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->complex` (X_CHOOSE_THEN `b:num->complex`
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))
  THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC [`g:complex->complex`; `b:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(qcoefficient (&1) (g:complex->complex) = (\n. Cx(&0)))` THEN
    REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `m:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `m:num`] o check (fun th ->
      free_in `b:num->complex` (concl th) && is_forall (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `m:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `m:num`] o check (fun th ->
    free_in `b:num->complex` (concl th) && is_forall (concl th))) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(eps:num->complex) p = Cx(&0)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `eps:num->complex`; `p:num`]
      DIRICHLET_CHARACTER_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_REWRITE_TAC[MATCH_MP PRIME_COPRIME_EQ th]);
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The lifting theorem in the form used: a normalized eigenform of all the   *)
(* operators T_p (p not dividing N) and U_p (p dividing N),                  *)
(* gamma1_eigenform_with, whose eigenvalues reduce to the given ones.        *)
(* ------------------------------------------------------------------------- *)

let EXISTS_EIGENFORM_REDUCTION_EQ_OF_QCOEFF_HECKE_CONGR = prove
 (`!N w (eps:num->complex) (h:complex->complex) (R:complex->bool)
    (kf:K ring) (ph:complex->K) (alpha:num->complex).
     ~(N = 0) /\ dirichlet_character N eps /\
     gamma1_has_nebentypus N w eps h /\
     R subring_of complex_ring /\ (!n. qcoefficient (&1) h n IN R) /\
     (!x. eps x IN R) /\ field kf /\
     ring_homomorphism(subring_generated complex_ring R,kf) ph /\
     (?n. ~(ph(qcoefficient (&1) h n) = ring_0 kf)) /\
     (!p. alpha p IN R) /\
     (!p. prime p /\ ~(p divides N) /\ ~(ring_of_num kf p = ring_0 kf)
          ==> !n. qcoefficient (&1) h (p * n) + eps p * Cx(&p) pow (w - 1) *
                  (if p divides
                   n then qcoefficient (&1) h (n DIV p) else Cx(&0))
                  IN R /\
                  ph(qcoefficient (&1) h (p * n) + eps p * Cx(&p) pow (w - 1) *
                      (if p divides n then qcoefficient (&1) h (n DIV p)
                       else Cx(&0))) =
                  ring_mul kf (ph(alpha p)) (ph(qcoefficient (&1) h n)))
     ==> ?(f:complex->complex) (R':complex->bool) (ph':complex->K).
           gamma1_eigenform_with N w eps f /\
           R' subring_of complex_ring /\
           ring_homomorphism(subring_generated complex_ring R',kf) ph' /\
           (!z. z IN R ==> z IN R' /\ ph' z = ph z) /\
           !p. prime p /\ ~(p divides N) /\
               ~(ring_of_num kf p = ring_0 kf)
               ==> qcoefficient (&1) f p IN R' /\
                   ph'(qcoefficient (&1) f p) = ph(alpha p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    EXISTS_HECKE_UOP_EIGEN_REDUCTION_EQ_OF_QCOEFF_HECKE_CONGR) THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `b:num->complex`
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `n0:num`)
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `R':complex->bool`
             (X_CHOOSE_THEN `ph':complex->K` STRIP_ASSUME_TAC)))))))) THEN
  MP_TAC(ISPECL [`N:num`; `w:num`; `eps:num->complex`;
                 `g:complex->complex`; `b:num->complex`]
    GAMMA1_EIGENFORM_WITH_NORMALIZE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC QEXP1_QCOEFF_NONZERO THEN EXISTS_TAC `n0:num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC QEXP1_GAMMA1 THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `N:num`] THEN
    MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN
    UNDISCH_TAC `gamma1_has_nebentypus N w eps (g:complex->complex)` THEN
    SIMP_TAC[gamma1_has_nebentypus];
    STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\z. inv(qcoefficient (&1) (g:complex->complex) 1) * g z`;
    `R':complex->bool`; `ph':complex->K`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorem. With p the characteristic of kf and q = p (q = 4 when p =    *)
(* 2): M = (N * N EXP 2) * q, eta = chi * eps with chi of                    *)
(* DS_WEIGHT_ONE_FORM_CONGRUENT_CONSTANT, and f is the normalized eigenform  *)
(* that EXISTS_EIGENFORM_REDUCTION_EQ_OF_QCOEFF_HECKE_CONGR gives for the    *)
(* product hh = gm * g1 of the form gm congruent to a nonzero constant and   *)
(* the depleted form g1; ph' extends the extension ph1 of ph.                *)
(* ------------------------------------------------------------------------- *)

let DS_WEIGHT_TWO_EIGENFORM_OF_WEIGHT_ONE = prove
 (`!N (eps:num->complex) (g:complex->complex) (R:complex->bool) (kf:K ring)
    (ph:complex->K).
        ~(N = 0) /\ dirichlet_character N eps /\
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
        ring_homomorphism(subring_generated complex_ring R,kf) ph
        ==> ?M (eta:num->complex) (f:complex->complex) (R':complex->bool)
             (ph':complex->K).
              ~(M = 0) /\
              (!p. prime p
                   ==> (p divides M <=>
                        p divides N \/ ring_of_num kf p = ring_0 kf)) /\
              dirichlet_character M eta /\ gamma1_eigenform_with M 2 eta f /\
              R' subring_of complex_ring /\
              ring_homomorphism(subring_generated complex_ring R',kf) ph' /\
              (!n. eta n IN R') /\
              !p. prime p /\ ~(p divides M)
                  ==> qcoefficient (&1) f p IN R' /\
                      ph'(qcoefficient (&1) f p) = ph(qcoefficient (&1) g p) /\
                      ring_mul kf (ph'(eta p)) (ring_of_num kf p) = ph(eps p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "H") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "P") (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
            ASSUME_TAC)))))))))) THEN
  (* the nebentypus of g *)
  SUBGOAL_THEN `gamma1_has_nebentypus N 1 eps (g:complex->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMA1_HAS_NEBENTYPUS_OF_QCOEFF_HECKE_EIGEN THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    EXISTS_TAC `qcoefficient (&1) (g:complex->complex) p` THEN
    REWRITE_TAC[SUB_REFL; complex_pow; COMPLEX_MUL_LID] THEN
    X_GEN_TAC `n:num` THEN
    REMOVE_THEN "H" (MP_TAC o SPECL [`p:num`; `n:num`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the depleted form *)
  MP_TAC(ISPECL
   [`N:num`; `1`; `eps:num->complex`; `g:complex->complex`;
    `R:complex->bool`] GAMMA1_NEBENTYPUS_DEPLETION_QCOEFF_IN_SUBRING) THEN
  ASM_REWRITE_TAC[LE_REFL; SUB_REFL; complex_pow; COMPLEX_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "C1")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H1")))))) THEN
  SUBGOAL_THEN `qcoefficient (&1) (g1:complex->complex) 1 = Cx(&1)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[COPRIME_1]; ALL_TAC] THEN
  REMOVE_THEN "C1" (K ALL_TAC) THEN
  (* the character and the form congruent to a constant *)
  MP_TAC(ISPECL [`R:complex->bool`; `kf:K ring`; `ph:complex->K`]
    DS_WEIGHT_ONE_FORM_CONGRUENT_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `chi:num->complex`
   (X_CHOOSE_THEN `gm:complex->complex` (X_CHOOSE_THEN `R1:complex->bool`
     (X_CHOOSE_THEN `ph1:complex->K`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "QF")
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "PE")
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "CH")
                 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
                    ASSUME_TAC))))))))))))))))) THEN
  SUBGOAL_THEN `!x:complex. x IN R ==> x IN R1` ASSUME_TAC THENL
   [UNDISCH_TAC `(R:complex->bool) SUBSET R1` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R1:complex->bool`; `kf:K ring`; `ph1:complex->K`]
    COMPLEX_SUBRING_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "PC")
        STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `!n. qcoefficient (&1) (g1:complex->complex) n IN R1`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (eps:num->complex) n IN R1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the product *)
  MP_TAC(ISPECL
   [`1`; `1`; `N * N EXP 2`; `q:num`; `chi:num->complex`;
    `eps:num->complex`; `gm:complex->complex`; `g1:complex->complex`]
   MODULAR_FORM_CHAR_MUL_GAMMA1_NEBENTYPUS) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_RULE `1 + 1 = 2`] THEN
  ABBREV_TAC `M = (N * N EXP 2) * q` THEN
  ABBREV_TAC `et = \m. (chi:num->complex) m * (eps:num->complex) m` THEN
  ABBREV_TAC
   `hh = \z. (gm:complex->complex) z * (g1:complex->complex) z` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "HH"))) THEN
  SUBGOAL_THEN
   `!n. qcoefficient (&1) (hh:complex->complex) n IN R1 /\
        (ph1:complex->K)(qcoefficient (&1) hh n) =
        ring_mul kf (ph1(qcoefficient (&1) (gm:complex->complex) 0))
                    (ph1(qcoefficient (&1) (g1:complex->complex) n))`
  MP_TAC THENL
   [REMOVE_THEN "HH" SUBST1_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`R1:complex->bool`; `kf:K ring`; `ph1:complex->K`;
      `qcoefficient (&1) (gm:complex->complex)`;
      `qcoefficient (&1) (g1:complex->complex)`]
     DS_CAUCHY_PRODUCT_CONGRUENT) THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "HH" (K ALL_TAC) THEN REWRITE_TAC[FORALL_AND_THM] THEN
    STRIP_TAC] THEN
  SUBGOAL_THEN `!x. (et:num->complex) x IN R1` ASSUME_TAC THENL
   [X_GEN_TAC `x:num` THEN EXPAND_TAC "et" THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the eigenvalues, as a function on all numbers *)
  ABBREV_TAC
   `alpha = \p. if prime p /\ ~(p divides N)
                then qcoefficient (&1) (g:complex->complex) p else Cx(&0)` THEN
  SUBGOAL_THEN `!p. (alpha:num->complex) p IN R1` ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN EXPAND_TAC "alpha" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p divides N)
        ==> (alpha:num->complex) p = qcoefficient (&1) (g:complex->complex) p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN EXPAND_TAC "alpha" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the level *)
  SUBGOAL_THEN `~((M:num) = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p
        ==> (p divides M <=>
             p divides N \/ ring_of_num (kf:K ring) p = ring_0 kf)`
  (LABEL_TAC "MF") THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN EXPAND_TAC "M" THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ARITH_EQ] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  (* the congruence of the Hecke operators *)
  SUBGOAL_THEN
   `!p. prime p /\ ~(p divides M) /\
        ~(ring_of_num (kf:K ring) p = ring_0 kf)
        ==> !n. qcoefficient (&1) (hh:complex->complex) (p * n) +
                (et:num->complex) p * Cx(&p) pow (2 - 1) *
                (if p divides
                 n then qcoefficient (&1) hh (n DIV p) else Cx(&0))
                IN R1 /\
                (ph1:complex->K)
                 (qcoefficient (&1) hh (p * n) +
                  et p * Cx(&p) pow (2 - 1) *
                  (if p divides n then qcoefficient (&1) hh (n DIV p)
                   else Cx(&0))) =
                ring_mul kf (ph1((alpha:num->complex) p))
                            (ph1(qcoefficient (&1) hh n))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((p:num) divides N) /\ coprime(p,q)`
    STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "MF" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP PRIME_COPRIME_EQ th]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R1:complex->bool`; `kf:K ring`; `ph1:complex->K`;
      `qcoefficient (&1) (hh:complex->complex)`;
      `qcoefficient (&1) (g1:complex->complex)`;
      `qcoefficient (&1) (gm:complex->complex) 0`;
      `eps:num->complex`; `chi:num->complex`;
      `qcoefficient (&1) (g:complex->complex) p`; `p:num`]
     DS_HECKE_CONGRUENT_OF_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN X_GEN_TAC `n:num` THEN
      REMOVE_THEN "H1" (MP_TAC o SPECL [`p:num`; `n:num`]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(et:num->complex) p = chi p * eps p` SUBST1_TAC THENL
     [EXPAND_TAC "et" THEN REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `n:num` THEN MP_TAC(SPEC `n:num` th)) THEN
    SUBGOAL_THEN
     `(alpha:num->complex) p = qcoefficient (&1) (g:complex->complex) p`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `2 - 1 = 1`; COMPLEX_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n. ~((ph1:complex->K)(qcoefficient (&1) (hh:complex->complex) n) =
          ring_0 kf)`
  ASSUME_TAC THENL
   [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[RING_OF_NUM_1] THEN
    SUBGOAL_THEN
     `ring_mul kf ((ph1:complex->K)(qcoefficient (&1) (gm:complex->complex) 0))
                  (ring_1 kf) =
      ph1(qcoefficient (&1) gm 0)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_RID THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the lifting *)
  MP_TAC(ISPECL
   [`M:num`; `2`; `et:num->complex`; `hh:complex->complex`;
    `R1:complex->bool`; `kf:K ring`; `ph1:complex->K`;
    `alpha:num->complex`]
   EXISTS_EIGENFORM_REDUCTION_EQ_OF_QCOEFF_HECKE_CONGR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `R':complex->bool` (X_CHOOSE_THEN `ph':complex->K`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "EXT") (LABEL_TAC "EV")))))))) THEN
  SUBGOAL_THEN
   `(!z. z IN R1 ==> z IN R') /\
    (!z. z IN R1 ==> (ph':complex->K) z = ph1 z)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "EXT" MP_TAC THEN MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`M:num`; `et:num->complex`; `f:complex->complex`; `R':complex->bool`;
    `ph':complex->K`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num (kf:K ring) p = ring_0 kf) /\ ~((p:num) divides N) /\
    coprime(p,q)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "MF" (MP_TAC o SPEC `p:num`) THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PRIME_COPRIME_EQ th]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "EV" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ph1:complex->K)((eps:num->complex) p) = ph(eps p) /\
    ph1((alpha:num->complex) p) = ph(qcoefficient (&1) (g:complex->complex) p)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(alpha:num->complex) p = qcoefficient (&1) (g:complex->complex) p`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THEN USE_THEN "PE" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph1:complex->K)((eps:num->complex) p) IN ring_carrier kf /\
    ring_mul kf (ph1((chi:num->complex) p)) (ring_of_num kf p) = ring_1 kf`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "PC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "CH" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph':complex->K)((et:num->complex) p) =
    ring_mul kf (ph1((eps:num->complex) p)) (ph1((chi:num->complex) p))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(et:num->complex) p = eps p * chi p` SUBST1_TAC THENL
     [EXPAND_TAC "et" THEN REWRITE_TAC[] THEN
      MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
      ALL_TAC] THEN
    SUBGOAL_THEN `(eps:num->complex) p * chi p IN R1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `(ph1:complex->K)((eps:num->complex) p)`;
    `(ph1:complex->K)((chi:num->complex) p)`; `ring_of_num (kf:K ring) p`]
   RING_MUL_ASSOC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM] THEN
    USE_THEN "PC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ring_1 (kf:K ring)`)) THEN
  MP_TAC(ISPECL [`kf:K ring`; `(ph1:complex->K)((eps:num->complex) p)`]
    RING_MUL_RID) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM ACCEPT_TAC);;

the_interface := rds_weightraise_saved_interface;;
