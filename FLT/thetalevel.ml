(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the          *)
(* concrete theta kernel datum of FLT/thetakernel.ml, part 4: the            *)
(* quadratic character, the level and the vector v0, that is the clauses K5  *)
(* (without "eps = 1 on k^x"), K9, K12 and K13 of theta_kernel_datum         *)
(* (FLT/thetadatum.ml) for the tuple (theta_weil_space (k,m),                *)
(* theta_weil_act (k,m), theta_weil_ev (k,m), theta_weil_eps (k,m),          *)
(* theta_weil_vector (k,m) chi, theta_weil_level (k,m) chi, theta_weil_bad   *)
(* (k,m) chi).                                                               *)
(*                                                                           *)
(* Setting: k and m number fields on one type, m of degree 2 over k (the     *)
(* inclusion is I), k without real embedding, chi a Hecke character of m of  *)
(* finite order. P is a nonzero prime of the integers of k; the datum of the *)
(* Weil representation at P is theta_weil_local (k,m) P, with the field KP   *)
(* (the completion of k at P), the algebra completion_fibre (k,m) I P, its   *)
(* norm N to KP, the absolute value adic_completion_abs, the uniformizer     *)
(* theta_weil_unif k P; eta_P = weil_eta of this datum, chi_P =              *)
(* semilocal_character (k,m) I chi P, and x_P = semilocal_idele (k,m) I P x  *)
(* is the component at P of an adele x of m. s0 = theta_weil_bad (k,m) chi.  *)
(*                                                                           *)
(* The statements, each                                                      *)
(* under the hypotheses above:                                               *)
(*   THETA_WEIL_K13  at the primes of m over a prime outside s0, chi is      *)
(*     unramified and the ramification index is 1.                           *)
(*   THETA_WEIL_K5   eps = theta_weil_eps (k,m) has the values 1, -1 on the  *)
(*     ideles of k and is multiplicative there; eps(Nm h) = 1 for the ideles *)
(*     h of m; eps(uniformizer_idele k P) = -1 for P outside s0 with a prime *)
(*     of residue degree 2 above it.                                         *)
(*   THETA_WEIL_K12  v0 = theta_weil_vector (k,m) chi is in S; for an idele  *)
(*     u of m with Nm u = 1 the number chi u * ev v0 u is real and not       *)
(*     negative; ev v0 1 is real and positive.                               *)
(*   THETA_WEIL_K9   N = theta_weil_level (k,m) chi is a nonzero ideal that  *)
(*     lies in no prime outside s0, s0 is finite, and chi e * ev (act (p     *)
(*     (kappa,e)) v0) x = ev (act p v0) x for kappa in adelic_level_one k N  *)
(*     with infinite part 1 and a unit idele e of m with infinite part 1     *)
(*     and Nm e = det kappa.                                                 *)
(* Further theorems (prefix TLVL_), for number fields k, m with m of degree  *)
(* 2 over k and, where chi occurs, a Hecke character chi of m, without the   *)
(* other hypotheses (TLVL_PAR_ACT_UNIT: also k without real embedding):      *)
(*   TLVL_EPS_VALUES, _EPS_MUL, _EPS_NORM, _EPS_UNIFORMIZER  the four parts  *)
(*     of K5 (the first for every argument, the last for a good prime).      *)
(*   TLVL_VECTOR_IN_SPACE     v0 is in S.                                    *)
(*   TLVL_CHI_PRODUCT         chi u = chi(FST u,1) times the product over s0 *)
(*     of the chi_P(u_P), for an idele u all of whose components are units.  *)
(*   TLVL_VECTOR_FAM_EV, _ZERO  the family part of ev v0 at x: the product   *)
(*     over s0 of the inv(chi_P(x_P)) if all components of x are units; 0    *)
(*     if some component is not integral.                                    *)
(*   TLVL_LEVEL               N: a nonzero ideal, in no prime outside s0,    *)
(*     inside the power P^n, n = theta_weil_exp (k,m) chi P, for P in s0.    *)
(*   TLVL_PAR_ACT_UNIT, TLVL_FAM_ACT_LEVEL  the action of (kappa,e) on v0:   *)
(*     the parameters stay (0,1,1); the family becomes inv(chi_P(e_P)) times *)
(*     the unit vector at the P in s0 and stays the indicator elsewhere.     *)
(*   TLVL_UNIT_VECTOR         the unit vector at P: chi_P is multiplicative  *)
(*     and not 0 on the units, theta_weil_char is a Schwartz function, and   *)
(*     the property that defines theta_weil_exp holds (the select is met).   *)
(*                                                                           *)
(* Route. K13: the definitions of theta_weil_bad, theta_weil_good. K5: every *)
(* eta_P has the values 1, -1 and is 1 on the norms of units by definition;  *)
(* it is multiplicative (WEIL_GAMMA_ETA) and 1 on the units of KP at a good  *)
(* P, so the product over all P of the eta_P(z_P) has finite support for an  *)
(* idele z (TACT_ETA_SUPPORT of FLT/thetaaction.ml) and is                   *)
(* multiplicative (complex products with finite supports,                    *)
(* CPRODUCT_MUL_GEN of Multivariate/complex_algebra.ml). The                 *)
(* component at P of Nm h is N(h_P). The component at P of uniformizer_idele *)
(* k P is theta_weil_unif k P (both are the entry of hecke_generator k P),   *)
(* the others are 1; a prime of residue degree 2 over P is the only prime    *)
(* over P (TLVL_RESIDUE_DEGREE_TWO_UNIQUE), so N vanishes only at 0          *)
(* (WEIL_FIBRE_INERT) and eta_P(uniformizer) = -1.                           *)
(* K12: v0 is in S by WEIL_UNIT_VECTOR (with the hypotheses from             *)
(* WEIL_FIBRE_CHARACTER) at the P in s0 and WEIL_SCHWARTZ_INDICATOR          *)
(* elsewhere. The Gaussian (0,1,1) is exp(-2 pi (|y1|^2 + |y2|^2)), positive *)
(* (from the definition of weil_arch_gauss). For Nm u = 1 a component u_P    *)
(* that is integral is a unit; then chi u is chi(FST u,1) times the product  *)
(* of the chi_P(u_P) over s0 (EXISTS_FINITE_SEMILOCAL_CHARACTER_TRIVIAL_     *)
(* PRODUCT; chi_P = 1 on units outside s0), and chi(FST u,1) = 1: m has no   *)
(* real embedding, every infinite idele of such a field is an n-th power     *)
(* (roots chosen on one embedding of each conjugate pair), and chi has       *)
(* finite order. So chi u * ev v0 u is the Gaussian or 0.                    *)
(* K9: N is the intersection of the powers P^n, P in s0                      *)
(* (TLVL_PRIME_POWERS_INTERSECTION, from ANT/dedekind.ml). For kappa in      *)
(* the level group the matrix at P is integral with lower row congruent to   *)
(* (0,1) modulo P^n (the image of P^n in the completion consists of elements *)
(* of valuation at least n: DVR_DEDEKIND_VALUATION_IDEAL_POW), and e_P is a  *)
(* unit; so the select property of theta_weil_exp gives rho_P(kappa_P,e_P)   *)
(* v0_P = inv(chi_P(e_P)) v0_P at the P in s0, TACT_PAIR_IND_AT of           *)
(* thetaaction.ml (from WEIL_PAIR_UNRAMIFIED) gives                          *)
(* rho_P(kappa_P,e_P) v0_P = v0_P elsewhere, and at the infinite places the  *)
(* pair is the identity (from the definition of weil_arch_act). Under act p  *)
(* the scalars come out by THETA_WEIL_K1 and WEIL_PAIR_LINEAR, and their     *)
(* product over s0 is inv(chi e).                                            *)
(*                                                                           *)
(* Ingredients of the tree. Complex products:                                *)
(* Multivariate/complex_algebra.ml (cproduct, CPRODUCT_SUPERSET and the      *)
(* theorems on products with finite support). Ideals:                        *)
(* ANT/ideal_arith.ml (ideal_pow, ideal_product,                             *)
(* IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) and ANT/dedekind.ml (products of      *)
(* powers of primes). Primes of an extension: ANT/relative_degree.ml (a      *)
(* prime of residue degree 2 in degree 2), FLT/adele_basechange.ml           *)
(* (NUMBER_FIELD_PRIMES_ABOVE). Completions and adeles: FLT/adeles.ml        *)
(* (DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD,                                 *)
(* DVR_DEDEKIND_VALUATION_IDEAL_POW, FINITE_ADELE_VALUATION_UNIT),           *)
(* FLT/adelic_height.ml (adic_completion_abs,                                *)
(* ADIC_COMPLETION_ABS_INTEGRAL_LE_1, ADIC_COMPLETION_ABS_1,                 *)
(* NUMBER_FIELD_PRIME_IDEAL_NORM_NZ, ADELE_RING_UNIT_FST),                   *)
(* FLT/adele_ring.ml (INFINITE_ADELE_RING), FLT/ideles.ml                    *)
(* (RING_UNIT_INFINITE_ADELE_RING, IDELE_COMPONENT_NONZERO),                 *)
(* FLT/unit_ideles.ml (FINITE_UNIT_IDELES_OUTSIDE). The level groups         *)
(* and hecke_generator: FLT/adelicgl2.ml (LOCAL_GL_EMBEDDING_COMPONENT,      *)
(* FINITE_GL_EMBEDDING_COMPONENTS, ADELICGL2_RING_HOMOMORPHISM_EVAL). Hecke  *)
(* characters: FLT/heckechar.ml (HECKE_CHARACTER, uniformizer_idele),        *)
(* FLT/semilocal_ideles.ml (SEMILOCAL_IDELE_UNIT,                            *)
(* EXISTS_FINITE_SEMILOCAL_CHARACTER_TRIVIAL_PRODUCT). Embeddings:           *)
(* ANT/infinite_places.ml (COMPLEX_EMBEDDINGS_CNJ),                          *)
(* Multivariate/transcendentals.ml (EXISTS_COMPLEX_ROOT).                    *)
(*                                                                           *)
(* Theorems of the other files that are used: of FLT/thetaplaces.ml          *)
(* THETA_WEIL_LOCAL_DATUM, THETA_WEIL_GOOD_PRIMES,                           *)
(* THETA_WEIL_COMPONENTS_FINITE, TPLC_FAM_EV_SUPPORT; of thetainfinite.ml    *)
(* THETA_WEIL_COMPONENTS_INFINITE; of thetaaction.ml THETA_WEIL_K1,          *)
(* TACT_ETA_SUPPORT, TACT_PAIR_IND_AT; of                                    *)
(* weilfourier.ml WEIL_SCHWARTZ_INDICATOR; of weilconst.ml WEIL_GAMMA_ETA,   *)
(* WEIL_UNRAMIFIED_CONSTANTS; of weilrep.ml WEIL_PAIR_LINEAR; of             *)
(* weilvectors.ml WEIL_UNIT_VECTOR; of weilplaces.ml WEIL_FIBRE_CHARACTER,   *)
(* WEIL_FIBRE_INERT. Never STRIP_ASSUME_TAC THETA_WEIL_LOCAL_DATUM as a      *)
(* whole: its equations then rewrite the goal; TLVL_LOCAL_TAC takes the      *)
(* conjuncts by number.                                                      *)
(*                                                                           *)
(* Loading: the nine needs lines below in this order; the file sets its      *)
(* numeral priorities and restores the interface at its end.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetalevel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/weilfourier.ml";;
type_invention_error := false;;
needs "FLT/weilconst.ml";;
type_invention_error := false;;
needs "FLT/weilrep.ml";;
type_invention_error := false;;
needs "FLT/weilvectors.ml";;
type_invention_error := false;;
needs "FLT/weilplaces.ml";;
type_invention_error := false;;
needs "FLT/thetaplaces.ml";;
type_invention_error := false;;
needs "FLT/thetainfinite.ml";;
type_invention_error := false;;
needs "FLT/thetaaction.ml";;
type_invention_error := thetalevel_saved_tie;;

let thetalevel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* A product with finite support and a factor 0 is 0 (from CPRODUCT_EQ_0_GEN *)
(* of Multivariate/complex_algebra.ml).                                      *)
let TLVL_CPRODUCT_EQ_0_GEN = prove
 (`!(f:A->complex) s a.
        FINITE {x | x IN s /\ ~(f x = Cx(&1))} /\ a IN s /\ f a = Cx(&0)
        ==> cproduct s f = Cx(&0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_EQ_0_GEN] THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]);;

(* The intersection of powers of finitely many nonzero primes of a Dedekind  *)
(* domain is a nonzero ideal in no other nonzero prime (ANT/dedekind.ml).    *)
let TLVL_PRIME_POWERS_INTERSECTION = prove
 (`!(r:A ring) s (n:(A->bool)->num).
        dedekind_domain r /\ FINITE s /\
        (!p. p IN s ==> prime_ideal r p /\ ~(p = {ring_0 r}))
        ==> ring_ideal r {x | x IN ring_carrier r /\
                              !p. p IN s ==> x IN ideal_pow r p (n p)} /\
            ~({x | x IN ring_carrier r /\
                   !p. p IN s ==> x IN ideal_pow r p (n p)} = {ring_0 r}) /\
            (!q. prime_ideal r q /\ ~(q = {ring_0 r}) /\ ~(q IN s)
                 ==> ~({x | x IN ring_carrier r /\
                           !p. p IN s ==> x IN ideal_pow r p (n p)}
                       SUBSET q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN ring_carrier r /\ !p. p IN s ==> x IN ideal_pow r p (n p)} =
    ideal_product r s (\p. ideal_pow r p (n p))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS_INTERS] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_INTERS; FORALL_IN_GSPEC;
                IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(A->bool)->bool`; `n:(A->bool)->num`]
    DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A->bool`;
                 `ideal_product r s (\p:A->bool. ideal_pow r p (n p))`]
    IDEAL_VALUATION_EQ_0) THEN
  ASM_SIMP_TAC[]);;

(* In an extension of degree 2 a prime of residue degree 2 over p is the     *)
(* only prime over p (the case of degree 2 of ANT/relative_degree.ml).       *)
let TLVL_RESIDUE_DEGREE_TWO_UNIQUE = prove
 (`!(k:A ring) (l:B ring) h p q q'.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        extension_degree (k,l) h = 2 /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) q /\ IMAGE h p SUBSET q /\
        residue_degree (ring_of_integers k,ring_of_integers l) h q = 2 /\
        prime_ideal (ring_of_integers l) q' /\ IMAGE h p SUBSET q'
        ==> q' = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    NUMBER_FIELD_RESIDUE_DEGREE_EQ_EXTENSION_DEGREE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[IN_ELIM_THM; SET_RULE
   `s = {a:C} <=> !x. x IN s <=> x = a`] THEN
  DISCH_THEN(MP_TAC o SPEC `q':B->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

(* A fixed point free involution of a set has a section, a set with exactly  *)
(* one point of each orbit (INVOLUTION_SECTION_NOFIXPOINTS, ANT/algmisc.ml). *)
let TLVL_INVOLUTION_SECTION = prove
 (`!(c:A->A) s.
        (!x. x IN s ==> c x IN s /\ c(c x) = x /\ ~(c x = x))
        ==> ?t. !x. x IN s ==> (c x IN t <=> ~(x IN t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:A->A`; `s:A->bool`] INVOLUTION_SECTION_NOFIXPOINTS) THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[]);;

(* The infinite ideles of a field without real embedding are divisible: z    *)
(* is the n-th power of some w (roots on one embedding of each conjugate     *)
(* pair, their conjugates on the other).                                     *)
let TLVL_INFINITE_IDELE_ROOT = prove
 (`!(k:A ring) n z.
        real_embeddings k = {} /\ ~(n = 0) /\
        ring_unit (infinite_adele_ring k) z
        ==> ?w. ring_unit (infinite_adele_ring k) w /\
                !g. g IN complex_embeddings k ==> w g pow n = z g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> RESTRICTION (ring_carrier k) (cnj o g) IN complex_embeddings k /\
            RESTRICTION (ring_carrier k)
              (cnj o RESTRICTION (ring_carrier k) (cnj o g)) = g /\
            ~(RESTRICTION (ring_carrier k) (cnj o g) = g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL] THEN
      STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
      X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[CNJ_CNJ];
      DISCH_TAC THEN
      UNDISCH_TAC `real_embeddings (k:A ring) = {}` THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; real_embeddings; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `g:A->complex`) THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_CNJ] THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\g:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o g)`;
    `complex_embeddings (k:A ring)`] TLVL_INVOLUTION_SECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:(A->complex)->bool`) THEN
  MP_TAC(GEN `a:complex`
   (SPECL [`a:complex`; `n:num`] EXISTS_COMPLEX_ROOT)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `rt:complex->complex`) THEN
  ABBREV_TAC
   `w = RESTRICTION (complex_embeddings (k:A ring))
          (\g. if g IN t
               then (rt:complex->complex) ((z:(A->complex)->complex) g)
               else cnj(rt(z(RESTRICTION (ring_carrier k) (cnj o g)))))` THEN
  SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> (w:(A->complex)->complex) g =
            if g IN t
            then (rt:complex->complex) ((z:(A->complex)->complex) g)
            else cnj(rt(z(RESTRICTION (ring_carrier k) (cnj o g))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  EXISTS_TAC `w:(A->complex)->complex` THEN
  SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> (w:(A->complex)->complex) g pow n =
            (z:(A->complex)->complex) g`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM CNJ_POW] THEN
    ASM_SIMP_TAC[CNJ_CNJ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier k) (cnj o g) IN complex_embeddings (k:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `(g:A->complex) IN t` THEN ASM_REWRITE_TAC[CNJ_CNJ];
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!g:A->complex.
        g IN complex_embeddings k
        ==> (w:(A->complex)->complex) g pow n =
            (z:(A->complex)->complex) g` THEN
    DISCH_THEN(MP_TAC o SPEC `g:A->complex`) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO] THEN ASM_SMT_TAC[]]);;

(* So a multiplicative function of exponent n on the ideles of a field       *)
(* without real embedding is 1 on the infinite ideles.                       *)
let TLVL_FINITE_ORDER_CHARACTER_INFINITE = prove
 (`!(k:A ring) chi n.
        real_embeddings k = {} /\ ~(n = 0) /\
        (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
               ==> chi(ring_mul (adele_ring k) x y) = chi x * chi y) /\
        (!x. ring_unit (adele_ring k) x ==> chi x pow n = Cx(&1))
        ==> !z. ring_unit (infinite_adele_ring k) z
                ==> chi(z,ring_1(finite_adele_ring(ring_of_integers k))) =
                    Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:(A->complex)->complex` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:(A->complex)->complex`]
    TLVL_INFINITE_IDELE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `u1 = ring_1(finite_adele_ring(ring_of_integers (k:A ring)))` THEN
  SUBGOAL_THEN
   `!y:(A->complex)->complex.
        ring_unit (infinite_adele_ring k) y
        ==> ring_unit (adele_ring k)
              (y,(u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "u1" THEN
    SIMP_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y y':(A->complex)->complex.
        ring_mul (adele_ring k)
          (y,(u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) (y',u1) =
        (ring_mul (infinite_adele_ring k) y y',u1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "u1" THEN
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = (chi:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
        (w,u1)` THEN
  SUBGOAL_THEN
   `(chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (ring_1(infinite_adele_ring k),u1) = Cx(&1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_unit (adele_ring k)
        (ring_1(infinite_adele_ring (k:A ring)),
         (u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_1]; ALL_TAC] THEN
    UNDISCH_TAC
     `!x. ring_unit (adele_ring (k:A ring)) x
          ==> (chi:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
              x pow n = Cx(&1)` THEN
    DISCH_THEN(MP_TAC o SPEC
     `(ring_1(infinite_adele_ring (k:A ring)),
       (u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`) THEN
    UNDISCH_TAC
     `!x y. ring_unit (adele_ring (k:A ring)) x /\ ring_unit (adele_ring k) y
            ==> (chi:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                (ring_mul (adele_ring k) x y) = chi x * chi y` THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(ring_1(infinite_adele_ring (k:A ring)),
        (u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
      `(ring_1(infinite_adele_ring (k:A ring)),
        (u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`]) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1] THEN
    SPEC_TAC(`(chi:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
              (ring_1(infinite_adele_ring k),u1)`,`d:complex`) THEN
    GEN_TAC THEN ASM_CASES_TAC `d = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_ZERO] THEN CONV_TAC COMPLEX_RING;
      DISCH_TAC THEN DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
      UNDISCH_TAC `~(d = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_unit (infinite_adele_ring k)
          (RESTRICTION (complex_embeddings (k:A ring))
             (\g. (w:(A->complex)->complex) g pow j)) /\
        (chi:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
        (RESTRICTION (complex_embeddings k) (\g. w g pow j),u1) = c pow j`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[complex_pow; GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
        INFINITE_ADELE_RING)))] THEN
      ASM_REWRITE_TAC[RING_UNIT_1];
      ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `RESTRICTION (complex_embeddings (k:A ring))
        (\g. (w:(A->complex)->complex) g pow (SUC j)) =
      ring_mul (infinite_adele_ring k) w
        (RESTRICTION (complex_embeddings k) (\g. w g pow j))`
    SUBST1_TAC THENL
     [REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; complex_pow];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    ASM_SIMP_TAC[complex_pow];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z = RESTRICTION (complex_embeddings (k:A ring))
          (\g. (w:(A->complex)->complex) g pow n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `ring_unit (infinite_adele_ring (k:A ring)) z` THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "c" THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* A Hecke character is 1 at 1.                                              *)
let TLVL_HECKE_ONE = prove
 (`!(k:A ring) chi.
        hecke_character k chi ==> chi(ring_1(adele_ring k)) = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `ring_1(adele_ring (k:A ring))`)
   (MP_TAC o SPECL
     [`ring_1(adele_ring (k:A ring))`; `ring_1(adele_ring (k:A ring))`] o
    CONJUNCT1)) THEN
  SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1] THEN
  CONV_TAC COMPLEX_FIELD);;

(* A Hecke character of finite order of a field without real embedding is 1  *)
(* on the infinite ideles.                                                   *)
let TLVL_HECKE_INFINITE_TRIVIAL = prove
 (`!(k:A ring) chi z.
        real_embeddings k = {} /\ finite_order_hecke_character k chi /\
        ring_unit (infinite_adele_ring k) z
        ==> chi(z,ring_1(finite_adele_ring(ring_of_integers k))) = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_order_hecke_character; HECKE_CHARACTER; UNIT_GROUP;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `chi:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                 `n:num`]
    TLVL_FINITE_ORDER_CHARACTER_INFINITE) THEN
  ASM_SIMP_TAC[]);;

(* The component at P of an element of the ideal ball of an ideal N inside   *)
(* P^n has absolute value at most N(P)^-n.                                   *)
let TLVL_IDEAL_BALL_ABS = prove
 (`!(k:A ring) P N n x.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        N SUBSET ideal_pow (ring_of_integers k) P n /\
        x IN finite_adele_ideal_ball (ring_of_integers k) N
        ==> adic_completion_abs (ring_of_integers k) P (x P) <=
            inv(&(ideal_norm (ring_of_integers k) P)) pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_domain (ring_of_integers (k:A ring)) /\
    ~(P = {ring_0 (ring_of_integers (k:A ring))})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ideal_generated (adic_completion_ring (ring_of_integers k) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) (N:A->bool))
    SUBSET
    ideal_pow (adic_completion_ring (ring_of_integers k) P)
      (ideal_generated (adic_completion_ring (ring_of_integers k) P)
         (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)) n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    TRANS_TAC SUBSET_TRANS
     `IMAGE (adic_completion_ring_map (ring_of_integers k) P)
            (ideal_pow (ring_of_integers (k:A ring)) P n)` THEN
    ASM_SIMP_TAC[IMAGE_SUBSET] THEN
    MATCH_MP_TAC IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IDEAL_GENERATED;
                 RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP] THEN
    MATCH_MP_TAC IDEAL_GENERATED_SUBSET_CARRIER_SUBSET THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; ring_homomorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      PRIME_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    finite_adele_ideal_ball (ring_of_integers k) N` THEN
  REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
    IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
              a})
          (ideal_pow (adic_completion_ring (ring_of_integers k) P)
             (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
             n)`
  MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
       (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`;
    `n:num`] DVR_DEDEKIND_VALUATION_IDEAL_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
    ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P))` THEN
  ASM_REWRITE_TAC[ADIC_COMPLETION_ABS_0] THENL
   [DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC REAL_POW_LE THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
    STRIP_TAC THEN ASM_SIMP_TAC[ADIC_COMPLETION_ABS_NONZERO] THEN
    REWRITE_TAC[GSYM REAL_INV_POW] THEN REWRITE_TAC[GSYM REAL_ZPOW_NUM] THEN
    REWRITE_TAC[GSYM REAL_ZPOW_NEG] THEN
    MATCH_MP_TAC REAL_ZPOW_MONO THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE; INT_LE_NEG2] THEN ASM_ARITH_TAC]);;

(* The matrix at P of an element of the level group of an ideal N inside     *)
(* P^n: integral entries, lower row congruent to (0,1) modulo P^n.           *)
let TLVL_LEVEL_ONE_COMPONENT = prove
 (`!(k:A ring) P N n kappa.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        N SUBSET ideal_pow (ring_of_integers k) P n /\
        kappa IN adelic_level_one k N
        ==> (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> adic_completion_abs (ring_of_integers k) P
                         ((ring_matrix_map (\a. SND a P) kappa)$i$j) <= &1) /\
            adic_completion_abs (ring_of_integers k) P
              ((ring_matrix_map (\a. SND a P) kappa)$2$1) <=
            inv(&(ideal_norm (ring_of_integers k) P)) pow n /\
            adic_completion_abs (ring_of_integers k) P
              (ring_sub (fraction_ring
                           (adic_completion_ring (ring_of_integers k) P))
                 ((ring_matrix_map (\a. SND a P) kappa)$2$2)
                 (ring_1(fraction_ring
                           (adic_completion_ring (ring_of_integers k) P)))) <=
            inv(&(ideal_norm (ring_of_integers k) P)) pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_domain (ring_of_integers (k:A ring)) /\
    ~(P = {ring_0 (ring_of_integers (k:A ring))})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [adelic_level_one]) THEN
  REWRITE_TAC[IN_ELIM_THM; finite_level_one; finite_level_one_matrix;
              finite_level_zero_matrix; GENERAL_LINEAR_GROUP; ring_matrix;
              DIMINDEX_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `P:A->bool`;
      `SND((kappa:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j)`]
      ADIC_COMPLETION_ABS_INTEGRAL_LE_1) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`; `N:A->bool`; `n:num`;
      `SND((kappa:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$1)`]
      TLVL_IDEAL_BALL_ABS) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`; `N:A->bool`; `n:num`;
      `ring_sub (finite_adele_ring (ring_of_integers (k:A ring)))
         (SND((kappa:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$2))
         (ring_1 (finite_adele_ring (ring_of_integers k)))`]
      TLVL_IDEAL_BALL_ABS) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`SND((kappa:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$2)`;
      `ring_1 (finite_adele_ring (ring_of_integers (k:A ring)))`]) THEN
    ASM_SIMP_TAC[RING_1; ARITH] THEN DISCH_THEN(K ALL_TAC) THEN
    AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[]]);;

(* The components over p of a unit idele are integral units.                 *)
let TLVL_UNIT_IDELE_SEMILOCAL = prove
 (`!(k:A ring) (l:B ring) h p e.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        e IN unit_ideles_outside l {}
        ==> semilocal_idele (k,l) h p e IN
            semilocal_integral_units (k,l) h p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain (ring_of_integers (l:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  UNDISCH_TAC
   `SND (e:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) IN
    finite_unit_ideles_outside (ring_of_integers l) {}` THEN
  ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  REWRITE_TAC[semilocal_integral_units; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
      `e:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
      SEMILOCAL_IDELE_UNIT) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    SIMP_TAC[RING_UNIT_IN_CARRIER];
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[prime_fibre; IN_ELIM_THM]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[semilocal_idele; RESTRICTION] THEN
    MP_TAC(ISPECL
     [`ring_of_integers (l:B ring)`; `Q:B->bool`;
      `SND (e:((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`]
      FINITE_ADELE_VALUATION_UNIT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_OF_INTEGERS] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`;
      `e:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
      `Q:B->bool`] IDELE_COMPONENT_NONZERO) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The statements at a prime: the local theorems at theta_weil_local (k,m)   *)
(* P, and the parts of the theorems of FLT/thetaplaces.ml as                 *)
(* assumptions of a goal.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The seven components of theta_weil_local (k,m) P (variables k, m, P).     *)
let tlvl_local_comps =
  striplist dest_pair (rand(concl(SPEC_ALL theta_weil_local)));;

(* A statement of the local theory "!k l h nv p0 psi mu ... . D /\ H ==> C"  *)
(* at theta_weil_local (k,m) P, in the form "D ==> H ==> C", with            *)
(* theta_weil_units and theta_weil_ind folded.                               *)
let TLVL_LOCAL_RULE th =
  let th1 = PURE_REWRITE_RULE[GSYM theta_weil_local]
             (ISPECL tlvl_local_comps th) in
  let th2 = PURE_REWRITE_RULE[GSYM theta_weil_units; GSYM theta_weil_ind]
             th1 in
  let avs = fst(strip_forall(concl th2)) in
  GEN_REWRITE_RULE (funpow (length avs) BINDER_CONV) [IMP_CONJ] th2;;

(* The conjuncts with the numbers of the list l of THETA_WEIL_LOCAL_DATUM at *)
(* k, m, P as assumptions (0 the uniformizer, 3 its absolute value, 4 the    *)
(* datum, 5 self-duality, 6 the level, 8 the units).                         *)
let TLVL_LOCAL_TAC l =
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in MAP_EVERY (fun i -> ASSUME_TAC(el i cs)) l);;

(* The properties of a good prime P as assumptions.                          *)
let TLVL_GOOD_TAC =
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC;;

(* The conjuncts with the numbers of the list l of                           *)
(* THETA_WEIL_COMPONENTS_FINITE at k, m, P as assumptions.                   *)
let TLVL_COMPONENTS_TAC l =
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in MAP_EVERY (fun i -> ASSUME_TAC(el i cs)) l);;

(* ------------------------------------------------------------------------- *)
(* The quadratic character at a prime.                                       *)
(* ------------------------------------------------------------------------- *)

(* The values of eta_P are 1 and -1.                                         *)
let TLVL_ETA_VALUES = prove
 (`!(k:A ring) (m:A ring) P a.
        weil_eta (theta_weil_local (k,m) P) a = Cx(&1) \/
        weil_eta (theta_weil_local (k,m) P) a = --Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_local; weil_eta] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

(* eta_P is 1 on the norms of the units of the fibre.                        *)
let TLVL_ETA_NORM = prove
 (`!(k:A ring) (m:A ring) P t.
        ring_unit (completion_fibre (k,m) I P) t
        ==> weil_eta (theta_weil_local (k,m) P)
              (algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P),
                  completion_fibre (k,m) I P)
                 (completion_fibre_hom (k,m) I P) t) = Cx(&1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[theta_weil_local; weil_eta] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* eta_P is multiplicative on the nonzero elements of KP.                    *)
let TLVL_ETA_MUL = prove
 (`!(k:A ring) (m:A ring) P a b.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        a IN ring_carrier
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        ~(a = ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        b IN ring_carrier
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        ~(b = ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> weil_eta (theta_weil_local (k,m) P)
              (ring_mul
               (fraction_ring(adic_completion_ring (ring_of_integers k) P))
               a b) =
            weil_eta (theta_weil_local (k,m) P) a *
            weil_eta (theta_weil_local (k,m) P) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TLVL_LOCAL_TAC [4; 5] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (TLVL_LOCAL_RULE WEIL_GAMMA_ETA)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

(* eta_P(1) = 1.                                                             *)
let TLVL_ETA_ONE = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> weil_eta (theta_weil_local (k,m) P)
              (ring_1
               (fraction_ring(adic_completion_ring (ring_of_integers k) P))) =
            Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_1 (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                            P)) =
      ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                 field_of_fractions] THEN
    SMT_TAC[field];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                 `ring_1 (fraction_ring(adic_completion_ring (ring_of_integers
                                        (k:A ring)) P))`; `ring_1
                   (fraction_ring(adic_completion_ring (ring_of_integers
                                  (k:A ring)) P))`] TLVL_ETA_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                 `ring_1 (fraction_ring(adic_completion_ring (ring_of_integers
                                        (k:A ring)) P))`] TLVL_ETA_VALUES) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_LID] THEN
  SPEC_TAC(`weil_eta (theta_weil_local ((k:A ring),(m:A ring)) P) (ring_1
            (fraction_ring(adic_completion_ring (ring_of_integers k)
                           P)))`,`c:complex`) THEN
  GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* At a good prime with a prime of residue degree 2 above it, eta_P is -1    *)
(* at the uniformizer.                                                       *)
let TLVL_ETA_UNIFORMIZER = prove
 (`!(k:A ring) (m:A ring) P Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        P IN theta_weil_good (k,m) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2
        ==> weil_eta (theta_weil_local (k,m) P) (theta_weil_unif k P) =
            --Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TLVL_GOOD_TAC THEN
  TLVL_LOCAL_TAC [5] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (TLVL_LOCAL_RULE WEIL_UNRAMIFIED_CONSTANTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC WEIL_FIBRE_INERT THEN EXISTS_TAC `Q:A->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q':A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC TLVL_RESIDUE_DEGREE_TWO_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The vectors at a prime: the indicator of the integers, the unit           *)
(* vector, scalar multiples.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The units of the fibre are integral.                                      *)
let TLVL_UNITS_SUBSET_BALL = prove
 (`!(k:A ring) (m:A ring) P x.
        x IN theta_weil_units (k,m) P
        ==> x IN weil_ball (theta_weil_local (k,m) P) (&0)`,
  REWRITE_TAC[theta_weil_units; IN_ELIM_THM] THEN SIMP_TAC[]);;

(* They are the integral units of FLT/semilocal_ideles.ml.                   *)
let TLVL_UNITS_SEMILOCAL = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> theta_weil_units (k,m) P = semilocal_integral_units (k,m) I P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o el 8 o CONJUNCTS));;

(* 1 is a unit of the fibre.                                                 *)
let TLVL_ONE_UNITS = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> ring_1 (completion_fibre (k,m) I P) IN theta_weil_units (k,m) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    TLVL_UNITS_SEMILOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[semilocal_integral_units; IN_ELIM_THM; RING_1] THEN
  X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING; RESTRICTION] THEN
  MP_TAC(ISPEC
   `subring_generated
      (fraction_ring(adic_completion_ring (ring_of_integers (m:A ring)) Q))
      (IMAGE (ring_fractionate
                (adic_completion_ring (ring_of_integers m) Q)
                {a | ring_regular
                       (adic_completion_ring (ring_of_integers m) Q) a})
             (ring_carrier(adic_completion_ring (ring_of_integers m) Q)))`
   RING_UNIT_1) THEN
  REWRITE_TAC[SUBRING_GENERATED]);;

(* The indicator of the integers of the fibre is a Schwartz function.        *)
let TLVL_IND_SCHWARTZ = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> weil_schwartz (theta_weil_local (k,m) P) (theta_weil_ind (k,m) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TLVL_LOCAL_TAC [4] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (PURE_REWRITE_RULE[GSYM theta_weil_local]
      (ISPECL tlvl_local_comps WEIL_SCHWARTZ_INDICATOR))) THEN
  DISCH_THEN(MP_TAC o SPEC `&0:int` o CONJUNCT1) THEN
  REWRITE_TAC[GSYM theta_weil_ind]);;

(* The action of a pair on a scalar multiple.                                *)
let TLVL_PAIR_SCALE = prove
 (`!(k:A ring) (m:A ring) P g t c f.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        g IN group_carrier
              (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        ring_unit (completion_fibre (k,m) I P) t /\
        ring_matrix_det
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) g =
        algebra_norm
          (fraction_ring(adic_completion_ring (ring_of_integers k) P),
           completion_fibre (k,m) I P)
          (completion_fibre_hom (k,m) I P) t /\
        weil_schwartz (theta_weil_local (k,m) P) f
        ==> weil_pair (theta_weil_local (k,m) P) (g,t) (\x. c * f x) =
            (\x. c * weil_pair (theta_weil_local (k,m) P) (g,t) f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TLVL_LOCAL_TAC [4; 5] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (TLVL_LOCAL_RULE WEIL_PAIR_LINEAR)) THEN
  DISCH_THEN(MP_TAC o SPECL [`g:((num->A->bool)#(num->A->bool)->bool)^2^2`;
                           `t:(A->bool)->(num->A->bool)#(num->A->bool)->bool`])
    THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:complex`;
                 `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
             o
    CONJUNCT1) THEN
  ASM_SIMP_TAC[]);;

(* The unit vector theta_weil_char at P: chi_P is multiplicative and not 0   *)
(* on the units, the vector is a Schwartz function, and theta_weil_exp has   *)
(* the property that defines it.                                             *)
let TLVL_UNIT_VECTOR = prove
 (`!(k:A ring) (m:A ring) chi P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        hecke_character m chi
        ==> (!x y. x IN theta_weil_units (k,m) P /\
                   y IN theta_weil_units (k,m) P
                   ==> semilocal_character (k,m) I chi P
                         (ring_mul (completion_fibre (k,m) I P) x y) =
                       semilocal_character (k,m) I chi P x *
                       semilocal_character (k,m) I chi P y) /\
            (!x. x IN theta_weil_units (k,m) P
                 ==> ~(semilocal_character (k,m) I chi P x = Cx(&0))) /\
            weil_schwartz (theta_weil_local (k,m) P)
              (theta_weil_char (k,m) chi P) /\
            (!(g:((num->A->bool)#(num->A->bool)->bool)^2^2) t.
              g IN group_carrier
                     (general_linear_group
                        (fraction_ring
                           (adic_completion_ring (ring_of_integers k) P))) /\
              (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                     ==> adic_completion_abs (ring_of_integers k) P (g$i$j)
                         <= &1) /\
              adic_completion_abs (ring_of_integers k) P (g$2$1) <=
              adic_completion_abs (ring_of_integers k) P
                (theta_weil_unif k P) pow (theta_weil_exp (k,m) chi P) /\
              adic_completion_abs (ring_of_integers k) P
                (ring_sub
                   (fraction_ring
                      (adic_completion_ring (ring_of_integers k) P))
                   (g$2$2)
                   (ring_1(fraction_ring
                             (adic_completion_ring
                                (ring_of_integers k) P)))) <=
              adic_completion_abs (ring_of_integers k) P
                (theta_weil_unif k P) pow (theta_weil_exp (k,m) chi P) /\
              t IN theta_weil_units (k,m) P /\
              ring_matrix_det
                (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                g =
              algebra_norm
                (fraction_ring(adic_completion_ring (ring_of_integers k) P),
                 completion_fibre (k,m) I P)
                (completion_fibre_hom (k,m) I P) t
              ==> (\x. semilocal_character (k,m) I chi P t *
                       weil_pair (theta_weil_local (k,m) P) (g,t)
                         (theta_weil_char (k,m) chi P) x) =
                  theta_weil_char (k,m) chi P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i cs)) [4; 5; 6] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `P:A->bool`;
      `theta_weil_unif (k:A ring) P`;
      `theta_weil_measure (k:A ring,m:A ring) P`] WEIL_FIBRE_CHARACTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[el 0 cs; el 3 cs]; ALL_TAC] THEN
    PURE_REWRITE_TAC[GSYM theta_weil_local; SYM(el 8 cs)]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC)
                    (K ALL_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (TLVL_LOCAL_RULE WEIL_UNIT_VECTOR)) THEN
  DISCH_THEN(MP_TAC o SPECL [`semilocal_character ((k:A ring),(m:A ring)) I chi
                              P`; `c:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  PURE_REWRITE_TAC[GSYM theta_weil_char] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(last(CONJUNCTS th))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  PURE_REWRITE_TAC[theta_weil_exp] THEN
  CONV_TAC SELECT_CONV THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Clause K13: outside the bad primes chi and m are unramified.              *)
(* ------------------------------------------------------------------------- *)

(* Statement: clause K13.                                                    *)
let THETA_WEIL_K13 = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ~(P IN theta_weil_bad (k,m) chi) /\
                   prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
                   ==> hecke_unramified_at m chi Q /\
                       ramification_index
                         (ring_of_integers k,ring_of_integers m) I Q = 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[theta_weil_bad; theta_weil_good; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* The bad primes: finitely many nonzero primes; a nonzero prime outside is  *)
(* good, and chi_P is 1 on the units there.                                  *)
let TLVL_BAD_PRIMES = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        hecke_character m chi
        ==> FINITE (theta_weil_bad (k,m) chi) /\
            (!P. P IN theta_weil_bad (k,m) chi
                 ==> prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(P IN theta_weil_bad (k,m) chi)
                 ==> P IN theta_weil_good (k,m) /\
                     !x. x IN theta_weil_units (k,m) P
                         ==> semilocal_character (k,m) I chi P x = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `chi:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
             o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Clause K5 (without "eps = 1 on k^x"): the quadratic character as the      *)
(* product of the local characters.                                          *)
(* ------------------------------------------------------------------------- *)

(* The values of eps are 1 and -1.                                           *)
let TLVL_EPS_VALUES = prove
 (`!(k:A ring) (m:A ring) z.
        theta_weil_eps (k,m) z = Cx(&1) \/
        theta_weil_eps (k,m) z = --Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_eps] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC `\c:complex. c = Cx(&1) \/ c = --Cx(&1)`
    CPRODUCT_CLOSED)) THEN
  REWRITE_TAC[TLVL_ETA_VALUES] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_RID; COMPLEX_NEG_NEG;
                  COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG]);;

(* eps is multiplicative on the ideles of k.                                 *)
let TLVL_EPS_MUL = prove
 (`!(k:A ring) (m:A ring) z z'.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        ring_unit (adele_ring k) z /\ ring_unit (adele_ring k) z'
        ==> theta_weil_eps (k,m) (ring_mul (adele_ring k) z z') =
            theta_weil_eps (k,m) z * theta_weil_eps (k,m) z'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_weil_eps] THEN
  TRANS_TAC EQ_TRANS
   `cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}
      (\P. weil_eta (theta_weil_local ((k:A ring),(m:A ring)) P) (SND
       (z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P) *
           weil_eta (theta_weil_local (k,m) P) (SND
             (z':((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    TLVL_COMPONENTS_TAC [7] THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    MATCH_MP_TAC TLVL_ETA_MUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((A->complex)->complex)#
                             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                   `P:A->bool`]
      IDELE_COMPONENT_NONZERO) THEN
    MP_TAC(ISPECL [`k:A ring`; `z':((A->complex)->complex)#
                             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                   `P:A->bool`]
      IDELE_COMPONENT_NONZERO) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC CPRODUCT_MUL_GEN THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    CONJ_TAC THEN MATCH_MP_TAC TACT_ETA_SUPPORT THEN ASM_REWRITE_TAC[]]);;

(* eps is 1 on the norms of the ideles of m.                                 *)
let TLVL_EPS_NORM = prove
 (`!(k:A ring) (m:A ring) h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        ring_unit (adele_ring m) h
        ==> theta_weil_eps (k,m) (idelic_norm (k,m) I h) = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_weil_eps] THEN
  MATCH_MP_TAC CPRODUCT_EQ_1 THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  TLVL_COMPONENTS_TAC [2; 5] THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  MATCH_MP_TAC TLVL_ETA_NORM THEN ASM_SIMP_TAC[]);;

(* The components of uniformizer_idele k P: theta_weil_unif k P at P, 1 at   *)
(* the other primes.                                                         *)
let TLVL_UNIFORMIZER_COMPONENTS = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> SND(uniformizer_idele k P) P = theta_weil_unif k P /\
            (!P'. prime_ideal (ring_of_integers k) P' /\ ~(P' = {ring_0 k}) /\
                  ~(P' = P)
                  ==> SND(uniformizer_idele k P) P' =
                      ring_1
              (fraction_ring(adic_completion_ring (ring_of_integers k) P')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[uniformizer_idele; SND] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[hecke_generator] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_map SND:((((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
  REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_map (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x
                     (P:A->bool)):
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
      ((num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT; RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\mx:((num->A->bool)#(num->A->bool)->bool)^2^2.
                               mx$1$1`) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN MESON_TAC[]);;

(* eps(uniformizer_idele k P) = -1 at a good prime with a prime of residue   *)
(* degree 2 above it.                                                        *)
let TLVL_EPS_UNIFORMIZER = prove
 (`!(k:A ring) (m:A ring) P Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        P IN theta_weil_good (k,m) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2
        ==> theta_weil_eps (k,m) (uniformizer_idele k P) = --Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TLVL_GOOD_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    TLVL_UNIFORMIZER_COMPONENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[theta_weil_eps] THEN
  TRANS_TAC EQ_TRANS
   `cproduct {P' | prime_ideal (ring_of_integers (k:A ring)) P' /\ ~(P' =
              {ring_0 (k:A ring)})}
      (\P'. if P' = (P:A->bool) then --Cx(&1) else Cx(&1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLVL_ETA_UNIFORMIZER THEN
      EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC TLVL_ETA_ONE THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[CPRODUCT_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]);;

(* Statement: clause K5 without its third conjunct.                          *)
let THETA_WEIL_K5 = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> (!z. ring_unit (adele_ring k) z
                 ==> theta_weil_eps (k,m) z = Cx(&1) \/
                     theta_weil_eps (k,m) z = --Cx(&1)) /\
            (!z z'. ring_unit (adele_ring k) z /\ ring_unit (adele_ring k) z'
                    ==> theta_weil_eps (k,m) (ring_mul (adele_ring k) z z') =
                        theta_weil_eps (k,m) z * theta_weil_eps (k,m) z') /\
            (!h. ring_unit (adele_ring m) h
                 ==> theta_weil_eps (k,m) (idelic_norm (k,m) I h) = Cx(&1)) /\
            (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ~(P IN theta_weil_bad (k,m) chi) /\
                   prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
                   residue_degree
                     (ring_of_integers k,ring_of_integers m) I Q = 2
                   ==> theta_weil_eps (k,m) (uniformizer_idele k P) =
                       --Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_character (m:A ring) chi` ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TLVL_EPS_VALUES];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TLVL_EPS_MUL THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TLVL_EPS_NORM THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TLVL_EPS_UNIFORMIZER THEN
    EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `chi:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
               o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The vector v0: it is in S; the values of its family part; chi as          *)
(* a product of the semi-local characters at the bad primes.                 *)
(* ------------------------------------------------------------------------- *)

(* The parameters of v0.                                                     *)
let TLVL_VECTOR_FST = prove
 (`!(k:A ring) (m:A ring) chi.
        FST(theta_weil_vector (k,m) chi) =
        (\v:A->real. (Cx(&0),(&1:real),(&1:real)))`,
  REWRITE_TAC[theta_weil_vector; FST]);;

(* v0 is in S.                                                               *)
let TLVL_VECTOR_IN_SPACE = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        hecke_character m chi
        ==> theta_weil_vector (k,m) chi IN theta_weil_space (k,m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
         TLVL_BAD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[theta_weil_vector; theta_weil_space; IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THENL
     [MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                    `P:A->bool`]
        TLVL_UNIT_VECTOR) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC TLVL_IND_SCHWARTZ THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `theta_weil_bad
      ((k:A ring),(m:A ring)) chi` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* The product of the Gaussians (0,1,1) is real and positive.                *)
let TLVL_PAR_EV_POSITIVE = prove
 (`!(k:A ring) (m:A ring) z.
        real(theta_weil_par_ev (k,m)
               (\v:A->real. (Cx(&0),(&1:real),(&1:real))) z) /\
        &0 < Re(theta_weil_par_ev (k,m)
                  (\v:A->real. (Cx(&0),(&1:real),(&1:real))) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_par_ev] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC `\c:complex. real c /\ &0 < Re c`
    CPRODUCT_CLOSED)) THEN
  REWRITE_TAC[REAL_CX; RE_CX; REAL_LT_01] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[REAL_EXISTS]) ASSUME_TAC)
     (CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[REAL_EXISTS]) ASSUME_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:real` SUBST_ALL_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real` SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RE_CX]) THEN
    REWRITE_TAC[GSYM CX_MUL; RE_CX; REAL_CX] THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    REWRITE_TAC[weil_arch_gauss; weil_arch_psi; COMPLEX_MUL_LZERO; CNJ_CX;
                COMPLEX_ADD_LID; COMPLEX_MUL_RZERO; CEXP_0; REAL_MUL_LID;
                SQRT_1; COMPLEX_MUL_LID; GSYM CX_NEG; GSYM CX_EXP; REAL_CX;
                RE_CX; REAL_EXP_POS_LT]]);;

(* chi u for an idele u all of whose components are units: chi(FST u,1)      *)
(* times the product over the bad primes of the chi_P(u_P).                  *)
let TLVL_CHI_PRODUCT = prove
 (`!(k:A ring) (m:A ring) chi u.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        hecke_character m chi /\ ring_unit (adele_ring m) u /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> semilocal_idele (k,m) I P u IN theta_weil_units (k,m) P)
        ==> chi u =
            chi(FST u,ring_1(finite_adele_ring(ring_of_integers m))) *
            cproduct (theta_weil_bad (k,m) chi)
              (\P. semilocal_character (k,m) I chi P
                     (semilocal_idele (k,m) I P u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
         TLVL_BAD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
   (ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `chi:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
      EXISTS_FINITE_SEMILOCAL_CHARACTER_TRIVIAL_PRODUCT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[hecke_character]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(A->bool)->bool` STRIP_ASSUME_TAC o
    CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(R:(A->bool)->bool) UNION theta_weil_bad ((k:A ring),(m:A ring)) chi`;
    `u:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION; IN_UNION] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      TLVL_UNITS_SEMILOCAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CPRODUCT_SUPERSET THEN
    REWRITE_TAC[SUBSET_UNION; IN_UNION] THEN
    X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `(P:A->bool) IN theta_weil_bad ((k:A ring),(m:A ring)) chi`
      THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_SMT_TAC[]]);;

(* The family part of ev v0 at x if all components of x are units.           *)
let TLVL_VECTOR_FAM_EV = prove
 (`!(k:A ring) (m:A ring) chi x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        hecke_character m chi /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> semilocal_idele (k,m) I P x IN theta_weil_units (k,m) P)
        ==> theta_weil_fam_ev (k,m) (SND(theta_weil_vector (k,m) chi)) x =
            cproduct (theta_weil_bad (k,m) chi)
              (\P. inv(semilocal_character (k,m) I chi P
                         (semilocal_idele (k,m) I P x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
         TLVL_BAD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[theta_weil_vector; SND; theta_weil_fam_ev] THEN
  TRANS_TAC EQ_TRANS
   `cproduct (theta_weil_bad ((k:A ring),(m:A ring)) chi)
      (\P. (if P IN theta_weil_bad (k,m) chi then theta_weil_char (k,m) chi P
            else theta_weil_ind (k,m) P) (semilocal_idele (k,m) I P
       (x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_SUPERSET THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[theta_weil_ind] THEN
    ASM_SIMP_TAC[TLVL_UNITS_SUBSET_BALL];
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[theta_weil_char] THEN ASM_SIMP_TAC[]]);;

(* It is 0 if some component of x is not integral.                           *)
let TLVL_VECTOR_FAM_EV_ZERO = prove
 (`!(k:A ring) (m:A ring) chi x P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        hecke_character m chi /\ x IN ring_carrier (adele_ring m) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(semilocal_idele (k,m) I P x IN
          weil_ball (theta_weil_local (k,m) P) (&0))
        ==> theta_weil_fam_ev (k,m) (SND(theta_weil_vector (k,m) chi)) x =
            Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[theta_weil_fam_ev] THEN
  MATCH_MP_TAC TLVL_CPRODUCT_EQ_0_GEN THEN EXISTS_TAC `P:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TPLC_FAM_EV_SUPPORT THEN EXISTS_TAC `FST(theta_weil_vector
    ((k:A ring),(m:A ring)) chi)` THEN
    ASM_REWRITE_TAC[ETA_AX; PAIR] THEN MATCH_MP_TAC TLVL_VECTOR_IN_SPACE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[theta_weil_vector; SND] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[theta_weil_char; theta_weil_ind] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[TLVL_UNITS_SUBSET_BALL]]);;

(* chi u times the family part of ev v0 at u is 1 if all components of u     *)
(* are units and chi(FST u,1) = 1.                                           *)
let TLVL_CHI_FAM_EV = prove
 (`!(k:A ring) (m:A ring) chi u.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        hecke_character m chi /\ ring_unit (adele_ring m) u /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> semilocal_idele (k,m) I P u IN theta_weil_units (k,m) P) /\
        chi(FST u,ring_1(finite_adele_ring(ring_of_integers m))) = Cx(&1)
        ==> chi u *
            theta_weil_fam_ev (k,m) (SND(theta_weil_vector (k,m) chi)) u =
            Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
         TLVL_BAD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                `u:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TLVL_CHI_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                `u:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TLVL_VECTOR_FAM_EV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
  ASM_SIMP_TAC[GSYM CPRODUCT_MUL] THEN
  MATCH_MP_TAC CPRODUCT_EQ_1 THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC COMPLEX_MUL_RINV THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                `P:A->bool`]
    TLVL_UNIT_VECTOR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Clause K12: v0 is in S, chi u * ev v0 u is real and not negative on       *)
(* the ideles of norm 1, ev v0 1 is real and positive.                       *)
(* ------------------------------------------------------------------------- *)

(* Statement: clause K12.                                                    *)
let THETA_WEIL_K12 = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> theta_weil_vector (k,m) chi IN theta_weil_space (k,m) /\
            (!u. ring_unit (adele_ring m) u /\
                 idelic_norm (k,m) I u = ring_1(adele_ring k)
                 ==> real(chi u *
                          theta_weil_ev (k,m)
                            (theta_weil_vector (k,m) chi) u) /\
                     &0 <= Re(chi u *
                              theta_weil_ev (k,m)
                                (theta_weil_vector (k,m) chi) u)) /\
            real(theta_weil_ev (k,m) (theta_weil_vector (k,m) chi)
                   (ring_1(adele_ring m))) /\
            &0 < Re(theta_weil_ev (k,m) (theta_weil_vector (k,m) chi)
                      (ring_1(adele_ring m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_character (m:A ring) chi` ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TLVL_VECTOR_IN_SPACE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. theta_weil_ev (k,m) (theta_weil_vector ((k:A ring),(m:A ring)) chi) x =
        theta_weil_par_ev (k,m)
          (\v:A->real. (Cx(&0),(&1:real),(&1:real))) (FST x) *
        theta_weil_fam_ev (k,m) (SND(theta_weil_vector (k,m) chi)) x`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[theta_weil_vector; theta_weil_ev; SND]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC
    THEN
    ASM_CASES_TAC
     `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
      (k:A ring)})
          ==> semilocal_idele (k,m) I P (u:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN weil_ball
            (theta_weil_local ((k:A ring),(m:A ring)) P) (&0)`
    THENL
     [SUBGOAL_THEN
       `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
        (k:A ring)}) ==> semilocal_idele (k,m) I P (u:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN theta_weil_units
        ((k:A ring),(m:A ring)) P`
      ASSUME_TAC THENL
       [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        REWRITE_TAC[theta_weil_units; IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
        TLVL_COMPONENTS_TAC [2; 9] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `u:((A->complex)->complex)#
                             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`)
          THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
        DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
        MATCH_MP_TAC ADIC_COMPLETION_ABS_1 THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
        ALL_TAC] THEN
      MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                    `u:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
        TLVL_CHI_FAM_EV) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC TLVL_HECKE_INFINITE_TRIVIAL THEN
        ASM_SIMP_TAC[ADELE_RING_UNIT_FST] THEN
        MATCH_MP_TAC REAL_EMBEDDINGS_EMPTY_EXTENSION THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `I:A->A`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; COMPLEX_RING
       `(c:complex) * p * f = (c * f) * p`]) THEN
      REWRITE_TAC[COMPLEX_MUL_LID] THEN
      SIMP_TAC[TLVL_PAR_EV_POSITIVE; REAL_LT_IMP_LE];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
      REWRITE_TAC[NOT_IMP] THEN
      DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                    `u:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                    `P:A->bool`] TLVL_VECTOR_FAM_EV_ZERO) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; REAL_CX; RE_CX; REAL_LE_REFL]];
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                  `ring_1(adele_ring (m:A ring))`] TLVL_CHI_FAM_EV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_UNIT_1] THEN CONJ_TAC THENL
       [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        TLVL_COMPONENTS_TAC [4] THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC TLVL_ONE_UNITS THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`m:A ring`; `chi:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
               TLVL_HECKE_ONE) THEN
        ASM_REWRITE_TAC[adele_ring; PROD_RING; FST]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TLVL_HECKE_ONE; COMPLEX_MUL_LID] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RID; TLVL_PAR_EV_POSITIVE]]);;

(* ------------------------------------------------------------------------- *)
(* Clause K9: the level N, and the invariance of v0 under the level          *)
(* group up to the factor chi.                                               *)
(* ------------------------------------------------------------------------- *)

(* The level: a nonzero ideal that lies in no prime outside the bad primes,  *)
(* and inside P^n, n = theta_weil_exp (k,m) chi P, at a bad prime P.         *)
let TLVL_LEVEL = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        hecke_character m chi
        ==> ring_ideal (ring_of_integers k) (theta_weil_level (k,m) chi) /\
            ~(theta_weil_level (k,m) chi = {ring_0 k}) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(P IN theta_weil_bad (k,m) chi)
                 ==> ~(theta_weil_level (k,m) chi SUBSET P)) /\
            (!P. P IN theta_weil_bad (k,m) chi
                 ==> theta_weil_level (k,m) chi SUBSET
                     ideal_pow (ring_of_integers k) P
                       (theta_weil_exp (k,m) chi P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
         TLVL_BAD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `theta_weil_bad ((k:A ring),(m:A ring))
                                    chi`;
    `\P. theta_weil_exp (k:A ring,m:A ring) chi P`]
    TLVL_PRIME_POWERS_INTERSECTION) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
               GSYM theta_weil_level] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[theta_weil_level; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

(* A pair with infinite part 1 fixes the parameters (0,1,1).                 *)
let TLVL_PAR_ACT_UNIT = prove
 (`!(k:A ring) (m:A ring) kappa e.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\
        kappa IN finite_adelic_gl_subgroup k /\
        FST e = ring_1(infinite_adele_ring m)
        ==> theta_weil_par_act (k,m) (kappa,e)
              (\v:A->real. (Cx(&0),(&1:real),(&1:real))) =
            (\v. (Cx(&0),&1,&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[theta_weil_par_act; FUN_EQ_THM] THEN X_GEN_TAC `v:A->real` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    THETA_WEIL_COMPONENTS_INFINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i cs)) [0; 2; 3]) THEN
  UNDISCH_TAC `(kappa:(((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               IN finite_adelic_gl_subgroup k` THEN
  REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM; DIMINDEX_2] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[weil_arch_act; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH;
               INFINITE_ADELE_RING; RESTRICTION] THEN
  REWRITE_TAC[PAIR_EQ; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
              COMPLEX_ADD_RID; CNJ_CX; COMPLEX_NORM_CX; COMPLEX_MUL_LID;
              complex_div] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* The action of (kappa,e) on the family of v0: the factor inv(chi_P(e_P))   *)
(* at the bad primes, nothing at the others.                                 *)
let TLVL_FAM_ACT_LEVEL = prove
 (`!(k:A ring) (m:A ring) chi kappa e.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        hecke_character m chi /\
        kappa IN adelic_level_one k (theta_weil_level (k,m) chi) /\
        e IN unit_ideles_outside m {} /\
        idelic_norm (k,m) I e = ring_matrix_det (adele_ring k) kappa
        ==> theta_weil_fam_act (k,m) (kappa,e)
              (SND(theta_weil_vector (k,m) chi)) =
            (\P. if P IN theta_weil_bad (k,m) chi
                 then (\y. inv(semilocal_character (k,m) I chi P
                                 (semilocal_idele (k,m) I P e)) *
                           theta_weil_char (k,m) chi P y)
                 else theta_weil_ind (k,m) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
         TLVL_BAD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
         TLVL_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o last o CONJUNCTS)] THEN
  SUBGOAL_THEN
   `(kappa:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_unit (adele_ring (m:A ring)) e`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(kappa:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                 IN adelic_level_one k (theta_weil_level
                                        ((k:A ring),(m:A ring)) chi)` THEN
    UNDISCH_TAC `(e:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
                 unit_ideles_outside (m:A ring) {}` THEN
    SIMP_TAC[adelic_level_one; unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[theta_weil_fam_act; theta_weil_vector; SND] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN BETA_TAC THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
                 (k:A ring)})` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~((P:A->bool) IN theta_weil_bad ((k:A ring),(m:A ring)) chi)`
      (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN `semilocal_idele (k,m) I P (e:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
                theta_weil_units ((k:A ring),(m:A ring)) P` ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      TLVL_UNITS_SEMILOCAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC TLVL_UNIT_IDELE_SEMILOCAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MP_TAC(SPEC `kappa:(((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
           (el 0 cs)) THEN
    MP_TAC(SPEC `e:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` (el 2 cs)))
      THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[theta_weil_act_at] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`; `theta_weil_level ((k:A ring),(m:A ring)) chi`;
      `theta_weil_exp (k:A ring,m:A ring) chi P`;
        `kappa:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
      TLVL_LEVEL_ONE_COMPONENT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_LOCAL_DATUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS) THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                  `P:A->bool`]
      TLVL_UNIT_VECTOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MP_TAC(SPECL [`ring_matrix_map (\a. SND a P)
                     (kappa:(((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
                    `semilocal_idele (k,m) I P (e:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`] (el 3
             cs)) THEN
      MP_TAC(SPEC `semilocal_idele (k,m) I P (e:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` (el 1
             cs))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      MP_TAC(SPEC `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
             (GEN_REWRITE_RULE I [FUN_EQ_THM] th))) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(c = Cx(&0)) ==> c * w = d ==> w = inv c * d`) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`; `theta_weil_level ((k:A ring),(m:A ring)) chi`;
      `0`; `kappa:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
      TLVL_LEVEL_ONE_COMPONENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IDEAL_POW_0; theta_weil_level; SUBSET; IN_ELIM_THM] THEN
      SIMP_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MATCH_MP_TAC TACT_PAIR_IND_AT THEN ASM_SIMP_TAC[]]);;

(* ev (act p (par,fam)) as a product.                                        *)
let TLVL_EV_ACT = prove
 (`!(k:A ring) (m:A ring) p par fam x.
        theta_weil_ev (k,m) (theta_weil_act (k,m) p (par,fam)) x =
        theta_weil_par_ev (k,m) (theta_weil_par_act (k,m) p par) (FST x) *
        theta_weil_fam_ev (k,m) (theta_weil_fam_act (k,m) p fam) x`,
  REWRITE_TAC[theta_weil_act; theta_weil_ev]);;

(* The same for v0.                                                          *)
let TLVL_EV_ACT_VECTOR = prove
 (`!(k:A ring) (m:A ring) chi p x.
        theta_weil_ev (k,m)
          (theta_weil_act (k,m) p (theta_weil_vector (k,m) chi)) x =
        theta_weil_par_ev (k,m)
          (theta_weil_par_act (k,m) p
             (\v:A->real. (Cx(&0),(&1:real),(&1:real)))) (FST x) *
        theta_weil_fam_ev (k,m)
          (theta_weil_fam_act (k,m) p (SND(theta_weil_vector (k,m) chi))) x`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `p:((((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)#
                             (((A->complex)->complex)#
                            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
    `FST(theta_weil_vector ((k:A ring),(m:A ring)) chi)`;
    `SND(theta_weil_vector ((k:A ring),(m:A ring)) chi)`;
      `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] TLVL_EV_ACT) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TLVL_VECTOR_FST]);;

(* Scalars c P at the bad primes come out of ev (act p .) as their product.  *)
let TLVL_FAM_EV_SCALE = prove
 (`!(k:A ring) (m:A ring) chi c g h x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        (g,h) IN theta_pairs (k,m) /\ x IN ring_carrier (adele_ring m)
        ==> theta_weil_fam_ev (k,m)
              (theta_weil_fam_act (k,m) (g,h)
                 (\P. if P IN theta_weil_bad (k,m) chi
                      then (\y. c P * theta_weil_char (k,m) chi P y)
                      else theta_weil_ind (k,m) P)) x =
            cproduct (theta_weil_bad (k,m) chi) c *
            theta_weil_fam_ev (k,m)
              (theta_weil_fam_act (k,m) (g,h)
                 (SND(theta_weil_vector (k,m) chi))) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_character (m:A ring) chi` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
         TLVL_BAD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_unit (adele_ring (m:A ring)) h /\
    idelic_norm (k,m) I h = ring_matrix_det (adele_ring k) g`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `((g:(((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2),
                  (h:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) IN
                 theta_pairs (k:A ring,m:A ring)` THEN
    REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
    `theta_weil_par_act (k:A ring,m:A ring) (g,h) (FST(theta_weil_vector (k,m)
     chi))`;
    `theta_weil_fam_act (k:A ring,m:A ring) (g,h) (SND(theta_weil_vector (k,m)
     chi))`;
    `x:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] TPLC_FAM_EV_SUPPORT)
      THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM theta_weil_act; PAIR] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
           THETA_WEIL_K1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TLVL_VECTOR_IN_SPACE THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
    (k:A ring)})
        ==> theta_weil_fam_act (k,m) ((g:(((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2),
                                      (h:((A->complex)->complex)#
                             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
              (\P. if P IN theta_weil_bad (k,m) chi
                   then (\y. (c:(A->bool)->complex) P * theta_weil_char (k,m)
                         chi P y)
                   else theta_weil_ind (k,m) P) P (semilocal_idele (k,m) I P
                     (x:((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) =
            (if P IN theta_weil_bad (k,m) chi then c P else Cx(&1)) *
            theta_weil_fam_act (k,m) (g,h) (SND(theta_weil_vector (k,m) chi)) P
              (semilocal_idele (k,m) I P x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[theta_weil_fam_act; theta_weil_vector; SND] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
    REWRITE_TAC[theta_weil_act_at] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `P:A->bool`; `ring_matrix_map (\a. SND a P)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
      `semilocal_idele (k,m) I P (h:((A->complex)->complex)#
                            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
        `(c:(A->bool)->complex) P`; `theta_weil_char ((k:A ring),(m:A ring))
                                     chi P`]
      TLVL_PAIR_SCALE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
        THETA_WEIL_COMPONENTS_FINITE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        let cs = CONJUNCTS th in
        MP_TAC(SPEC `g:(((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
               (el 0 cs)) THEN
        MP_TAC(SPEC `h:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` (el 2
               cs)) THEN
        MP_TAC(SPEC `h:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` (el 5
               cs))) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
      DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(K ALL_TAC) THEN
      DISCH_THEN(K ALL_TAC) THEN
      MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                    `P:A->bool`]
        TLVL_UNIT_VECTOR) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[theta_weil_fam_ev] THEN
  TRANS_TAC EQ_TRANS
   `cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
              (k:A ring)})}
      (\P. (if P IN theta_weil_bad (k,m) chi then (c:(A->bool)->complex) P else
            Cx(&1)) *
           theta_weil_fam_act (k,m) ((g:(((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2),
                                     (h:((A->complex)->complex)#
                             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
             (SND(theta_weil_vector (k,m) chi)) P
             (semilocal_idele (k,m) I P (x:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\P. if P IN theta_weil_bad ((k:A ring),(m:A ring)) chi then
     (c:(A->bool)->complex) P else Cx(&1)`;
    `\P. theta_weil_fam_act (k:A ring,m:A ring) ((g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2),
     (h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
           (SND(theta_weil_vector (k,m) chi)) P (semilocal_idele (k,m) I P
             (x:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`;
    `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
      (k:A ring)})}`] CPRODUCT_MUL_GEN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `theta_weil_bad
      ((k:A ring),(m:A ring)) chi` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `cproduct (theta_weil_bad ((k:A ring),(m:A ring)) chi)
      (\P. if P IN theta_weil_bad (k,m) chi then (c:(A->bool)->complex) P else
       Cx(&1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_SUPERSET THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[]]);;

(* Statement: clause K9.                                                     *)
let THETA_WEIL_K9 = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> ring_ideal (ring_of_integers k) (theta_weil_level (k,m) chi) /\
            ~(theta_weil_level (k,m) chi = {ring_0 k}) /\
            FINITE (theta_weil_bad (k,m) chi) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(P IN theta_weil_bad (k,m) chi)
                 ==> ~(theta_weil_level (k,m) chi SUBSET P)) /\
            (!p kappa e x.
                p IN theta_pairs (k,m) /\
                kappa IN adelic_level_one k (theta_weil_level (k,m) chi) INTER
                         finite_adelic_gl_subgroup k /\
                e IN unit_ideles_outside m {} /\
                FST e = ring_1(infinite_adele_ring m) /\
                idelic_norm (k,m) I e = ring_matrix_det (adele_ring k) kappa /\
                x IN ring_carrier(adele_ring m)
                ==> chi e *
                    theta_weil_ev (k,m)
                      (theta_weil_act (k,m)
                         (theta_pair_mul (k,m) p (kappa,e))
                         (theta_weil_vector (k,m) chi)) x =
                    theta_weil_ev (k,m)
                      (theta_weil_act (k,m) p
                         (theta_weil_vector (k,m) chi)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_character (m:A ring) chi` ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
         TLVL_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
         TLVL_BAD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`p:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)#
     (((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
    `kappa:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `e:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `x:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  MP_TAC(ISPEC `p:((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)#
                (((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`
         PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
   (X_CHOOSE_THEN `h:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
    SUBST1_TAC)) THEN
  REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (m:A ring)) e /\
    ((kappa:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2),
     (e:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) IN theta_pairs
      (k:A ring,m:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(kappa:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                 IN adelic_level_one k (theta_weil_level
                                        ((k:A ring),(m:A ring)) chi)` THEN
    UNDISCH_TAC `(e:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
                 unit_ideles_outside (m:A ring) {}` THEN
    SIMP_TAC[adelic_level_one; unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `theta_weil_vector ((k:A ring),(m:A ring)) chi IN
                theta_weil_space (k,m)` ASSUME_TAC THENL
   [MATCH_MP_TAC TLVL_VECTOR_IN_SPACE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
         THETA_WEIL_K1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`((g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2),
      (h:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`;
    `((kappa:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2),
      (e:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`; `theta_weil_vector
    ((k:A ring),(m:A ring)) chi`] o
   CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `theta_weil_act (k,m) ((kappa:(((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2),
                          (e:((A->complex)->complex)#
                           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
    (theta_weil_vector ((k:A ring),(m:A ring)) chi) =
    ((\v:A->real. (Cx(&0),(&1:real),(&1:real))),
     (\P. if P IN theta_weil_bad (k,m) chi
          then (\y. inv(semilocal_character (k,m) I chi P (semilocal_idele
                        (k,m) I P e)) * theta_weil_char (k,m) chi P y)
          else theta_weil_ind (k,m) P))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[theta_weil_act; PAIR_EQ] THEN CONJ_TAC THENL
     [REWRITE_TAC[TLVL_VECTOR_FST] THEN MATCH_MP_TAC TLVL_PAR_ACT_UNIT THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC TLVL_FAM_ACT_LEVEL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[TLVL_EV_ACT; TLVL_EV_ACT_VECTOR] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `\P. inv(semilocal_character (k,m) I chi P (semilocal_idele (k,m) I P
             (e:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))))`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `h:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] TLVL_FAM_EV_SCALE))
      THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
    (k:A ring)}) ==> semilocal_idele (k,m) I P (e:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN theta_weil_units
    ((k:A ring),(m:A ring)) P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      TLVL_UNITS_SEMILOCAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC TLVL_UNIT_IDELE_SEMILOCAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                `e:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TLVL_CHI_FAM_EV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A ring`; `chi:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
           TLVL_HECKE_ONE) THEN
    ASM_REWRITE_TAC[adele_ring; PROD_RING];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                `e:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TLVL_VECTOR_FAM_EV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC COMPLEX_RING);;

the_interface := thetalevel_saved_interface;;
